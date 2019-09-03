/*
 * kernel/power/dedup.c
 *
 * Copyright (C) 2019 Nigel Cunningham (nigel at nigelcunningham com au)
 *
 * This file is released under the GPLv2.
 *
 * This file contains data dedup routines for TuxOnIce,
 * using cryptoapi.
 */

#include <linux/suspend.h>
#include <linux/highmem.h>
#include <linux/vmalloc.h>
#include <linux/crypto.h>
#include <linux/xxhash.h>
#include <linux/hashtable.h>

#include "tuxonice_builtin.h"
#include "tuxonice.h"
#include "tuxonice_modules.h"
#include "tuxonice_sysfs.h"
#include "tuxonice_io.h"

static struct toi_module_ops toi_dedup_ops;
static struct toi_module_ops *next_driver;
static struct kmem_cache *dedup_slot_cache;
static unsigned int toi_expected_savings;

#define DEDUP_SLOTS_HASH_BITS 10
static DEFINE_HASHTABLE(dedup_slots_hash, DEDUP_SLOTS_HASH_BITS);

static DEFINE_MUTEX(stats_lock);
static DEFINE_MUTEX(hash_lock);

#define TOI_KMEM_CACHE(__struct, __flags) kmem_cache_create("toi_"#__struct,\
		sizeof(struct __struct), __alignof__(struct __struct),\
		(__flags), NULL)

struct dedup_slot {
	struct hlist_node link;
        unsigned long pfn;
        int buf_size;
};

static int toi_dedup_rw_cleanup(int writing)
{
  if (writing) {
    kmem_cache_destroy(dedup_slot_cache);
  }
  return 0;
}

/*
 * toi_dedup_init
 */

static int toi_dedup_init(int hibernate_or_resume)
{
  int result;

  if (!hibernate_or_resume)
    return 0;

  toi_dedup_bytes_in = 0;
  toi_dedup_bytes_out = 0;

  next_driver = toi_get_next_filter(&toi_dedup_ops);

  result = next_driver ? 0 : -ECHILD;
  if (result) {
    printk("toi_dedup_init failing because I have nowhere to send my output.");
  }

  return result;
}

/*
 * toi_dedup_rw_init()
 */

static int toi_dedup_rw_init(int rw, int stream_number)
{
  if (rw == WRITE) {
    dedup_slot_cache = TOI_KMEM_CACHE(dedup_slot, 0);
    if (!dedup_slot_cache)
      return -ENOMEM;
  }

  return 0;
}

static inline struct dedup_slot *alloc_dedup_slot(void)
{
	if (!dedup_slot_cache)	/* initialization failed */
		return NULL;
	return kmem_cache_zalloc(dedup_slot_cache, GFP_KERNEL);
}

static int toi_dedup_is_dup(unsigned long index, void *buffer_page,
    unsigned int *buf_size, unsigned long *dedup_pfn)
{
	struct dedup_slot *slot;
        unsigned long checksum = xxhash(buffer_page, *buf_size, 0);
printk("Checksum for page %ld is %lx.", index, checksum);

	hash_for_each_possible(dedup_slots_hash, slot, link, checksum) {
                struct page *page = pfn_to_page(slot->pfn);
                char *addr = kmap(page);
                int result;
printk("Comparing PFN %ld with PFN %ld.", index, slot->pfn);
                result = memcmp(addr, buffer_page, PAGE_SIZE);

                kunmap(page);
                if (!result) {
                        *dedup_pfn = slot->pfn;
printk("PFN %ld has the same content as %ld.", index, slot->pfn);
			return true;
                }
        }

        slot = alloc_dedup_slot();
        if (!slot) {
printk("PFN %ld's content hasn't been seen so far. But we couldn't allocate memory for another slot",  index);
          return false;
        }

        slot->pfn = index;
        slot->buf_size = *buf_size;
        mutex_lock(&hash_lock);
        hash_add(dedup_slots_hash, &slot->link, (unsigned long)checksum);
        mutex_unlock(&hash_lock);

printk("PFN %ld's content hasn't been seen so far.",  slot->pfn);

        kunmap(pfn_to_page(index));

	return false;
}

/*
 * toi_dedup_write_page()
 *
 * Compress a page of data, buffering output and passing on filled
 * pages to the next module in the pipeline.
 *
 * Buffer_page:        Pointer to a buffer of size PAGE_SIZE, containing
 * data to be compressed.
 *
 * Returns:        0 on success. Otherwise the error is that returned by later
 *                 modules, -ECHILD if we have a broken pipeline or -EIO if
 *                 zlib errs.
 */
static int toi_dedup_write_page(unsigned long index, unsigned int *buf_flags,
    void *buffer_page, unsigned int *buf_size)
{
  int ret = 0, written = PAGE_SIZE, size = sizeof(unsigned long);
  unsigned long dedup_pfn;

  if (toi_dedup_is_dup(index, buffer_page, buf_size, &dedup_pfn)) {
    // Write a duplicate record.
    *buf_flags |= TOI_BUF_DEDUP;
    printk(KERN_EMERG "PFN %lu is a copy of %lu.", index, dedup_pfn);
    ret = next_driver->write_page(index, buf_flags, &dedup_pfn, &size);
    written = size;
  }
  else {
    // Write the original contents.
    ret = next_driver->write_page(index, buf_flags, buffer_page, buf_size);
  }

  mutex_lock(&stats_lock);

  toi_dedup_bytes_in += *buf_size;
  toi_dedup_bytes_out += written;

  mutex_unlock(&stats_lock);

  return ret;
}

/*
 * toi_dedup_read_page()
 * @buffer_page: struct page *. Pointer to a buffer of size PAGE_SIZE.
 *
 * Retrieve data from later modules and decompress it until the input buffer
 * is filled.
 * Zero if successful. Error condition from me or from downstream on failure.
 */
static int toi_dedup_read_page(unsigned long *index, unsigned int *buf_flags,
    void *buffer_page, unsigned int *buf_size)
{
  int ret = next_driver->read_page(index, buf_flags, buffer_page,
      buf_size);
  int is_high;
  struct page *final_page;
  unsigned long *dedup_pfn = (unsigned long *) buffer_page;
  unsigned long duped_pfn;
  struct pbe *read_pbe, *my_pbe;

  if (ret || !((*buf_flags) & TOI_BUF_DEDUP)) {
    printk(KERN_EMERG "PFN %lu wasn't deduped.", *index);
    return ret;
  }

  duped_pfn = *dedup_pfn;

  final_page = pfn_to_page(duped_pfn);
  is_high = PageHighMem(final_page);
  read_pbe = pbe_from_orig_page(is_high ? (struct page *) duped_pfn : final_page, is_high);

  final_page = pfn_to_page(*index);
  is_high = PageHighMem(final_page);
  my_pbe = pbe_from_orig_page(is_high ? (struct page *) *index : final_page, is_high);

  // Copy this page's original contents from the page that was saved.
  // @TODO On 32 bit, we might need to move to/from the highmem chain.
  my_pbe->address = read_pbe->address;

  (*buf_flags) &= ~TOI_BUF_DEDUP;

  *buf_size = 0;
  printk(KERN_EMERG "PFN %lu is a copy of %lu.", *index, duped_pfn);
  return ret;
}

/*
 * toi_dedup_print_debug_stats
 * @buffer: Pointer to a buffer into which the debug info will be printed.
 * @size: Size of the buffer.
 *
 * Print information to be recorded for debugging purposes into a buffer.
 * Returns: Number of characters written to the buffer.
 */

static int toi_dedup_print_debug_stats(char *buffer, int size)
{
  unsigned long pages_in = toi_dedup_bytes_in >> PAGE_SHIFT,
                pages_out = toi_dedup_bytes_out >> PAGE_SHIFT;
  int len = 0;

  /* Output the savings achieved. */
  len+= scnprintf(buffer+len, size - len, "Dedup.");

  if (pages_in)
    len += scnprintf(buffer+len, size - len, "  Dedup reduced "
        "%lu bytes into %lu (%ld percent dedup).\n",
        toi_dedup_bytes_in,
        toi_dedup_bytes_out,
        (pages_in - pages_out) * 100 / pages_in);
  return len;
}

/*
 * toi_dedup_dedup_memory_needed
 *
 * Tell the caller how much memory we need to operate during hibernate/resume.
 * Returns: Unsigned long. Maximum number of bytes of memory required for
 * operation.
 */
static int toi_dedup_memory_needed(void)
{
  return 2 * PAGE_SIZE;
}

static int toi_dedup_storage_needed(void)
{
  return 2 * sizeof(unsigned long) + sizeof(int);
}

/*
 * toi_dedup_save_config_info
 * @buffer: Pointer to a buffer of size PAGE_SIZE.
 *
 * Save informaton needed when reloading the image at resume time.
 * Returns: Number of bytes used for saving our data.
 */
static int toi_dedup_save_config_info(char *buffer)
{
  int offset = 0;

  *((unsigned long *) buffer) = toi_dedup_bytes_in;
  offset += sizeof(unsigned long);
  *((unsigned long *) (buffer + offset)) = toi_dedup_bytes_out;
  offset += sizeof(unsigned long);
  *((int *) (buffer + offset)) = toi_expected_savings;
  offset += sizeof(int);
  return offset;
}

/* toi_dedup_load_config_info
 * @buffer: Pointer to the start of the data.
 * @size: Number of bytes that were saved.
 *
 * Description:        Reload information needed for decompressing the image at
 * resume time.
 */
static void toi_dedup_load_config_info(char *buffer, int size)
{
  int offset = 0;

  toi_dedup_bytes_in = *((unsigned long *) buffer);
  offset += sizeof(unsigned long);
  toi_dedup_bytes_out = *((unsigned long *) (buffer + offset));
  offset += sizeof(unsigned long);
  toi_expected_savings = *((int *) (buffer + offset));
}

static void toi_dedup_pre_atomic_restore(struct toi_boot_kernel_data *bkd)
{
  bkd->dedup_bytes_in = toi_dedup_bytes_in;
  bkd->dedup_bytes_out = toi_dedup_bytes_out;
}

static void toi_dedup_post_atomic_restore(struct toi_boot_kernel_data *bkd)
{
  toi_dedup_bytes_in = bkd->dedup_bytes_in;
  toi_dedup_bytes_out = bkd->dedup_bytes_out;
}

/*
 * toi_expected_savings
 *
 * Description:        Returns the expected ratio between data passed into this module
 *                 and the amount of data output when writing.
 * Returns:        100 if the module is disabled. Otherwise the value set by the
 *                 user via our sysfs entry.
 */

static int toi_dedup_expected_savings(void)
{
  if (!toi_dedup_ops.enabled)
    return 100;
  else
    return 100 - toi_expected_savings;
}

/*
 * data for our sysfs entries.
 */
static struct toi_sysfs_data sysfs_params[] = {
  SYSFS_INT("expected_savings", SYSFS_RW, &toi_expected_savings,
      0, 99, 0, NULL),
  SYSFS_INT("enabled", SYSFS_RW, &toi_dedup_ops.enabled, 0, 1, 0,
      NULL),
};

/*
 * Ops structure.
 */
static struct toi_module_ops toi_dedup_ops = {
  .type                    = FILTER_MODULE,
  .name                    = "dedup",
  .directory               = "dedup",
  .module                  = THIS_MODULE,
  .initialise              = toi_dedup_init,
  .memory_needed           = toi_dedup_memory_needed,
  .print_debug_info        = toi_dedup_print_debug_stats,
  .save_config_info        = toi_dedup_save_config_info,
  .load_config_info        = toi_dedup_load_config_info,
  .storage_needed          = toi_dedup_storage_needed,
  .expected_compression    = toi_dedup_expected_savings,

  .pre_atomic_restore      = toi_dedup_pre_atomic_restore,
  .post_atomic_restore     = toi_dedup_post_atomic_restore,

  .rw_init                 = toi_dedup_rw_init,
  .rw_cleanup              = toi_dedup_rw_cleanup,

  .write_page              = toi_dedup_write_page,
  .read_page               = toi_dedup_read_page,

  .sysfs_data              = sysfs_params,
  .num_sysfs_entries       = sizeof(sysfs_params) / sizeof(struct toi_sysfs_data),
};

/* ---- Registration ---- */

static __init int toi_dedup_load(void)
{
  return toi_register_module(&toi_dedup_ops);
}

late_initcall(toi_dedup_load);
