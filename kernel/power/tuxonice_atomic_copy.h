/*
 * kernel/power/tuxonice_atomic_copy.h
 *
 * Copyright 2008-2019 Nigel Cunningham (nigel at nigelcunningham com au)
 *
 * Distributed under GPLv2.
 *
 * Routines for doing the atomic save/restore.
 */

enum {
  ATOMIC_ALL_STEPS,
  ATOMIC_STEP_SYSCORE_RESUME,
  ATOMIC_STEP_IRQS,
  ATOMIC_STEP_CPU_HOTPLUG,
  ATOMIC_STEP_PLATFORM_FINISH,
  ATOMIC_STEP_DEVICE_RESUME,
  ATOMIC_STEP_DPM_COMPLETE,
  ATOMIC_STEP_PLATFORM_END,
};

void toi_free_pbe_list(struct pbe **list, int highmem);

extern void platform_recover(int platform_mode);
