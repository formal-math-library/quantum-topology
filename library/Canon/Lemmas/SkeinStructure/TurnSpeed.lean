/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.LoopBands

/-!
# The speed of the angle along a band

A band of a loop of configurations runs through as many turns as its slot has period, so the speed
of its angle is that period times `2 π`, which is positive.

## Main results

* `SkeinStructure.two_pi_mul_minimalPeriod_pos`: the speed is positive.
-/

namespace SkeinStructure

/-- The speed of the angle along a band is positive. -/
theorem two_pi_mul_minimalPeriod_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    0 < 2 * Real.pi * (Function.minimalPeriod π k : ℝ) :=
  mul_pos Real.two_pi_pos (by exact_mod_cast Homfly.LoopBands.period_pos π k)

end SkeinStructure
