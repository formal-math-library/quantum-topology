/-
The correction of the sign of a trajectory for the order of two borders.
-/
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Unknowns to spare

The sign of a trajectory is corrected for each unknown of its border that a framing of the operator
does not need.

## Main results

* `MonopoleFloer.spareSign_of_m_eq_zero`: a border without unknowns has none to spare.
-/

open SingularInstanton (Border)

namespace MonopoleFloer

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {b f : Border U T} {Q0 : Set (U → ℝ)}

/-- A border without unknowns has none to spare. -/
theorem spareSign_of_m_eq_zero {U0 : Set U} {T0 : Set T} (hb : b.m = 0) :
    spareSign D U0 T0 Q0 b f = 1 := by
  rw [spareSign, hb, Nat.zero_sub, zero_mul, pow_zero]

end MonopoleFloer
