import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Fin.Basic

/-!
# Differences of points of a finite circle
-/

namespace Canon

/-- The distance upwards from `a` to `u` on the circle `Fin n`. -/
theorem val_sub_eq {n : ℕ} (u a : Fin n) :
    (u - a).val = if a ≤ u then u.val - a.val else n + u.val - a.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · exact Fin.coe_sub_iff_lt.mpr (Fin.not_le.mp h)

end Canon
