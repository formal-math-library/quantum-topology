/-
The derivatives of maps of fields.
-/
import Canon.MonopoleFloer.Perturbation

/-!
# The derivatives of maps of fields

The derivative of order zero of a map of fields is the map, and the derivative of the next order is
the derivative along the first field, point by point.
-/

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} (q : Field Y → Field Y)

/-- The derivative of order zero. -/
theorem fieldDerivative_zero (hs : Fin 0 → Field Y) (x : Field Y) :
    fieldDerivative q hs x = q x := by
  rw [fieldDerivative]

/-- The derivative of the next order. -/
theorem fieldDerivative_succ {m : ℕ} (hs : Fin (m + 1) → Field Y) (x : Field Y) :
    fieldDerivative q hs x =
      (fun y => deriv (fun s : ℝ => (fieldDerivative q (Fin.tail hs) (x + s • hs 0)).1 y) 0,
        fun y => deriv (fun s : ℝ => (fieldDerivative q (Fin.tail hs) (x + s • hs 0)).2 y) 0) := by
  rw [fieldDerivative]

end MonopoleFloer
