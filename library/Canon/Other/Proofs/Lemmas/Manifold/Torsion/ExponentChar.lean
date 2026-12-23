import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The characters of exponent vectors

An exponent vector is read at a parameter `u` as the exponential of twice its product with `u`.

## Main definitions

* `Canon.exponentChar`: the character `v ↦ exp (2 (v ⬝ u))`.
-/

noncomputable section

open Complex

namespace Canon

/-- The character `v ↦ exp (2 (v ⬝ u))` of exponent vectors. -/
def exponentChar {n : ℕ} (u : Fin n → ℂ) : AddChar (Fin n → ℤ) ℂˣ where
  toFun v := Units.mk0 (exp (2 * ∑ i, (v i : ℂ) * u i)) (exp_ne_zero _)
  map_zero_eq_one' := Units.ext (by simp)
  map_add_eq_mul' v w := Units.ext (by
    simp [← exp_add, ← mul_add, ← Finset.sum_add_distrib, add_mul])

theorem coe_exponentChar {n : ℕ} (u : Fin n → ℂ) (v : Fin n → ℤ) :
    (exponentChar u v : ℂ) = exp (2 * ∑ i, (v i : ℂ) * u i) :=
  rfl

theorem exponentChar_neg {n : ℕ} (u : Fin n → ℂ) (v : Fin n → ℤ) :
    exponentChar u (-v) = exponentChar (-u) v := by
  ext
  simp [coe_exponentChar]

end Canon
