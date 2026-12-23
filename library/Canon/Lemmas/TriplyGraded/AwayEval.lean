import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Evaluating elements of `ℤ[q, a, t]` with `1 - q` inverted at rational points

The ring `Localization.Away (1 - X 0 : MvPolynomial (Fin 3) ℤ)` maps to `ℚ` by sending the three
variables to any rational numbers `x 0 ≠ 1`, `x 1`, `x 2`. Two elements with different values at
one such point are different; this is how values in that ring are told apart.
-/

open MvPolynomial

namespace TriplyGraded

/-- Evaluation at a rational point `x` with `x 0 ≠ 1`, as a ring homomorphism from `ℤ[q, a, t]`
with `1 - q` inverted to `ℚ`: the variable `X i` goes to `x i`. -/
noncomputable def awayEval (x : Fin 3 → ℚ) (hx : 1 - x 0 ≠ 0) :
    Localization.Away (1 - X 0 : MvPolynomial (Fin 3) ℤ) →+* ℚ :=
  IsLocalization.Away.lift (1 - X 0 : MvPolynomial (Fin 3) ℤ)
    (g := (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x))
    (by simpa using hx.isUnit)

/-- The evaluation `awayEval x hx` sends the image of a polynomial to its value at `x`. -/
@[simp]
theorem awayEval_algebraMap (x : Fin 3 → ℚ) (hx : 1 - x 0 ≠ 0) (p : MvPolynomial (Fin 3) ℤ) :
    awayEval x hx (algebraMap (MvPolynomial (Fin 3) ℤ) _ p) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x p :=
  IsLocalization.Away.lift_eq _ _ _

/-- The evaluation `awayEval x hx` sends the inverse of `1 - q` to `(1 - x 0)⁻¹`. -/
@[simp]
theorem awayEval_invSelf (x : Fin 3 → ℚ) (hx : 1 - x 0 ≠ 0) :
    awayEval x hx (IsLocalization.Away.invSelf (1 - X 0 : MvPolynomial (Fin 3) ℤ)) =
      (1 - x 0)⁻¹ := by
  have h := congrArg (awayEval x hx)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (1 - X 0 : MvPolynomial (Fin 3) ℤ))
      (1 - X 0 : MvPolynomial (Fin 3) ℤ))
  rw [map_mul, map_one, awayEval_algebraMap] at h
  have h' : (1 - x 0) * awayEval x hx (IsLocalization.Away.invSelf
      (1 - X 0 : MvPolynomial (Fin 3) ℤ)) = 1 := by simpa using h
  exact eq_inv_of_mul_eq_one_right h'

end TriplyGraded
