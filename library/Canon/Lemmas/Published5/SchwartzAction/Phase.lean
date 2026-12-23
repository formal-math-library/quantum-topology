import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.Basic

/-!
# Complex values of Laurent polynomials

## Main results

* `LaurentPolynomial.differentiable_eval₂`: the values depend holomorphically on the variable.
* `LaurentPolynomial.eval₂_invert_eq_conj`: for real coefficients, inverting the variable gives the
  conjugate values on the unit circle.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [CommRing R] {f : R →+* ℂ}

/-- The values of a Laurent polynomial depend holomorphically on the variable. -/
theorem differentiable_eval₂ {u : ℂ → ℂˣ} (hu : Differentiable ℂ fun s => (u s : ℂ))
    (a : R[T;T⁻¹]) : Differentiable ℂ fun s => eval₂ f (u s) a := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb
  | C_mul_T n r =>
    simp only [eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
    exact fun s => ((hu s).zpow (.inl (u s).ne_zero)).const_mul _

/-- On the unit circle, inverting the variable of a Laurent polynomial with real coefficients gives
the conjugate values. -/
theorem eval₂_invert_eq_conj (hf : ∀ r, (starRingEnd ℂ) (f r) = f r) {u : ℂˣ}
    (hu : (starRingEnd ℂ) u = (u : ℂ)⁻¹) (a : R[T;T⁻¹]) :
    eval₂ f u (invert a) = (starRingEnd ℂ) (eval₂ f u a) := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | C_mul_T n r =>
    rw [map_mul, invert_C, invert_T, eval₂_C_mul_T, eval₂_C_mul_T, map_mul, hf,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, hu, inv_zpow, zpow_neg]

end LaurentPolynomial
