/-
Scalar series with f(z) f(-z) = 1 are exponentials of odd series.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Exponentials of odd series

Over `ℂ` a series `f` with constant term `1` and `f(z) f(-z) = 1` is `exp (∑ a_k z^k)` with
`a_k = 0` for all even `k`: the scalar `R`-matrices of a line are exponentials of odd series.

## Main results

* `StableMappingClass.exists_odd_exp_subst_eq`: each such series is the exponential of an odd one.
-/

open PowerSeries

noncomputable section

namespace StableMappingClass

/-- The derivative of `f(-z)` is `-f'(-z)`. -/
theorem derivative_evalNeg (f : ℂ⟦X⟧) :
    d⁄dX ℂ (evalNegHom f) = -evalNegHom (d⁄dX ℂ f) := by
  ext n
  simp only [map_neg, coeff_derivative, evalNegHom, coeff_rescale, pow_succ]
  ring

/-- A series of vanishing derivative is its constant term. -/
theorem eq_one_of_derivative_eq_zero {f : ℂ⟦X⟧} (hd : d⁄dX ℂ f = 0)
    (hc : constantCoeff f = 1) : f = 1 :=
  derivative.ext (by rw [hd, derivative_one]) (by rw [hc, map_one])

/-- The exponential of a series without constant term has constant term `1`. -/
theorem constantCoeff_exp_subst {a : ℂ⟦X⟧} (h0 : constantCoeff a = 0) :
    constantCoeff ((exp ℂ).subst a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_subst' (HasSubst.of_constantCoeff_zero' h0), finsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [coeff_zero_eq_constantCoeff_apply (φ := a ^ n), map_pow, h0, zero_pow hn, smul_zero]

/-- A series `f` with constant term `1` and `f(-z) f(z) = 1` is `exp (∑ a_k z^k)` for numbers
`a_k` vanishing at every even `k`. -/
theorem exists_odd_exp_subst_eq {f : ℂ⟦X⟧} (h0 : constantCoeff f = 1)
    (hf : evalNegHom f * f = 1) :
    ∃ a : ℕ → ℂ, (∀ k, Even k → a k = 0) ∧ f = (exp ℂ).subst (mk a) := by
  -- the logarithmic derivative, which is even
  set u := evalNegHom f * d⁄dX ℂ f with hu
  have heven : evalNegHom u = u := by
    have h := congrArg (d⁄dX ℂ) hf
    rw [Derivation.leibniz, derivative_evalNeg, derivative_one, smul_eq_mul, smul_eq_mul] at h
    have hinv : evalNegHom (evalNegHom f) = f := by
      ext n
      simp [evalNegHom, coeff_rescale, ← mul_assoc, ← mul_pow]
    rw [hu, map_mul, hinv]
    linear_combination -h
  let a : ℕ → ℂ := fun k => if k = 0 then 0 else coeff (k - 1) u / k
  have ha : ∀ k, Even k → a k = 0 := by
    rintro (_ | k) hk
    · simp [a]
    · have hko : Odd k := by
        rcases Nat.even_or_odd k with h | h
        · exact absurd hk (Nat.not_even_iff_odd.2 h.add_one)
        · exact h
      have h := congrArg (coeff k) heven
      simp only [evalNegHom, coeff_rescale, hko.neg_one_pow, neg_one_mul] at h
      have h' : coeff k u = 0 := by linear_combination (-(1 / 2) : ℂ) * h
      simp [a, h']
  refine ⟨a, ha, ?_⟩
  have hc0 : constantCoeff (mk a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    exact if_pos rfl
  have hs : HasSubst (mk a) := HasSubst.of_constantCoeff_zero' hc0
  have hda : d⁄dX ℂ (mk a) = u := by
    ext n
    have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    simp [coeff_derivative, a, div_mul_cancel₀ _ hn]
  set g := (exp ℂ).subst (mk a) with hg
  have hgd : d⁄dX ℂ g = g * u := by
    rw [hg, derivative_subst hs, derivative_exp, hda]
  have hgc : constantCoeff g = 1 := constantCoeff_exp_subst hc0
  have key : evalNegHom f * g = 1 := by
    refine eq_one_of_derivative_eq_zero ?_ ?_
    · rw [Derivation.leibniz, derivative_evalNeg, hgd, smul_eq_mul, smul_eq_mul]
      have h := congrArg (d⁄dX ℂ) hf
      rw [Derivation.leibniz, derivative_evalNeg, derivative_one, smul_eq_mul, smul_eq_mul] at h
      rw [hu]
      linear_combination g * evalNegHom f * h + (g * evalNegHom (d⁄dX ℂ f)) * hf
    · rw [map_mul, hgc, mul_one, evalNegHom, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
        pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, h0]
  linear_combination (-f) * key + g * hf

end StableMappingClass
