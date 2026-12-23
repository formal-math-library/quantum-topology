import Canon.NumberTheory.BernoulliPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Polynomial
open scoped Nat

namespace BernoulliPolynomialsSanity

/-- The zeroth Bernoulli polynomial is `P₀(t) = 1`.
Catalogue: ht-def-bernoulli-polynomial. -/
theorem bernoulliDivFactorial_zero : bernoulliDivFactorial 0 = 1 := by
  simp [bernoulliDivFactorial]

/-- The first Bernoulli polynomial is `P₁(t) = t - 1/2`, the image of `f(t) = t` under
`f ↦ f - (1/2) f' + ⋯`.
Catalogue: ht-def-bernoulli-polynomial. -/
theorem bernoulliDivFactorial_one : bernoulliDivFactorial 1 = X - C (1 / 2) := by
  simp [bernoulliDivFactorial, Polynomial.bernoulli_one]

/-- Characterisation: `Pₘ₊₁` is an indefinite integral of `Pₘ`, i.e. `Pₘ₊₁' = Pₘ`.
Catalogue: ht-def-bernoulli-polynomial. -/
theorem derivative_bernoulliDivFactorial_succ (m : ℕ) :
    derivative (bernoulliDivFactorial (m + 1)) = bernoulliDivFactorial m := by
  rw [bernoulliDivFactorial, bernoulliDivFactorial, derivative_smul, derivative_bernoulli_add_one]
  simp only [smul_eq_C_mul]
  rw [← mul_assoc]
  congr 1
  rw [show ((m : ℚ[X]) + 1) = C ((m : ℚ) + 1) by simp, ← C_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (show (m : ℚ) + 1 ≠ 0 by positivity), one_mul]

/-- Characterisation (normalisation): for `m ≥ 1`, `∫₀¹ Pₘ(t) dt = 0`.
Catalogue: ht-def-bernoulli-polynomial. -/
theorem integral_bernoulliDivFactorial_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, ((bernoulliDivFactorial m).map (algebraMap ℚ ℝ)).eval t = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => ((bernoulliDivFactorial (m + 1)).map (algebraMap ℚ ℝ)).eval t)
      (((bernoulliDivFactorial m).map (algebraMap ℚ ℝ)).eval x) x := by
    intro x _
    have := ((bernoulliDivFactorial (m + 1)).map (algebraMap ℚ ℝ)).hasDerivAt x
    rwa [derivative_map, derivative_bernoulliDivFactorial_succ] at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Polynomial.differentiable _).continuous.intervalIntegrable _ _), eval_one_map,
    eval_zero_map, sub_eq_zero]
  congr 1
  simp only [bernoulliDivFactorial, eval_smul, bernoulli_eval_one, bernoulli_eval_zero,
    smul_eq_mul]
  rw [bernoulli_eq_bernoulli'_of_ne_one (n := m + 1) (by omega)]

end BernoulliPolynomialsSanity
