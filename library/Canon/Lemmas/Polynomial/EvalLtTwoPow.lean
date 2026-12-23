import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Exponentials beat polynomials

For a polynomial `p` with natural coefficients, `p n < 2 ^ n` for all large `n`. This is the
arithmetic behind lower bounds by size: a machine that runs in polynomial time cannot write an
exponentially long word.
-/

/-- For `n ≥ 1`, a polynomial with natural coefficients is at most the sum of its coefficients
times `n ^ natDegree`. -/
theorem Polynomial.eval_le_eval_one_mul_pow (p : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Finset.mem_range_succ_iff.1 hi))

/-- Exponentials beat monomials: `C * n ^ d < 2 ^ n` for all large `n`. -/
theorem Nat.eventually_mul_pow_lt_two_pow (C d : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * n ^ d < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) one_lt_two
  have hpos : (0 : ℝ) < 1 / (C + 1) := by positivity
  filter_upwards [h.eventually_lt_const hpos] with n hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ h2 hC, one_mul] at hn
  have h3 : (C : ℝ) * (n : ℝ) ^ d < 2 ^ n := by
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
    nlinarith
  exact_mod_cast h3

/-- Exponentials beat polynomials: `p n < 2 ^ n` for all large `n`. -/
theorem Polynomial.eventually_eval_lt_two_pow (p : Polynomial ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, p.eval n < 2 ^ n := by
  filter_upwards [Nat.eventually_mul_pow_lt_two_pow (p.eval 1) p.natDegree,
    Filter.eventually_ge_atTop 1] with n hn hn1
  exact (p.eval_le_eval_one_mul_pow hn1).trans_lt hn

/-- Exponentials beat polynomials: `p n < 2 ^ n` for some `n`. -/
theorem Polynomial.exists_eval_lt_two_pow (p : Polynomial ℕ) : ∃ n, p.eval n < 2 ^ n :=
  p.eventually_eval_lt_two_pow.exists
