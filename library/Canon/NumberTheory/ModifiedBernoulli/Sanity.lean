/-
Tests for the modified Bernoulli numbers.
-/
import Canon.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.PowerSeries.LogOf
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Tests for `modifiedBernoulli`

The coefficients of the series `sinh (x / 2) / (x / 2)`, the agreement of the logarithm written
out in the definition with Mathlib's `PowerSeries.logOf`, the three values printed in the
sources, the relation with the Bernoulli numbers and with the values of the Riemann zeta
function at the even positive integers, the vanishing at `0` and at odd indices, and the
generating series in exponential form, `x * exp (2 ∑ b n x ^ n) = e ^ (x / 2) - e ^ (-x / 2)`.
-/

namespace modifiedBernoulli

open PowerSeries

/-- The coefficients of `sinh (x / 2) / (x / 2)` at even exponents: `1 / (4 ^ k (2 k + 1)!)`. -/
theorem coeff_two_mul_sinhHalfDivHalf (k : ℕ) :
    coeff (2 * k) sinhHalfDivHalf = 1 / (4 ^ k * ((2 * k + 1).factorial : ℚ)) := by
  rw [sinhHalfDivHalf, coeff_mk, map_sub, coeff_rescale, coeff_rescale, coeff_exp]
  have h1 : (-(1 / 2) : ℚ) ^ (2 * k + 1) = -((1 / 2) ^ (2 * k + 1)) := by
    rw [Odd.neg_pow ⟨k, rfl⟩]
  have h2 : ((1 : ℚ) / 2) ^ (2 * k + 1) = 1 / (2 * 4 ^ k) := by
    rw [pow_succ, pow_mul, one_div, one_div, inv_pow, inv_pow, ← mul_inv]
    norm_num
    ring
  rw [h1, h2]
  simp
  field_simp
  ring

/-- The coefficients of `sinh (x / 2) / (x / 2)` at odd exponents vanish. -/
theorem coeff_odd_sinhHalfDivHalf (n : ℕ) (hn : Odd n) : coeff n sinhHalfDivHalf = 0 := by
  rw [sinhHalfDivHalf, coeff_mk, map_sub, coeff_rescale, coeff_rescale]
  have h1 : (-(1 / 2) : ℚ) ^ (n + 1) = (1 / 2) ^ (n + 1) := by
    rw [Even.neg_pow hn.add_one]
  rw [h1, sub_self]

/-- `sinh (x / 2) / (x / 2)` multiplied by `x / 2` is `sinh (x / 2)`, written without
division: `x * (sinh (x / 2) / (x / 2)) = e ^ (x / 2) - e ^ (-x / 2)`. -/
theorem X_mul_sinhHalfDivHalf_eq :
    X * sinhHalfDivHalf = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_rescale]
    simp
  | succ n => rw [coeff_succ_X_mul, sinhHalfDivHalf, coeff_mk]

/-- The sum in the definition, stopped at `k = n`, is the whole logarithm series: the
generating series of the sequence is one half of Mathlib's formal logarithm
`PowerSeries.logOf` of `sinh (x / 2) / (x / 2)`. -/
theorem mk_eq_half_logOf :
    PowerSeries.mk modifiedBernoulli = (1 / 2 : ℚ) • logOf sinhHalfDivHalf := by
  ext n
  rw [coeff_mk, modifiedBernoulli, coeff_smul, coeff_smul, coeff_sum_Icc_smul_sub_one_pow
    (constantCoeff_eq_one_of_X_mul_eq X_mul_sinhHalfDivHalf_eq)]

/-- For every index above `1` the modified Bernoulli number is the Bernoulli number divided
by `2 n n!`. -/
theorem eq_bernoulli_div (n : ℕ) (hn : 1 < n) :
    modifiedBernoulli n = bernoulli n / (2 * n * n.factorial) := by
  rw [← coeff_mk n modifiedBernoulli, mk_eq_half_logOf, coeff_smul,
    coeff_logOf_of_X_mul_eq X_mul_sinhHalfDivHalf_eq hn, smul_eq_mul]
  field_simp

/-- The relation of the sources with the Bernoulli numbers, `B (2 n) = 4 n (2 n)! b (2 n)`. -/
theorem bernoulli_two_mul_eq (n : ℕ) (hn : 0 < n) :
    bernoulli (2 * n) = 4 * n * (2 * n).factorial * modifiedBernoulli (2 * n) := by
  rw [eq_bernoulli_div (2 * n) (by omega)]
  have h1 : (n : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

open Real in
/-- The relation of the sources with the values of the Riemann zeta function at the even
positive integers: `ζ (2 n) = (-1) ^ (n + 1) * 2 n * (2 π) ^ (2 n) * b (2 n)`. -/
theorem riemannZeta_two_mul_eq (n : ℕ) (hn : n ≠ 0) :
    riemannZeta (2 * n) =
      (-1) ^ (n + 1) * (2 * n) * (2 * π) ^ (2 * n) * modifiedBernoulli (2 * n) := by
  rw [riemannZeta_two_mul_nat hn, bernoulli_two_mul_eq n (Nat.pos_of_ne_zero hn)]
  have h2 : (((2 * n).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have h3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h3]
  push_cast
  field_simp
  ring

/-- The first value of the sources: `b 2 = 1 / 48`. -/
theorem at_two : modifiedBernoulli 2 = 1 / 48 := by
  rw [eq_bernoulli_div 2 (by norm_num), bernoulli_two]
  norm_num [Nat.factorial]

/-- The second value of the sources: `b 4 = -1 / 5760`. -/
theorem at_four : modifiedBernoulli 4 = -1 / 5760 := by
  rw [eq_bernoulli_div 4 (by norm_num), bernoulli_four]
  norm_num [Nat.factorial]

/-- The third value of the sources: `b 6 = 1 / 362880`. -/
theorem at_six : modifiedBernoulli 6 = 1 / 362880 := by
  rw [eq_bernoulli_div 6 (by norm_num), bernoulli_six]
  norm_num [Nat.factorial]

/-- The constant term of `(1 / 2) log (sinh (x / 2) / (x / 2))` vanishes. -/
theorem at_zero : modifiedBernoulli 0 = 0 := by
  rw [← coeff_mk 0 modifiedBernoulli, mk_eq_half_logOf, coeff_smul,
    coeff_zero_eq_constantCoeff_apply,
    constantCoeff_logOf (constantCoeff_eq_one_of_X_mul_eq X_mul_sinhHalfDivHalf_eq), smul_zero]

/-- The series `(1 / 2) log (sinh (x / 2) / (x / 2))` is even: its odd coefficients vanish. -/
theorem at_odd (n : ℕ) (hn : Odd n) : modifiedBernoulli n = 0 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [eq_bernoulli_div n h, bernoulli_eq_zero_of_odd hn h, zero_div]
  · obtain rfl : n = 1 := by
      rcases hn with ⟨k, rfl⟩
      omega
    rw [← coeff_mk 1 modifiedBernoulli, mk_eq_half_logOf, coeff_smul,
      coeff_one_logOf_of_X_mul_eq X_mul_sinhHalfDivHalf_eq, smul_zero]

/-- The defining expansion in exponential form:
`x * exp (2 ∑ b n x ^ n) = e ^ (x / 2) - e ^ (-x / 2)`, that is,
`exp (2 ∑ b n x ^ n) = sinh (x / 2) / (x / 2)`. -/
theorem X_mul_exp_generating :
    X * (exp ℚ).subst ((2 : ℚ) • PowerSeries.mk modifiedBernoulli)
      = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ) := by
  have h : (2 : ℚ) • PowerSeries.mk modifiedBernoulli = logOf sinhHalfDivHalf := by
    rw [mk_eq_half_logOf, smul_smul]
    norm_num
  rw [h, exp_subst_logOf (constantCoeff_eq_one_of_X_mul_eq X_mul_sinhHalfDivHalf_eq),
    X_mul_sinhHalfDivHalf_eq]

/-- The modified Bernoulli numbers are not the numbers `B n / n !`: at `n = 2` the latter
is `1 / 12`. -/
theorem at_two_ne_bernoulli_div_factorial :
    modifiedBernoulli 2 ≠ bernoulli 2 / (2 : ℕ).factorial := by
  rw [at_two, bernoulli_two]
  norm_num [Nat.factorial]

end modifiedBernoulli
