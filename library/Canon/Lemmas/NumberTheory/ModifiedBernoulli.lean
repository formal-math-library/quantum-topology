/-
The modified Bernoulli numbers in terms of the Bernoulli numbers.
-/
import Canon.Lemmas.PowerSeries.LogOf
import Canon.NumberTheory.ModifiedBernoulli

/-!
# Modified Bernoulli numbers and Bernoulli numbers

`modifiedBernoulli n = bernoulli n / (2 * n * n !)` for `1 < n`, hence the values `1 / 48`,
`-1 / 5760`, `1 / 362880` at `2`, `4`, `6` and the vanishing at odd indices; the generating
series in exponential form, `exp (2 ∑ b n x ^ n) = sinh (x / 2) / (x / 2)`.
-/

open PowerSeries

namespace PowerSeries

/-- `x * (sinh (x / 2) / (x / 2)) = e ^ (x / 2) - e ^ (-x / 2)`. -/
theorem X_mul_sinhHalfDivHalf :
    X * sinhHalfDivHalf = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_rescale]
    simp
  | succ n => rw [coeff_succ_X_mul, sinhHalfDivHalf, coeff_mk]

/-- The series `sinh (x / 2) / (x / 2)` has constant term `1`. -/
theorem constantCoeff_sinhHalfDivHalf : constantCoeff sinhHalfDivHalf = 1 :=
  constantCoeff_eq_one_of_X_mul_eq X_mul_sinhHalfDivHalf

end PowerSeries

/-- The modified Bernoulli numbers are the coefficients of one half of the formal logarithm
`PowerSeries.logOf` of `sinh (x / 2) / (x / 2)`: the sum in their definition, stopped at
`k = n`, is the whole logarithm series. -/
theorem modifiedBernoulli_eq_coeff_logOf (n : ℕ) :
    modifiedBernoulli n = coeff n ((1 / 2 : ℚ) • logOf sinhHalfDivHalf) := by
  rw [modifiedBernoulli, coeff_smul, coeff_smul,
    coeff_sum_Icc_smul_sub_one_pow constantCoeff_sinhHalfDivHalf]

/-- The modified Bernoulli number of index `0` vanishes. -/
theorem modifiedBernoulli_zero : modifiedBernoulli 0 = 0 := by
  rw [modifiedBernoulli_eq_coeff_logOf, coeff_smul, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_logOf constantCoeff_sinhHalfDivHalf, smul_zero]

/-- The modified Bernoulli number of index `1` vanishes. -/
theorem modifiedBernoulli_one : modifiedBernoulli 1 = 0 := by
  rw [modifiedBernoulli_eq_coeff_logOf, coeff_smul,
    coeff_one_logOf_of_X_mul_eq X_mul_sinhHalfDivHalf, smul_zero]

/-- For `1 < n` the modified Bernoulli number `b n` is the Bernoulli number `B n` divided by
`2 * n * n !`. -/
theorem modifiedBernoulli_eq_bernoulli {n : ℕ} (hn : 1 < n) :
    modifiedBernoulli n = bernoulli n / (2 * n * n.factorial) := by
  rw [modifiedBernoulli_eq_coeff_logOf, coeff_smul,
    coeff_logOf_of_X_mul_eq X_mul_sinhHalfDivHalf hn, smul_eq_mul]
  field_simp

/-- The modified Bernoulli numbers of odd index vanish. -/
theorem modifiedBernoulli_of_odd {n : ℕ} (hn : Odd n) : modifiedBernoulli n = 0 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [modifiedBernoulli_eq_bernoulli h, bernoulli_eq_zero_of_odd hn h, zero_div]
  · obtain rfl : n = 1 := by
      rcases hn with ⟨k, rfl⟩
      omega
    exact modifiedBernoulli_one

/-- The relation `b (2 n) = B (2 n) / (4 n (2 n)!)` between the modified Bernoulli numbers
and the Bernoulli numbers. -/
theorem modifiedBernoulli_two_mul {n : ℕ} (hn : 0 < n) :
    modifiedBernoulli (2 * n) = bernoulli (2 * n) / (4 * n * (2 * n).factorial) := by
  rw [modifiedBernoulli_eq_bernoulli (by omega)]
  push_cast
  ring

/-- `b 2 = 1 / 48`. -/
theorem modifiedBernoulli_two : modifiedBernoulli 2 = 1 / 48 := by
  rw [modifiedBernoulli_eq_bernoulli (by norm_num), bernoulli_two]
  norm_num [Nat.factorial]

/-- `b 4 = -1 / 5760`. -/
theorem modifiedBernoulli_four : modifiedBernoulli 4 = -1 / 5760 := by
  rw [modifiedBernoulli_eq_bernoulli (by norm_num), bernoulli_four]
  norm_num [Nat.factorial]

/-- `b 6 = 1 / 362880`. -/
theorem modifiedBernoulli_six : modifiedBernoulli 6 = 1 / 362880 := by
  rw [modifiedBernoulli_eq_bernoulli (by norm_num), bernoulli_six]
  norm_num [Nat.factorial]

/-- The generating series of the modified Bernoulli numbers, doubled, is the formal logarithm
of `sinh (x / 2) / (x / 2)`. -/
theorem two_smul_mk_modifiedBernoulli :
    (2 : ℚ) • PowerSeries.mk modifiedBernoulli = logOf sinhHalfDivHalf := by
  ext n
  rw [coeff_smul, coeff_mk, modifiedBernoulli_eq_coeff_logOf, coeff_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  norm_num

/-- `exp (2 ∑ b n x ^ n) = sinh (x / 2) / (x / 2)`. -/
theorem exp_subst_two_smul_mk_modifiedBernoulli :
    (exp ℚ).subst ((2 : ℚ) • PowerSeries.mk modifiedBernoulli) = sinhHalfDivHalf := by
  rw [two_smul_mk_modifiedBernoulli, exp_subst_logOf constantCoeff_sinhHalfDivHalf]
