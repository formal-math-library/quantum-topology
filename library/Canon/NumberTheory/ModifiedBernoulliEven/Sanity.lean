/-
Tests for the modified Bernoulli numbers `b₂ₙ`.
-/
import Canon.NumberTheory.ModifiedBernoulliEven
import Canon.NumberTheory.ModifiedBernoulli.Sanity
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Tests for `evenModifiedBernoulli`

The generating series in the form printed in the sources,
`∑ b₂ₙ x ^ (2 n) = (1 / 2) log (sinh (x / 2) / (x / 2))`, the three printed values, the relation
`b₂ₙ = B₂ₙ / (4 n (2 n)!)` with the Bernoulli numbers for `n ≥ 1`, the value `0` at `n = 0`, the
alternation of the signs, and the comparison with `modifiedBernoulli`.
-/

namespace evenModifiedBernoulli

open PowerSeries

/-- The sequence is the even-indexed part of `modifiedBernoulli`. -/
theorem eq_modifiedBernoulli (n : ℕ) : evenModifiedBernoulli n = modifiedBernoulli (2 * n) :=
  rfl

/-- The expansion of the sources: `∑ b₂ₙ x ^ (2 n) = (1 / 2) log (sinh (x / 2) / (x / 2))`,
the left side being the series `∑ b₂ₙ y ^ n` with `x ^ 2` put for `y`. In particular the
series on the right is even and the numbers `b₂ₙ` are all of its coefficients. -/
theorem expand_mk_eq_half_logOf :
    expand 2 two_ne_zero (PowerSeries.mk evenModifiedBernoulli)
      = (1 / 2 : ℚ) • logOf sinhHalfDivHalf := by
  rw [← modifiedBernoulli.mk_eq_half_logOf]
  ext m
  rw [coeff_expand, coeff_mk]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_mk, Nat.mul_div_cancel_left k two_pos, evenModifiedBernoulli]
  · rw [coeff_mk, modifiedBernoulli.at_odd m (Nat.not_even_iff_odd.mp fun h' => h h'.two_dvd)]

/-- Each number is the coefficient of `x ^ (2 n)` in `(1 / 2) log (sinh (x / 2) / (x / 2))`,
the logarithm being Mathlib's formal one. -/
theorem eq_coeff_half_logOf (n : ℕ) :
    evenModifiedBernoulli n = coeff (2 * n) ((1 / 2 : ℚ) • logOf sinhHalfDivHalf) := by
  rw [← expand_mk_eq_half_logOf, coeff_expand_mul, coeff_mk]

/-- The relation of the sources with the Bernoulli numbers: `b₂ₙ = B₂ₙ / (4 n (2 n)!)` for
`n ≥ 1`. -/
theorem eq_bernoulli_div (n : ℕ) (hn : 1 ≤ n) :
    evenModifiedBernoulli n = bernoulli (2 * n) / (4 * n * (2 * n).factorial) := by
  rw [evenModifiedBernoulli, modifiedBernoulli.bernoulli_two_mul_eq n hn]
  have h1 : (n : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- The first value of the sources: `b₂ = 1 / 48`. -/
theorem at_one : evenModifiedBernoulli 1 = 1 / 48 :=
  modifiedBernoulli.at_two

/-- The second value of the sources: `b₄ = -1 / 5760`. -/
theorem at_two : evenModifiedBernoulli 2 = -1 / 5760 :=
  modifiedBernoulli.at_four

/-- The third value of the sources: `b₆ = 1 / 362880`. -/
theorem at_three : evenModifiedBernoulli 3 = 1 / 362880 :=
  modifiedBernoulli.at_six

/-- At `n = 0`, outside the range of the sources, the value is the constant term of the
series, which vanishes. -/
theorem at_zero : evenModifiedBernoulli 0 = 0 :=
  modifiedBernoulli.at_zero

/-- The signs alternate, beginning with `b₂ > 0`: the number `(-1) ^ (n + 1) b₂ₙ` is positive
for `n ≥ 1`, being a positive multiple of `ζ (2 n) = ∑ 1 / k ^ (2 n)`. In particular no `b₂ₙ`
with `n ≥ 1` vanishes. -/
theorem neg_one_pow_mul_pos (n : ℕ) (hn : n ≠ 0) :
    0 < (-1) ^ (n + 1) * evenModifiedBernoulli n := by
  have hs := hasSum_zeta_nat hn
  have hpos : 0 < (-1 : ℝ) ^ (n + 1) * 2 ^ (2 * n - 1) * Real.pi ^ (2 * n)
      * bernoulli (2 * n) / (2 * n).factorial := by
    refine lt_of_lt_of_le ?_ (le_hasSum hs 1 fun k _ => by positivity)
    norm_num
  rw [eq_bernoulli_div n (Nat.one_le_iff_ne_zero.mpr hn)]
  have h1 : (0 : ℝ) < 2 ^ (2 * n - 1) * Real.pi ^ (2 * n) / (2 * n).factorial := by positivity
  have h2 : (0 : ℝ) < (-1) ^ (n + 1) * bernoulli (2 * n) := by
    by_contra h
    rw [not_lt] at h
    have h3 : (-1 : ℝ) ^ (n + 1) * 2 ^ (2 * n - 1) * Real.pi ^ (2 * n)
        * bernoulli (2 * n) / (2 * n).factorial
        = (-1 : ℝ) ^ (n + 1) * bernoulli (2 * n)
          * (2 ^ (2 * n - 1) * Real.pi ^ (2 * n) / (2 * n).factorial) := by ring
    rw [h3] at hpos
    exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h h1.le))
  have h4 : (0 : ℚ) < (-1) ^ (n + 1) * bernoulli (2 * n) := by exact_mod_cast h2
  have h5 : (0 : ℚ) < 4 * n * (2 * n).factorial := by positivity
  rw [← mul_div_assoc]
  exact div_pos h4 h5

/-- The numbers `b₂ₙ` are not the numbers `B₂ₙ / (2 n)!` of the generating series
`x / (e ^ x - 1)`: at `n = 1` the latter is `1 / 12`. -/
theorem at_one_ne_bernoulli_div_factorial :
    evenModifiedBernoulli 1 ≠ bernoulli (2 * 1) / (2 * 1).factorial := by
  rw [at_one, mul_one, bernoulli_two]
  norm_num [Nat.factorial]

end evenModifiedBernoulli
