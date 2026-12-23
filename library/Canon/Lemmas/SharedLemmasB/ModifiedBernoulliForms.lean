import Canon.NumberTheory.ModifiedBernoulli

/-!
# Another form of the modified Bernoulli numbers

The modified Bernoulli numbers are the coefficients of half the logarithm of `sinh (x/2) / (x/2)`.
The library takes this series from the difference of two exponentials; elsewhere its coefficients
are written out. The two series are equal, and so are the numbers.

## Main results

* `sinhHalfDivHalf_eq`: the series with its coefficients written out.
* `modifiedBernoulli_eq`: the numbers in terms of it, coefficient by coefficient.
-/

namespace SharedLemmasB.ModifiedBernoulliForms

open PowerSeries
open scoped Nat

/-- The series `sinh (x/2) / (x/2)` has the coefficient `1 / (2^n (n+1)!)` at an even `n` and no
term of odd degree. -/
theorem sinhHalfDivHalf_eq :
    sinhHalfDivHalf = .mk fun n => if Even n then 1 / ((2 : ℚ) ^ n * (n + 1)!) else 0 := by
  ext n
  rw [sinhHalfDivHalf, coeff_mk, coeff_mk, map_sub, coeff_rescale, coeff_rescale, coeff_exp]
  have hf : ((n + 1)! : ℚ) ≠ 0 := by positivity
  split_ifs with h
  · rw [Odd.neg_pow h.add_one, one_div_pow]
    simp only [eq_ratCast, Rat.cast_id]
    field_simp
    ring
  · rw [Even.neg_pow (Nat.not_even_iff_odd.1 h).add_one, sub_self]

/-- The modified Bernoulli numbers as the coefficients of half the logarithm of the series with
its coefficients written out. -/
theorem modifiedBernoulli_eq (n : ℕ) :
    modifiedBernoulli n = 1 / 2 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) / k *
      coeff n (((.mk fun n => if Even n then 1 / ((2 : ℚ) ^ n * (n + 1)!) else 0) - 1) ^ k) := by
  rw [modifiedBernoulli, ← sinhHalfDivHalf_eq, coeff_smul, map_sum, smul_eq_mul]
  simp only [coeff_smul, smul_eq_mul]

end SharedLemmasB.ModifiedBernoulliForms
