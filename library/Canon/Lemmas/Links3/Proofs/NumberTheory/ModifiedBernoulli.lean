import Canon.NumberTheory.ModifiedBernoulli
import Canon.Other.Proofs.FiniteType.Wheeling.ModifiedBernoulli

/-!
# Modified Bernoulli numbers

The proofs about the wheels element write the series `sinh (x / 2) / (x / 2)` by its coefficients
`1 / (2 ^ n (n + 1)!)` for even `n`, and the official definition as a difference of exponential
series divided by `x`.  The two series are equal, and so are the modified Bernoulli numbers that
they define.

## Main results

* `Published3.Links.sinhHalfDivHalf_eq`
* `Published3.Links.modifiedBernoulli_eq`
-/

namespace Published3.Links

/-- The two series `sinh (x / 2) / (x / 2)` are equal. -/
theorem sinhHalfDivHalf_eq :
    Canon.FiniteType.sinhHalfDivHalf = PowerSeries.sinhHalfDivHalf := by
  ext n
  rw [Canon.FiniteType.sinhHalfDivHalf, PowerSeries.sinhHalfDivHalf, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, neg_pow, ← sub_mul]
  split_ifs with h
  · rw [h.add_one.neg_one_pow, pow_succ]
    simp
    ring
  · rw [(Nat.not_even_iff_odd.1 h).add_one.neg_one_pow]
    simp

/-- **Modified Bernoulli numbers**: the two sequences are equal. -/
theorem modifiedBernoulli_eq : Canon.FiniteType.modifiedBernoulli = modifiedBernoulli := by
  funext n
  simp [Canon.FiniteType.modifiedBernoulli, modifiedBernoulli, sinhHalfDivHalf_eq]

end Published3.Links
