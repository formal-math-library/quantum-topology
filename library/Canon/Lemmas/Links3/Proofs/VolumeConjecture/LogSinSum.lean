import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.LogSinTower
import Canon.Published3.VolumeConjecture.LogQuantumFactorial

/-!
# Sums of logarithms of sines and quantum factorials

The proof of the expansion for the figure-eight knot uses the sums of the numbers `log (2 sin
(kπ/N))` over `k = 1, …, n`. They are the logarithms of the quantum factorials at the root of unity
with angle `π / N`.

## Main result

* `Published3.Links.LogSinSum.partialSum_eq`: the sums are the logarithms of quantum factorials.
-/

namespace Published3.Links.LogSinSum

open VolumeConjecture.FigureEightExpansion

/-- The sum of the first `n` logarithms of sines is the logarithm of the quantum factorial of `n` at
the angle `π / N`. -/
theorem partialSum_eq (N n : ℕ) : partialSum N n = logQuantumFactorial (Real.pi / N) n := by
  rw [partialSum, logQuantumFactorial, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [logSin, Real.log_abs, Nat.cast_add, Nat.cast_one]
  congr 3
  ring

end Published3.Links.LogSinSum
