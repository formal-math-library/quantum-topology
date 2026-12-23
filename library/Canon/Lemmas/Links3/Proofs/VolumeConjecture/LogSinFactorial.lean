import Canon.Lemmas.VolumeConjecture.QuantumFactorial
import Canon.Published3.VolumeConjecture.LogQuantumFactorial

/-!
# The logarithm of a quantum factorial at `exp (2πi / n)`

## Main result

* `Published3.Links.LogSinFactorial.logSinFactorial_eq`
-/

namespace Published3.Links.LogSinFactorial

/-- The sum of the numbers `log |2 sin (jπ/n)|` in the proofs is the official logarithm of the
quantum factorial, at the angle `π / n`. -/
theorem logSinFactorial_eq (n k : ℕ) :
    VolumeConjecture.logSinFactorial n k = logQuantumFactorial (Real.pi / n) k := by
  simp_rw [VolumeConjecture.logSinFactorial, logQuantumFactorial, ← Nat.cast_add_one]
  rw [Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun j : ℕ => Real.log |2 * Real.sin (j * (Real.pi / n))|) 0 k 1, zero_add]
  rfl

end Published3.Links.LogSinFactorial
