import Canon.Lemmas.VolumeConjecture.OddRootFactorial
import Canon.Published3.VolumeConjecture.LogQuantumFactorial

/-!
# Quantum factorials at the roots of unity of odd order

The estimates for the Turaev–Viro invariants use the logarithms of the quantum factorials at
`e^{2πi/r}`. They are values of `Published3.logQuantumFactorial`.
-/

namespace Published3.Links.LogQuantumFactorial

/-- The logarithm of the quantum factorial `{n}!` in the estimates is that at `e^{2πi/r}`. -/
theorem oddRootLogFactorial_eq (r n : ℕ) :
    VolumeConjecture.oddRootLogFactorial r n = logQuantumFactorial (2 * Real.pi / r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [VolumeConjecture.oddRootLogFactorial, Finset.sum_range_succ, logQuantumFactorial,
      Finset.sum_Icc_succ_top (by omega), Nat.cast_add_one]
    exact congrArg (· + _) ih

end Published3.Links.LogQuantumFactorial
