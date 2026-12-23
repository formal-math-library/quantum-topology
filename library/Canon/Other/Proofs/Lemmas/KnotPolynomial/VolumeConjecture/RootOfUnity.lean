import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The root of unity of the volume conjecture

The coloured invariants of the volume conjecture are taken at `exp (2π i / N)`.

## Main definitions

* `Canon.QuantumDilog.root`
-/

noncomputable section

open Complex

namespace Canon.QuantumDilog

/-- The root of unity `exp (2π i / N)`. -/
def root (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)

/-- The root has exact order `N`. -/
theorem isPrimitiveRoot_root {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N hN

end Canon.QuantumDilog

end
