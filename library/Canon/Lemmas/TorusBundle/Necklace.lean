import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Modular

/-!
# The words of the necklaces of torus bundles

Surgery on a necklace of an even number of rings round an unknot with framing `0` gives a torus
bundle over the circle, whose monodromy is the alternating product of the two elementary shears
to the powers of the framings.

## Main definitions

* `Canon.necklaceFraming`: the framings by position;
* `Canon.necklaceWord`: the monodromy.
-/

noncomputable section

open scoped MatrixGroups

namespace Canon

/-- The framings of a necklace by position: `0` on the unknot, the given ones on the rings. -/
def necklaceFraming {m : ℕ} (a : Fin (2 * m) → ℤ) : Fin (2 * m + 1) → ℤ :=
  Fin.cons 0 a

/-- The monodromy of a necklace: the alternating product of the shears
`T ^ a` and `S T ^ a S⁻¹`, the first ring giving the first factor. -/
def necklaceWord {m : ℕ} (a : Fin (2 * m) → ℤ) : SL(2, ℤ) :=
  ((List.ofFn fun j : Fin m =>
    ModularGroup.T ^ a ⟨2 * j, by omega⟩ *
      (ModularGroup.S * ModularGroup.T ^ a ⟨2 * j + 1, by omega⟩ * ModularGroup.S⁻¹))).prod

end Canon

end
