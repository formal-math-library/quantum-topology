/-
The relations of the quasi-R-matrix that stay in the Borel algebra.
-/
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# Intertwiners of the raising generators

The relations of the quasi-R-matrix of a pair of generators of the node `0` for the `e_o` alone.
They determine it (`Loop.isRaisingIntertwiner_unique`), and imply those for the `f_o`
(`Loop.intertwinesCoproductLowering`), so the development works with them.

## Main definitions

* `QuantumGroup.QuantumAffine.IsRaisingIntertwiner`.
-/

namespace QuantumGroup.QuantumAffine

open TensorProduct

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- A normalised family of components in the spaces `U^+_β ⊗ U^-_{-β}` of a pair of generators of
the node `0` that intertwines the coproducts of every `e_o`. -/
def IsRaisingIntertwiner (e₀ : borel C q) (f₀ : QuantumLoop C q)
    (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) : Prop :=
  IsNodeZeroPair C q e₀ f₀ ∧ Θ 0 = 1 ∧ (∀ β, Θ β ∈ degreePart C q e₀ f₀ β) ∧
    ∀ (β : Option I → ℕ) (o : Option I), IntertwinesCoproduct C q e₀ Θ β o

end QuantumGroup.QuantumAffine
