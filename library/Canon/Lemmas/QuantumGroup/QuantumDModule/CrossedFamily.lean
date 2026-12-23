/-
The cross relation of two families of matrices.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.FusionFamily

/-!
# Crossed families

`IsCrossed a b` is the cross relation `R₂₁ b₁ R₁₂ a₂ = a₂ R₂₁ b₁ R₂₁⁻¹` that, with fusion of each
family, makes two families of matrices the images of the canonical matrices of `D_q(U)`.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {X : Type*} [Ring X] [Algebra k X]

/-- The cross relation `R₂₁ b₁ R₁₂ a₂ = a₂ R₂₁ b₁ R₂₁⁻¹` of two families of matrices. -/
def IsCrossed (a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X) : Prop :=
  ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : X) * firstLeg k V.V W.V X (b V hV) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V X (a W hW) =
      secondLeg k V.V W.V X (a W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V X (b V hV) * ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ⊗ₜ[k] 1

end Hopf.RibbonCompletion
