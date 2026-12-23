import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.QuantumGroup.UnrolledTensor

/-!
# The duality of weight modules of the unrolled quantum group

## Main statements

* `QuantumGroup.UnrolledSl2.WeightModuleB.rightDual_duality`: the action on the dual of a weight
  module, the evaluation and the coevaluation.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.UnrolledSl2.WeightModuleB

variable {r : ℕ} [NeZero r]

/-- **The dual of a weight module** `V` is the space of linear forms on `V`. An element `x` acts on
it by the transpose of the antipode `S x`, the evaluation is `φ ⊗ v ↦ φ v`, and the coevaluation
takes `1` to `∑ eᵢ ⊗ eᵢ*` for every basis `eᵢ` of `V`. -/
theorem rightDual_duality (V : WeightModuleB r) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ V.obj.V) :
    ∃ e : (Vᘁ).obj.V ≃ₗ[ℂ] Module.Dual ℂ V.obj.V,
      (∀ x φ v, e ((Vᘁ).obj.ρ x φ) v = e φ (V.obj.ρ (HopfAlgebra.antipode ℂ x) v)) ∧
      (∀ φ v, (ε_ V Vᘁ).hom.1 (φ ⊗ₜ v) = e φ v) ∧
      (η_ V Vᘁ).hom.1 (1 : ℂ) = ∑ i, b i ⊗ₜ e.symm (b.coord i) := by
  exact ⟨.refl ℂ _, fun _ _ _ => rfl, fun _ _ => rfl, coevaluation_apply_one_eq_sum b⟩

end QuantumGroup.UnrolledSl2.WeightModuleB
