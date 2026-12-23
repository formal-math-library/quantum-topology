/-
Products of two subspaces in the disjoint union of the coordinates.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Products of two subspaces

## Main results

* `SkeinStructure.PlaneCurve.mem_pairSubspace_iff`, `SkeinStructure.PlaneCurve.pairSubspace_inj`.
* `SkeinStructure.PlaneCurve.finrank_pairSubspace`.
-/

open Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type}

/-- Membership in a product of subspaces. -/
theorem mem_pairSubspace_iff {W : Submodule ℂ (ι → ℂ)} {U : Submodule ℂ (κ → ℂ)}
    {v : ι ⊕ κ → ℂ} : v ∈ pairSubspace W U ↔ v ∘ Sum.inl ∈ W ∧ v ∘ Sum.inr ∈ U :=
  Iff.rfl

/-- A product of subspaces determines both. -/
theorem pairSubspace_inj {W W' : Submodule ℂ (ι → ℂ)} {U U' : Submodule ℂ (κ → ℂ)} :
    pairSubspace W U = pairSubspace W' U' ↔ W = W' ∧ U = U' := by
  refine ⟨fun h => ⟨Submodule.ext fun v => ?_, Submodule.ext fun v => ?_⟩,
    fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  · have := (iff_of_eq (congrArg (Sum.elim v (0 : κ → ℂ) ∈ ·) h))
    simpa [mem_pairSubspace_iff] using this
  · have := (iff_of_eq (congrArg (Sum.elim (0 : ι → ℂ) v ∈ ·) h))
    simpa [mem_pairSubspace_iff] using this

variable [Fintype ι] [Fintype κ]

/-- The dimension of a product of two subspaces. -/
theorem finrank_pairSubspace (W : Submodule ℂ (ι → ℂ)) (U : Submodule ℂ (κ → ℂ)) :
    finrank ℂ (pairSubspace W U) = finrank ℂ W + finrank ℂ U := by
  let e : pairSubspace W U ≃ₗ[ℂ] W × U :=
    { toFun := fun v => (⟨v.1 ∘ Sum.inl, v.2.1⟩, ⟨v.1 ∘ Sum.inr, v.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨Sum.elim v.1.1 v.2.1, v.1.2, v.2.2⟩
      left_inv := fun v => Subtype.ext (Sum.elim_comp_inl_inr v.1)
      right_inv := fun v => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

end SkeinStructure.PlaneCurve

end
