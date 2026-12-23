/-
Vacua of a surface which is the disjoint union of two.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Finite
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Inserting

/-!
# Vacua of a disjoint union

If a compact Riemann surface is the disjoint union of the images of two, with their points and
coordinates, then the forms killed by the functions regular off the points are the tensor product
of those of the two surfaces, the value on a tensor of factors being the product of the values.

## Main results

* `FarTopology.ConformalBlocks.exists_dualAnnihilator_equiv_union`: the forms of a disjoint union.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

open CFT CFT.Propagation LieAlgebra QuantumGroup

/-- A holomorphic map into an open part is holomorphic as a map to the part. -/
theorem mdifferentiable_codRestrict {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (U : TopologicalSpace.Opens X) {g : Y → U}
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun y => (g y : X)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
  intro y
  obtain ⟨hc, hw⟩ := (mdifferentiableAt_iff _ _).1 (hd y)
  exact (mdifferentiableAt_iff _ _).2 ⟨IsInducing.subtypeVal.continuousAt_iff.2 hc, hw⟩

/-- The dual of a tensor product of two quotients, by forms killing the submodules. -/
theorem exists_dualAnnihilator_equiv_tensor {M M₁ M₂ : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] (R : Submodule ℂ M)
    (R₁ : Submodule ℂ M₁) (R₂ : Submodule ℂ M₂) [Module.Finite ℂ (M₁ ⧸ R₁)]
    [Module.Finite ℂ (M₂ ⧸ R₂)] (Θ : (M ⧸ R) ≃ₗ[ℂ] (M₁ ⧸ R₁) ⊗[ℂ] (M₂ ⧸ R₂)) :
    ∃ e : R₁.dualAnnihilator ⊗[ℂ] R₂.dualAnnihilator ≃ₗ[ℂ] R.dualAnnihilator,
      ∀ φ ψ m₁ m₂ m, Θ (R.mkQ m) = R₁.mkQ m₁ ⊗ₜ R₂.mkQ m₂ →
        (e (φ ⊗ₜ ψ)).1 m = φ.1 m₁ * ψ.1 m₂ := by
  refine ⟨((TensorProduct.congr R₁.dualQuotEquivDualAnnihilator.symm
      R₂.dualQuotEquivDualAnnihilator.symm).trans
    (TensorProduct.dualDistribEquiv ℂ (M₁ ⧸ R₁) (M₂ ⧸ R₂))).trans
    (Θ.dualMap.trans R.dualQuotEquivDualAnnihilator), fun φ ψ m₁ m₂ m hm => ?_⟩
  change TensorProduct.dualDistrib ℂ _ _
    (R₁.dualQuotEquivDualAnnihilator.symm φ ⊗ₜ R₂.dualQuotEquivDualAnnihilator.symm ψ)
      (Θ (R.mkQ m)) = _
  rw [hm, TensorProduct.dualDistrib_apply]
  rfl

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {X Y₁ Y₂ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [RiemannSurface Y₁]
  [CompactSpace Y₁] [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] [RiemannSurface Y₂] [CompactSpace Y₂]
  {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
  [DecidableEq κ₂]

/-- **Vacua of a disjoint union.**  A surface made of two has as forms the tensor product of
those of the two. -/
theorem exists_dualAnnihilator_equiv_union (P : InsertionData X ι) (Q₁ : InsertionData Y₁ κ₁)
    (Q₂ : InsertionData Y₂ κ₂) (u : κ₁ ⊕ κ₂ ≃ ι) {g₁ : Y₁ → X} {g₂ : Y₂ → X}
    (hd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hd₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂)
    (hi₁ : Injective g₁) (hi₂ : Injective g₂) (hcompl : IsCompl (range g₁) (range g₂))
    (hpt₁ : ∀ k, g₁ (Q₁.point k) = P.point (u (.inl k)))
    (hpt₂ : ∀ k, g₂ (Q₂.point k) = P.point (u (.inr k)))
    (hco₁ : ∀ k, (fun y => P.coord (u (.inl k)) (g₁ y)) =ᶠ[𝓝 (Q₁.point k)] Q₁.coord k)
    (hco₂ : ∀ k, (fun y => P.coord (u (.inr k)) (g₂ y)) =ᶠ[𝓝 (Q₂.point k)] Q₂.coord k)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (lab₁ : κ₁ → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (lab₂ : κ₂ → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (hl₁ : lab₁ = fun k => lab (u (.inl k))) (hl₂ : lab₂ = fun k => lab (u (.inr k))) :
    ∃ e : (conformalRelations Q₁ fun k => slRep hN (lab₁ k)).dualAnnihilator ⊗[ℂ]
          (conformalRelations Q₂ fun k => slRep hN (lab₂ k)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations P fun i => slRep hN (lab i)).dualAnnihilator,
      ∀ φ ψ (v₁ : ∀ k, slModule hN (lab₁ k)) (v₂ : ∀ k, slModule hN (lab₂ k))
        (v : ∀ i, slModule hN (lab i)),
        (∀ k, HEq (v (u (.inl k))) (v₁ k)) → (∀ k, HEq (v (u (.inr k))) (v₂ k)) →
          (e (φ ⊗ₜ ψ)).1 (PiTensorProduct.tprod ℂ v) =
            φ.1 (PiTensorProduct.tprod ℂ v₁) * ψ.1 (PiTensorProduct.tprod ℂ v₂) := by
  subst hl₁ hl₂
  have hopen : ∀ {A B : Set X}, IsCompl A B → IsCompact B → IsOpen A := fun h hB => by
    rw [← h.symm.compl_eq]
    exact hB.isClosed.isOpen_compl
  let U : TopologicalSpace.Opens X :=
    ⟨range g₁, hopen hcompl (isCompact_range hd₂.continuous)⟩
  let V : TopologicalSpace.Opens X :=
    ⟨range g₂, hopen hcompl.symm (isCompact_range hd₁.continuous)⟩
  let h₁ : Y₁ ≃ₜ U := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective g₁ hi₁)
    (hd₁.continuous.codRestrict fun y => mem_range_self y)
  let h₂ : Y₂ ≃ₜ V := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective g₂ hi₂)
    (hd₂.continuous.codRestrict fun y => mem_range_self y)
  have hU : ∀ k, P.point (u (.inl k)) ∈ U := fun k => ⟨_, hpt₁ k⟩
  have hV : ∀ k, P.point (u (.inr k)) ∈ V := fun k => ⟨_, hpt₂ k⟩
  have he₁ : (leftPart U P u hU).expansions = Q₁.expansions :=
    expansions_eq_of_holomorphic _ Q₁ h₁ (mdifferentiable_codRestrict U (g := h₁) hd₁)
      (fun k => Subtype.ext (hpt₁ k)) hco₁
  have he₂ : (rightPart P V u hV).expansions = Q₂.expansions :=
    expansions_eq_of_holomorphic _ Q₂ h₂ (mdifferentiable_codRestrict V (g := h₂) hd₂)
      (fun k => Subtype.ext (hpt₂ k)) hco₂
  have hr₁ : tupleRelations (fun k => slRep hN (lab (u (.inl k)))) (leftPart U P u hU).expansions =
      conformalRelations Q₁ fun k => slRep hN (lab (u (.inl k))) := by
    rw [conformalRelations_eq_tupleRelations, he₁]
  have hr₂ : tupleRelations (fun k => slRep hN (lab (u (.inr k)))) (rightPart P V u hV).expansions =
      conformalRelations Q₂ fun k => slRep hN (lab (u (.inr k))) := by
    rw [conformalRelations_eq_tupleRelations, he₂]
  have := finite_quotient_conformalRelations_sl hN Q₁ fun k => lab (u (.inl k))
  have := finite_quotient_conformalRelations_sl hN Q₂ fun k => lab (u (.inr k))
  let Θ := (coinvariantsSplitEquiv U P V hcompl u hU hV fun i => slRep hN (lab i)).trans
    (TensorProduct.congr (Submodule.quotEquivOfEq _ _ hr₁) (Submodule.quotEquivOfEq _ _ hr₂))
  obtain ⟨e, he⟩ := exists_dualAnnihilator_equiv_tensor _ _ _ Θ
  refine ⟨e, fun φ ψ v₁ v₂ v h₁' h₂' => he φ ψ _ _ _ ?_⟩
  obtain rfl : (fun k => v (u (.inl k))) = v₁ := funext fun k => eq_of_heq (h₁' k)
  obtain rfl : (fun k => v (u (.inr k))) = v₂ := funext fun k => eq_of_heq (h₂' k)
  refine (congrArg (TensorProduct.congr (Submodule.quotEquivOfEq _ _ hr₁)
    (Submodule.quotEquivOfEq _ _ hr₂)) (coinvariantsSplitEquiv_mk U P V hcompl u hU hV
      (fun i => slRep hN (lab i)) v)).trans ?_
  rfl

end FarTopology.ConformalBlocks

end
