import Canon.Other.Proofs.CharacterVariety.BoundaryClass
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# Classes of curves under homeomorphisms
-/

noncomputable section

open Topology Set

namespace Canon.CharacterVariety

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A homeomorphism `φ` pulls a curve whose class is the image of `g`, moved along `δ`, back to a
curve of class `g`. -/
theorem HasClassUpToSign.preimage_homeomorph (φ : S ≃ₜ T) {s₀ : S} {x₀ : T}
    (δ : Path (φ s₀) x₀)
    {g : FundamentalGroup S s₀} {C : Set T}
    (h : HasClassUpToSign C (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map (φ : C(S, T)) s₀ g))) :
    HasClassUpToSign (φ ⁻¹' C) g := by
  obtain ⟨c, hc, rfl, γ, hγ⟩ := h
  let ψ : C(T, S) := ⟨φ.symm, φ.symm.continuous⟩
  have hs : ψ (φ s₀) = s₀ := φ.symm_apply_apply s₀
  have hback : ∀ g', FundamentalGroup.mapOfEq ψ hs
      (FundamentalGroup.map (φ : C(S, T)) s₀ g') = g' := fun g' => by
    have hid : ψ.comp (φ : C(S, T)) = ContinuousMap.id S :=
      ContinuousMap.ext φ.symm_apply_apply
    rw [show FundamentalGroup.map (φ : C(S, T)) s₀ g' =
        FundamentalGroup.mapOfEq (φ : C(S, T)) rfl g' from
      ((FundamentalGroup.mapOfEq_apply _ _ _).trans
        (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm]
    refine (mapOfEq_comp ψ (φ : C(S, T)) rfl hs hs g').trans
      ((mapOfEq_congr hid hs rfl g').trans ?_)
    exact ((FundamentalGroup.mapOfEq_apply _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).trans (fundamentalGroup_map_id g')
  have hcast : ∀ (u : S) (hu : ψ (φ s₀) = u) (z : FundamentalGroup T (φ s₀)),
      FundamentalGroup.fundamentalGroupMulEquivOfPath
          (((δ.trans γ).map ψ.continuous).cast hu.symm rfl) (FundamentalGroup.mapOfEq ψ hu z) =
        FundamentalGroup.map ψ (c 1) (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fundamentalGroupMulEquivOfPath δ z)) := by
    rintro _ rfl z
    rw [Path.cast_rfl_rfl, ← equivOfPath_trans, map_equivOfPath, FundamentalGroup.mapOfEq_apply]
    exact congrArg _ (Path.Homotopic.Quotient.cast_rfl_rfl _)
  refine ⟨ψ.comp c, φ.symm.isEmbedding.comp hc, ?_,
    ((δ.trans γ).map ψ.continuous).cast hs.symm rfl, ?_⟩
  · rw [ContinuousMap.coe_comp, range_comp]
    exact congrFun φ.image_symm _
  have key : ∀ g', (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (curveClass c) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map (φ : C(S, T)) s₀ g') →
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (((δ.trans γ).map ψ.continuous).cast hs.symm rfl)).symm (curveClass (ψ.comp c)) = g' :=
    fun g' hg' => by
    refine (MulEquiv.symm_apply_eq _).2 ?_
    have h1 := hcast s₀ hs (FundamentalGroup.map (φ : C(S, T)) s₀ g')
    rw [hback, ← hg', MulEquiv.apply_symm_apply] at h1
    exact (fundamentalGroup_map_comp ψ c _).trans h1.symm
  rcases hγ with hγ | hγ
  · exact .inl (key g hγ)
  · exact .inr (key g⁻¹ (hγ.trans ((congrArg _ (map_inv _ g)).trans (map_inv _ _)).symm))

end Canon.CharacterVariety
