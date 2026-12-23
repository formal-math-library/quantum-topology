/-
The path covers of capped and bordered surfaces fill.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Fillable
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.SurfaceAsphericity

/-!
# The path covers of surfaces fill

Closed surfaces of positive genus are aspherical, and so is a surface with one boundary circle, a
retract of a closed surface less a point.  So their simplices with classes of paths fill.

## Main results

* `StableMappingClass.Recon.subsingleton_homotopyGroup_of_bordered`.
* `StableMappingClass.Recon.trivialFibrations_pathCover_of_closed`.
* `StableMappingClass.Recon.trivialFibrations_pathCover_of_bordered`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Set Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- **The path cover of a closed surface of positive genus fills.** -/
theorem trivialFibrations_pathCover_of_closed {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (hg : 1 ≤ g) (p : X) :
    SSet.trivialFibrations (toUnit (PathCover p)) :=
  have := hX.pathConnectedSpace
  trivialFibrations_toUnit_pathCover fun x _ hn =>
    IsOfType.subsingleton_homotopyGroup_of_closed hX hg x hn

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The capped surface less the centre retracts onto the surface.** -/
theorem exists_retraction_toPunctured {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (κ : QuantumRep.Capping S X 1) :
    ∃ r : C(({κ.disc 0 0}ᶜ : Set X), S), ∀ x, r (toPunctured κ x) = x := by
  classical
  have hD : IsOpenEmbedding (κ.disc 0) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous
      (κ.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
        ((κ.contMDiff_disc 0).of_le (by simp)) (κ.bijective_mfderiv_disc 0))
  let T := hD.toOpenPartialHomeomorph (κ.disc 0)
  have hT : ∀ v, T.symm (κ.disc 0 v) = v := fun v => T.left_inv (mem_univ v)
  let push : X → X := fun y => κ.disc 0 (‖T.symm y‖⁻¹ • T.symm y)
  let f : X → X := fun y => if y ∈ range κ.map then y else push y
  have hB : IsClosed (κ.disc 0 '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image (κ.contMDiff_disc 0).continuous).isClosed
  have hcover : ∀ y, y ∉ range κ.map → y ∈ κ.disc 0 '' ball 0 1 := fun y hy => by
    rwa [range_map_eq κ, mem_compl_iff, not_not] at hy
  have hf : ContinuousOn f {κ.disc 0 0}ᶜ := by
    have hA : ContinuousOn f (range κ.map) :=
      continuousOn_id.congr fun y hy => if_pos hy
    have hB' : ContinuousOn f (κ.disc 0 '' closedBall 0 1 ∩ {κ.disc 0 0}ᶜ) := by
      have hpush : ContinuousOn push (κ.disc 0 '' closedBall 0 1 ∩ {κ.disc 0 0}ᶜ) := by
        have hsymm : ContinuousOn T.symm (κ.disc 0 '' closedBall 0 1 ∩ {κ.disc 0 0}ᶜ) :=
          T.continuousOn_symm.mono fun y hy => by
            obtain ⟨v, -, rfl⟩ := hy.1
            exact T.map_source (mem_univ v)
        refine (κ.contMDiff_disc 0).continuous.comp_continuousOn
          ((hsymm.norm.inv₀ fun y hy h => hy.2 ?_).smul hsymm)
        obtain ⟨v, -, rfl⟩ := hy.1
        rw [hT, norm_eq_zero] at h
        rw [h]
        exact mem_singleton _
      refine hpush.congr fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := hy.1
      by_cases h : κ.disc 0 v ∈ range κ.map
      · obtain ⟨x, hx⟩ := h
        have h1 : ‖v‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.1 hv) (κ.one_le_norm_of_eq hx)
        show f _ = push _
        rw [show f (κ.disc 0 v) = κ.disc 0 v from if_pos ⟨x, hx⟩]
        show _ = κ.disc 0 (‖T.symm _‖⁻¹ • T.symm _)
        rw [hT, h1, inv_one, one_smul]
      · exact if_neg h
    intro y hy
    have hAc := κ.isClosedEmbedding_map.isClosed_range
    rw [show ({κ.disc 0 0}ᶜ : Set X) = (range κ.map ∩ {κ.disc 0 0}ᶜ) ∪
        (κ.disc 0 '' closedBall 0 1 ∩ {κ.disc 0 0}ᶜ) from ?_]
    · refine ContinuousWithinAt.union ?_ ?_
      · by_cases h : y ∈ range κ.map
        · exact (hA y h).mono inter_subset_left
        · exact continuousWithinAt_of_notMem_closure fun hc =>
            h (hAc.closure_subset (closure_mono inter_subset_left hc))
      · by_cases h : y ∈ κ.disc 0 '' closedBall 0 1
        · exact hB' y ⟨h, hy⟩
        · exact continuousWithinAt_of_notMem_closure fun hc =>
            h (hB.closure_subset (closure_mono inter_subset_left hc))
    · refine (Subset.antisymm (fun z hz => ?_) (union_subset inter_subset_right inter_subset_right))
      by_cases h : z ∈ range κ.map
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr ⟨image_mono ball_subset_closedBall (hcover z h), hz⟩
  have hmem : ∀ y, y ≠ κ.disc 0 0 → f y ∈ range κ.map := fun y hy => by
    by_cases h : y ∈ range κ.map
    · rw [show f y = y from if_pos h]
      exact h
    · obtain ⟨v, -, rfl⟩ := hcover y h
      have hv : v ≠ 0 := fun h0 => hy (h0 ▸ rfl)
      rw [show f (κ.disc 0 v) = push (κ.disc 0 v) from if_neg h]
      have hs : push (κ.disc 0 v) ∈ κ.disc 0 '' sphere 0 1 := by
        refine ⟨_, ?_, rfl⟩
        rw [hT, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      rw [← image_boundary_eq κ] at hs
      exact image_subset_range _ _ hs
  let e := κ.isClosedEmbedding_map.isEmbedding.toHomeomorph
  refine ⟨⟨fun y => e.symm ⟨f y.1, hmem y.1 y.2⟩, e.symm.continuous.comp
    (hf.domRestrict.subtype_mk _)⟩, fun x => ?_⟩
  show e.symm ⟨f (κ.map x), _⟩ = x
  rw [e.symm_apply_eq]
  exact Subtype.ext (if_pos (mem_range_self x))

variable [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)

include o hx₀ in
/-- **A surface with one boundary circle is aspherical.** -/
theorem subsingleton_homotopyGroup_of_bordered [T2Space S] (hS : Surface.IsOfType S g 1 0) (x : S)
    {k : ℕ} (hk : 2 ≤ k) : Subsingleton (HomotopyGroup (Fin k) S x) := by
  obtain ⟨κ, -⟩ := exists_basedCapping o hS hx₀
  obtain ⟨r, hr⟩ := exists_retraction_toPunctured κ
  have hX := isOfType_closedModel g
  have hP : Surface.IsPuncturedSurface
      (Subtype.val : ({κ.disc 0 0}ᶜ : Set (Canon.HandlebodyProfile.Surface g)) → _) g 1 :=
    ⟨hX, isOpen_compl_singleton.isOpenEmbedding_subtypeVal, by simp, by simp⟩
  rw [← hr x]
  refine HomotopyGroup.subsingleton_of_forall_exists_comp r
    (IsPuncturedSurface.subsingleton_homotopyGroup hP (toPunctured κ x) hk)
      fun G => ?_
  exact ⟨⟨(toPunctured κ).comp G.1, fun y hy =>
    congrArg (toPunctured κ) ((G.2 y hy).trans (hr x))⟩, fun t => (hr (G t)).symm⟩

include o hx₀ in
/-- **The path cover of a surface with one boundary circle fills.** -/
theorem trivialFibrations_pathCover_of_bordered [T2Space S] (hS : Surface.IsOfType S g 1 0)
    (x : S) : SSet.trivialFibrations (toUnit (PathCover x)) :=
  have := hS.pathConnectedSpace
  trivialFibrations_toUnit_pathCover fun y _ hn =>
    subsingleton_homotopyGroup_of_bordered o hx₀ hS y hn

end StableMappingClass.Recon
