/-
Capping off an open Riemann surface with several components.
-/
import Canon.Lemmas.FloerAnalysis.Stab.Model
import Canon.Lemmas.RiemannSurface.Sewing.Hausdorff
import Canon.Lemmas.RiemannSurface.Sewing.Holomorphic
import Canon.Lemmas.Surface.CapOff.Connected

/-!
# Capping off an open Riemann surface with several components

A compact set meets finitely many components of an open Riemann surface.  Their capped surfaces
are sewn, one after another, along small discs in the caps, so a single compact connected surface
holds a neighbourhood of the compact set, with connected complement.

## Main results

* `Surface.CapOff.exists_capOff`: the capped surface.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Surface.CapOff

universe u

/-- A connected set stays connected when an open set with connected edge inside it is removed. -/
theorem isPreconnected_diff_of_frontier_subset {X : Type*} [TopologicalSpace X] {C D Γ : Set X}
    (hC : IsPreconnected C) (hD : IsOpen D) (hΓC : Γ ⊆ C \ D) (hfr : closure D ⊆ D ∪ Γ)
    (hΓ : IsPreconnected Γ) : IsPreconnected (C \ D) := by
  rw [isPreconnected_closed_iff]
  have hC' := isPreconnected_closed_iff.1 hC
  have hΓ' := isPreconnected_closed_iff.1 hΓ
  intro t u ht hu hsub hne_t hne_u
  by_contra! hempty
  have hdis : ∀ x ∈ C \ D, x ∈ t → x ∈ u → False := fun x hx h1 h2 =>
    (hempty.subset ⟨hx, h1, h2⟩ : x ∈ (∅ : Set X))
  have main : ∀ t u : Set X, IsClosed t → IsClosed u → C \ D ⊆ t ∪ u →
      ((C \ D) ∩ u).Nonempty → (∀ x ∈ C \ D, x ∈ t → x ∈ u → False) → Γ ⊆ t →
      ((C \ D) ∩ t).Nonempty → False := by
    intro t u ht hu hsub ⟨y, hy, hyu⟩ hdis hΓt ⟨x, hx, hxt⟩
    obtain ⟨z, hzC, hz1, hzu, hzD⟩ :=
      hC' (t ∪ closure D) (u ∩ Dᶜ) (ht.union isClosed_closure) (hu.inter hD.isClosed_compl)
        (fun z hz => by
          by_cases hzD : z ∈ D
          · exact Or.inl (Or.inr (subset_closure hzD))
          · exact (hsub ⟨hz, hzD⟩).imp Or.inl fun h => ⟨h, hzD⟩)
        ⟨x, hx.1, Or.inl hxt⟩ ⟨y, hy.1, hyu, hy.2⟩
    refine hdis z ⟨hzC, hzD⟩ ?_ hzu
    rcases hz1 with h | h
    · exact h
    · exact hΓt ((hfr h).resolve_left hzD)
  by_cases hΓt : Γ ⊆ t
  · exact main t u ht hu hsub hne_u hdis hΓt hne_t
  · refine main u t hu ht (by rwa [union_comm]) hne_t (fun x hx a b => hdis x hx b a) ?_ hne_u
    intro z hz
    by_contra hzu
    obtain ⟨w, hw, hwt⟩ := not_subset.1 hΓt
    obtain ⟨v, hv, hv1, hv2⟩ := hΓ' t u ht hu (hΓC.trans hsub)
      ⟨z, hz, (hsub (hΓC hz)).resolve_right hzu⟩ ⟨w, hw, (hsub (hΓC hw)).resolve_left hwt⟩
    exact hdis v (hΓC hv) hv1 hv2

section Sew

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

open BoundaryCoordinates in
/-- A connected set around a coordinate disc, less the open disc, is preconnected. -/
theorem isPreconnected_inter_discCompl {C : Set X} (hC : IsPreconnected C)
    (c : BoundaryCoordinates X 1) (hc : (c.coord 0).source ⊆ C) :
    IsPreconnected (C ∩ c.discCompl 0) := by
  set e := c.coord 0
  have hball : ball (0 : ℂ) 1 ⊆ e.target := ball_subset_closedBall.trans (c.closedBall_subset 0)
  have hsph : sphere (0 : ℂ) 1 ⊆ e.target :=
    sphere_subset_closedBall.trans (c.closedBall_subset 0)
  refine isPreconnected_diff_of_frontier_subset (Γ := e.symm '' sphere 0 1) hC
    (e.symm.isOpen_image_of_subset_source isOpen_ball hball) ?_ ?_
    ((isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).image _
      (e.continuousOn_symm.mono hsph))
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨hc (e.map_target (hsph hw)), ?_⟩
    rintro ⟨v, hv, hvw⟩
    rw [e.symm.injOn (hball hv) (hsph hw) hvw] at hv
    exact absurd (mem_sphere_zero_iff_norm.1 hw) (mem_ball_zero_iff.1 hv).ne
  · rw [← image_union, ball_union_sphere]
    exact closure_minimal (image_mono ball_subset_closedBall)
      (c.isClosed_symm_image_closedBall 0)

open BoundaryCoordinates BoundaryCoordinates.ConformalSewing in
/-- Two capped surfaces with disjoint open parts are sewn into one. -/
theorem exists_capOff_union {S Y : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [CompactSpace X] [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y] {K₁ K₂ : Set S}
    {ι₁ : OpenPartialHomeomorph S X} {ι₂ : OpenPartialHomeomorph S Y} (h₁ : IsCapOff K₁ ι₁)
    (h₂ : IsCapOff K₂ ι₂) (hdis : Disjoint ι₁.source ι₂.source) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : ChartedSpace ℂ Z) (_ : RiemannSurface Z)
      (_ : CompactSpace Z) (_ : ConnectedSpace Z) (ι : OpenPartialHomeomorph S Z),
      IsCapOff (K₁ ∪ K₂) ι ∧ ι.source = ι₁.source ∪ ι₂.source := by
  classical
  obtain ⟨s₁, hs₁⟩ := h₁.interior_compl_nonempty
  obtain ⟨s₂, hs₂⟩ := h₂.interior_compl_nonempty
  obtain ⟨c, -, hct, hcO⟩ := FloerAnalysis.Stab.exists_coordinates isOpen_interior hs₁
  obtain ⟨d, -, hdt, hdO⟩ := FloerAnalysis.Stab.exists_coordinates isOpen_interior hs₂
  have hc : (c.coord 0).source ⊆ ι₁.targetᶜ := hcO.trans interior_subset
  have hd : (d.coord 0).source ⊆ ι₂.targetᶜ := hdO.trans interior_subset
  have hin₁ : ι₁.target ⊆ c.discCompl 0 := fun x hx => by
    by_contra h
    exact hc (c.mem_source_of_notMem_discCompl 0 h) hx
  have hin₂ : ι₂.target ⊆ d.discCompl 0 := fun y hy => by
    by_contra h
    exact hd (d.mem_source_of_notMem_discCompl 0 h) hy
  let Z := ConformalSewing c 0 d 0
  have hZ : RiemannSurface Z := (sewnSurface c 0 d 0).2
  have hZc : CompactSpace Z := ConformalSewing.compactSpace c 0 d 0
  -- the seam
  have hseam : (inl ⟨_, c.symm_one_mem_discCompl 0⟩ : Z) = inr ⟨_, d.symm_one_mem_discCompl 0⟩ :=
    inl_eq_inr_iff.2 ⟨1, norm_one, rfl, by simp [sewingRule]⟩
  have hone₁ : (c.coord 0).symm 1 ∈ (c.coord 0).source :=
    (c.coord 0).map_target (c.mem_target_of_norm_le_one 0 norm_one.le)
  have hone₂ : (d.coord 0).symm 1 ∈ (d.coord 0).source :=
    (d.coord 0).map_target (d.mem_target_of_norm_le_one 0 norm_one.le)
  -- the images of connected sets around the discs
  have hunion : ∀ {A : Set X} {B : Set Y}, IsPreconnected A → IsPreconnected B →
      (c.coord 0).source ⊆ A → (d.coord 0).source ⊆ B → IsConnected
        ((inl '' (Subtype.val ⁻¹' A) : Set Z) ∪ inr '' (Subtype.val ⁻¹' B)) := by
    intro A B hA hB hcA hdB
    refine ⟨⟨_, Or.inl ⟨⟨_, c.symm_one_mem_discCompl 0⟩, hcA hone₁, rfl⟩⟩, ?_⟩
    refine IsPreconnected.union _ ⟨⟨_, c.symm_one_mem_discCompl 0⟩, hcA hone₁, rfl⟩
      ⟨⟨_, d.symm_one_mem_discCompl 0⟩, hdB hone₂, hseam.symm⟩ ?_ ?_
    · refine IsPreconnected.image ?_ _ continuous_inl.continuousOn
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_comm]
      exact isPreconnected_inter_discCompl hA c hcA
    · refine IsPreconnected.image ?_ _ continuous_inr.continuousOn
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_comm]
      exact isPreconnected_inter_discCompl hB d hdB
  have hZn : ConnectedSpace Z := by
    refine connectedSpace_iff_univ.2 ?_
    convert hunion isPreconnected_univ isPreconnected_univ (subset_univ _) (subset_univ _) using 1
    refine (eq_univ_of_forall fun z => Quot.inductionOn z ?_).symm
    rintro (x | y)
    · exact Or.inl ⟨x, mem_univ _, rfl⟩
    · exact Or.inr ⟨y, mem_univ _, rfl⟩
  -- the two maps
  set j₁ : OpenPartialHomeomorph S Z := ι₁ ≫ₕ (toLeft (c := c) (i := 0) (d := d) (j := 0)).symm
  set j₂ : OpenPartialHomeomorph S Z := ι₂ ≫ₕ (toRight (c := c) (i := 0) (d := d) (j := 0)).symm
  have hmem₁ : ∀ x : c.discCompl 0, (inl x : Z) ∈
      (toLeft : OpenPartialHomeomorph Z X).source := fun x => Or.inl ⟨x, rfl⟩
  have hmem₂ : ∀ y : d.discCompl 0, (inr y : Z) ∈
      (toRight : OpenPartialHomeomorph Z Y).source := fun y =>
    ⟨mem_univ _, Or.inl ⟨y, rfl⟩⟩
  have hsym₁ : ∀ x : c.discCompl 0, (toLeft : OpenPartialHomeomorph Z X).symm x.1 = inl x :=
    fun x => (toLeft : OpenPartialHomeomorph Z X).left_inv (hmem₁ x)
  have hsym₂ : ∀ y : d.discCompl 0, (toRight : OpenPartialHomeomorph Z Y).symm y.1 = inr y :=
    fun y => (toRight : OpenPartialHomeomorph Z Y).left_inv (hmem₂ y)
  have hsrc₁ : j₁.source = ι₁.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine inter_eq_left.2 fun p hp => ?_
    exact discCompl_subset_toLeftTarget (hin₁ (ι₁.map_source hp))
  have hsrc₂ : j₂.source = ι₂.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine inter_eq_left.2 fun p hp => ?_
    exact (toRight : OpenPartialHomeomorph Z Y).map_source
      (hmem₂ ⟨ι₂ p, hin₂ (ι₂.map_source hp)⟩)
  have htgt₁ : j₁.target = inl '' (Subtype.val ⁻¹' ι₁.target) := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      refine ⟨⟨_, hin₁ hz'⟩, hz', ?_⟩
      rw [← hsym₁]
      exact (toLeft : OpenPartialHomeomorph Z X).left_inv hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmem₁ x, hx⟩
  have htgt₂ : j₂.target = inr '' (Subtype.val ⁻¹' ι₂.target) := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      refine ⟨⟨_, hin₂ hz'⟩, hz', ?_⟩
      rw [← hsym₂]
      exact (toRight : OpenPartialHomeomorph Z Y).left_inv hz
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hmem₂ y, hy⟩
  have hne₁ : ∀ (x : c.discCompl 0) (y : d.discCompl 0), (inl x : Z) = inr y →
      x.1 ∉ ι₁.target ∧ y.1 ∉ ι₂.target := by
    intro x y he
    obtain ⟨w, hw, hx, hy⟩ := inl_eq_inr_iff.1 he
    constructor
    · exact hc (hx ▸ (c.coord 0).map_target (c.mem_target_of_norm_le_one 0 hw.le))
    · exact hd (hy ▸ (d.coord 0).map_target
        (d.mem_target_of_norm_le_one 0 (norm_sewingRule_of_norm_eq_one hw).le))
  have hdt : Disjoint j₁.target j₂.target := by
    rw [htgt₁, htgt₂, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact (hne₁ x y he.symm).1 hx
  have hds : Disjoint j₁.source j₂.source := by rw [hsrc₁, hsrc₂]; exact hdis
  set j := j₁.disjointUnion j₂ hds hdt
  have hjs : j.source = ι₁.source ∪ ι₂.source := by
    show j₁.source ∪ j₂.source = _
    rw [hsrc₁, hsrc₂]
  have hcompl : j.targetᶜ =
      (inl '' (Subtype.val ⁻¹' ι₁.targetᶜ) : Set Z) ∪ inr '' (Subtype.val ⁻¹' ι₂.targetᶜ) := by
    show (j₁.target ∪ j₂.target)ᶜ = _
    rw [htgt₁, htgt₂]
    ext z
    constructor
    · refine Quot.inductionOn z ?_
      rintro (x | y) hz
      · exact Or.inl ⟨x, fun h => hz (Or.inl ⟨x, h, rfl⟩), rfl⟩
      · exact Or.inr ⟨y, fun h => hz (Or.inr ⟨y, h, rfl⟩), rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) (⟨x', hx', he⟩ | ⟨y', hy', he⟩)
      · exact hx (inl_injective he ▸ hx')
      · exact (hne₁ x y' he.symm).2 hy'
      · exact (hne₁ x' y he).1 hx'
      · exact hy (inr_injective he ▸ hy')
  refine ⟨Z, inferInstance, inferInstance, hZ, hZc, hZn, j, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hjs⟩
  · rw [hjs]
    exact union_subset_union h₁.subset_source h₂.subset_source
  · rw [hjs, closure_union]
    exact h₁.isCompact_closure.union h₂.isCompact_closure
  · intro p hp
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    rcases (show p ∈ j₁.source ∪ j₂.source from hp) with h | h
    · have hev : (j : S → Z) =ᶠ[𝓝 p] j₁ := by
        filter_upwards [j₁.open_source.mem_nhds h] with q hq
        exact piecewise_eq_of_mem _ _ _ hq
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((contMDiffOn_toLeft_symm.mdifferentiableOn (by simp) (ι₁ p) h.2).mdifferentiableAt
        ((toLeft : OpenPartialHomeomorph Z X).open_target.mem_nhds h.2)).comp p
          ((h₁.mdifferentiableOn p h.1).mdifferentiableAt (ι₁.open_source.mem_nhds h.1))
    · have hev : (j : S → Z) =ᶠ[𝓝 p] j₂ := by
        filter_upwards [j₂.open_source.mem_nhds h] with q hq
        exact piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hds hq)
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((contMDiffOn_toRight_symm.mdifferentiableOn (by simp) (ι₂ p) h.2).mdifferentiableAt
        ((toRight : OpenPartialHomeomorph Z Y).open_target.mem_nhds h.2)).comp p
          ((h₂.mdifferentiableOn p h.1).mdifferentiableAt (ι₂.open_source.mem_nhds h.1))
  · intro z hz
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    rcases (show z ∈ j₁.target ∪ j₂.target from hz) with h | h
    · have hev : (j.symm : Z → S) =ᶠ[𝓝 z] j₁.symm := by
        filter_upwards [j₁.open_target.mem_nhds h] with q hq
        exact piecewise_eq_of_mem _ _ _ hq
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((h₁.mdifferentiableOn_symm _ h.2).mdifferentiableAt
        (ι₁.open_target.mem_nhds h.2)).comp z
          ((contMDiffOn_toLeft.mdifferentiableOn (by simp) z h.1).mdifferentiableAt
            ((toLeft : OpenPartialHomeomorph Z X).open_source.mem_nhds h.1))
    · have hev : (j.symm : Z → S) =ᶠ[𝓝 z] j₂.symm := by
        filter_upwards [j₂.open_target.mem_nhds h] with q hq
        exact piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hdt hq)
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((h₂.mdifferentiableOn_symm _ h.2).mdifferentiableAt
        (ι₂.open_target.mem_nhds h.2)).comp z
          ((contMDiffOn_toRight.mdifferentiableOn (by simp) z h.1).mdifferentiableAt
            ((toRight : OpenPartialHomeomorph Z Y).open_source.mem_nhds h.1))
  · rw [hcompl]
    exact hunion h₁.isConnected_compl.isPreconnected h₂.isConnected_compl.isPreconnected hc hd
  · rw [hcompl]
    set e := c.coord 0
    have h2 : (2 : ℂ) ∈ ball (0 : ℂ) 4 \ closedBall 0 1 := by norm_num
    have hW : ball (0 : ℂ) 4 \ closedBall 0 1 ⊆ e.target := fun w hw => hct ▸ hw.1
    have hout : ∀ w ∈ ball (0 : ℂ) 4 \ closedBall 0 1, e.symm w ∈ c.discCompl 0 :=
      fun w hw => (c.symm_mem_discCompl_iff 0 (hW hw)).2
        (not_le.1 fun h => hw.2 (mem_closedBall_zero_iff.2 h)).le
    refine ⟨_, mem_interior.2 ⟨(toLeft : OpenPartialHomeomorph Z X).symm ''
      (e.symm '' (ball 0 4 \ closedBall 0 1)), ?_, ?_, mem_image_of_mem _ (mem_image_of_mem _ h2)⟩⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine Or.inl ⟨⟨e.symm w, hout w hw⟩, hc (e.map_target (hW hw)), ?_⟩
      exact (hsym₁ ⟨_, hout w hw⟩).symm
    · refine (toLeft : OpenPartialHomeomorph Z X).symm.isOpen_image_of_subset_source
        (e.symm.isOpen_image_of_subset_source (isOpen_ball.sdiff isClosed_closedBall) hW) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact discCompl_subset_toLeftTarget (hout w hw)

end Sew

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S]

/-- **Capping off an open Riemann surface around a compact set.** -/
theorem exists_capOff [Nonempty S] (hS : ∀ p : S, ¬ IsCompact (connectedComponent p))
    {K : Set S} (hK : IsCompact K) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (ι : OpenPartialHomeomorph S Y),
      IsCapOff K ι := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  -- one component
  have hone : ∀ (p : S) (K : Set S), IsCompact K → K ⊆ connectedComponent p →
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
        (_ : CompactSpace Y) (_ : ConnectedSpace Y) (ι : OpenPartialHomeomorph S Y),
        IsCapOff K ι ∧ ι.source ⊆ connectedComponent p := by
    intro p K hK hKp
    set C : Opens S := ⟨connectedComponent p, isOpen_connectedComponent⟩
    have hne : Nonempty C := ⟨⟨p, mem_connectedComponent⟩⟩
    have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
    have : SigmaCompactSpace C :=
      (isClosed_connectedComponent (x := p)).isClosedEmbedding_subtypeVal.sigmaCompactSpace
    have : NoncompactSpace C := ⟨fun h => hS p (by
      have := h.image (f := (Subtype.val : C → S)) continuous_subtype_val
      rwa [image_univ, Subtype.range_val] at this)⟩
    obtain ⟨Y, _, _, _, _, _, ι, hι⟩ := exists_capOff_of_connectedSpace (S := C)
      (K := Subtype.val ⁻¹' K) (IsInducing.subtypeVal.isCompact_preimage' hK
        (by rw [Subtype.range_val]; exact hKp))
    set v := C.openPartialHomeomorphSubtypeCoe hne
    have hv : ∀ q : C, v.symm q.1 = q := fun q => v.left_inv (mem_univ q)
    have hsrc : (v.symm ≫ₕ ι).source = Subtype.val '' ι.source := by
      ext q
      constructor
      · rintro ⟨hq, hq'⟩
        exact ⟨_, hq', v.right_inv hq⟩
      · rintro ⟨q', hq', rfl⟩
        refine ⟨v.map_source (mem_univ q'), ?_⟩
        show v.symm q'.1 ∈ ι.source
        rwa [hv]
    have htgt : (v.symm ≫ₕ ι).target = ι.target := by
      rw [OpenPartialHomeomorph.trans_target]
      simp [v]
    refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      v.symm ≫ₕ ι, ⟨?_, ?_, ?_, ?_, by rw [htgt]; exact hι.isConnected_compl,
        by rw [htgt]; exact hι.interior_compl_nonempty⟩, ?_⟩
    · rw [hsrc]
      exact fun q hq => ⟨⟨q, hKp hq⟩, hι.subset_source hq, rfl⟩
    · rw [hsrc]
      have h1 := hι.isCompact_closure.image (f := (Subtype.val : C → S)) continuous_subtype_val
      exact h1.of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono subset_closure) h1.isClosed)
    · intro q hq
      have hq' : q ∈ C := by rw [hsrc] at hq; obtain ⟨q', -, rfl⟩ := hq; exact q'.2
      refine MDifferentiableAt.mdifferentiableWithinAt ?_
      refine ((hι.mdifferentiableOn _ hq.2).mdifferentiableAt
        (ι.open_source.mem_nhds hq.2)).comp q (mdifferentiableAt_of_comp_val ?_)
      refine (mdifferentiableAt_id (I := 𝓘(ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [C.2.mem_nhds hq'] with r hr
      exact congrArg Subtype.val (hv ⟨r, hr⟩)
    · intro y hy
      rw [htgt] at hy
      refine MDifferentiableAt.mdifferentiableWithinAt ?_
      exact (((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω) (ι.symm y)).mdifferentiableAt
        (by simp)).comp y ((hι.mdifferentiableOn_symm y hy).mdifferentiableAt
          (ι.open_target.mem_nhds hy)) :)
    · rw [hsrc]
      rintro _ ⟨q, -, rfl⟩
      exact q.2
  -- finitely many
  obtain ⟨p₀⟩ := ‹Nonempty S›
  have hmain : ∀ F : Finset S, ∀ K : Set S, IsCompact K →
      K ⊆ connectedComponent p₀ ∪ ⋃ q ∈ F, connectedComponent q →
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
        (_ : CompactSpace Y) (_ : ConnectedSpace Y) (ι : OpenPartialHomeomorph S Y),
        IsCapOff K ι ∧ ι.source ⊆ connectedComponent p₀ ∪ ⋃ q ∈ F, connectedComponent q := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro K hK hsub
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty] at hsub ⊢
      exact hone p₀ K hK hsub
    | @insert q F hqF ih =>
      intro K hK hsub
      simp only [Finset.set_biUnion_insert] at hsub ⊢
      by_cases hq : q ∈ connectedComponent p₀ ∪ ⋃ r ∈ F, connectedComponent r
      · have hqs : connectedComponent q ⊆
            connectedComponent p₀ ∪ ⋃ r ∈ F, connectedComponent r := by
          rcases hq with h | h
          · exact fun x hx => Or.inl (by rwa [connectedComponent_eq h])
          · simp only [mem_iUnion] at h
            obtain ⟨r, hr, hqr⟩ := h
            exact fun x hx => Or.inr (mem_iUnion₂.2
              ⟨r, hr, by rwa [connectedComponent_eq hqr]⟩)
        obtain ⟨Y, _, _, _, _, _, ι, hι, hs⟩ := ih K hK fun x hx => by
          rcases hsub hx with h | h | h
          exacts [Or.inl h, hqs h, Or.inr h]
        exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          ι, hι, fun x hx => (hs hx).imp_right Or.inr⟩
      · have hdisj : Disjoint (connectedComponent q)
            (connectedComponent p₀ ∪ ⋃ r ∈ F, connectedComponent r) := by
          rw [disjoint_left]
          intro x hx hx'
          apply hq
          rcases hx' with h | h
          · exact Or.inl (by
              rw [connectedComponent_eq h, ← connectedComponent_eq hx]; exact mem_connectedComponent)
          · simp only [mem_iUnion] at h
            obtain ⟨r, hr, hxr⟩ := h
            exact Or.inr (mem_iUnion₂.2 ⟨r, hr, by
              rw [connectedComponent_eq hxr, ← connectedComponent_eq hx]
              exact mem_connectedComponent⟩)
        obtain ⟨X, _, _, _, _, _, ι₁, hι₁, hs₁⟩ := ih (K \ connectedComponent q)
          (hK.diff isOpen_connectedComponent) fun x hx => by
            rcases hsub hx.1 with h | h | h
            exacts [Or.inl h, absurd h hx.2, Or.inr h]
        obtain ⟨Y, _, _, _, _, _, ι₂, hι₂, hs₂⟩ := hone q (K ∩ connectedComponent q)
          (hK.inter_right isClosed_connectedComponent) inter_subset_right
        obtain ⟨Z, _, _, _, _, _, ι, hι, hs⟩ :=
          exists_capOff_union hι₁ hι₂ ((hdisj.symm.mono hs₁ hs₂))
        refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          ι, ⟨?_, hι.isCompact_closure, hι.mdifferentiableOn, hι.mdifferentiableOn_symm,
            hι.isConnected_compl, hι.interior_compl_nonempty⟩, ?_⟩
        · rw [← sdiff_union_inter K (connectedComponent q)]
          exact hι.subset_source
        · rw [hs]
          exact union_subset (hs₁.trans (union_subset_union_right _ subset_union_right))
            (hs₂.trans (subset_union_left.trans subset_union_right))
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun q : S => connectedComponent q)
    (fun q => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  obtain ⟨Y, _, _, _, _, _, ι, hι, -⟩ := hmain F K hK (hF.trans subset_union_right)
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι⟩

end Surface.CapOff
