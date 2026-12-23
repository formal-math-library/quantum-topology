import Canon.Lemmas.Topology.BranchedCover.Proper

/-!
# Branched coverings over open sets

* `IsBranchedCovering.restrict_component`: the restriction of a proper branched covering to a
  component of the preimage of a connected open set is a branched covering of this set.
-/

open Set Topology Filter

namespace IsBranchedCovering

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- A covering off `B` is one off the closed set of the points that are not evenly covered. -/
theorem isOpen_isEvenlyCovered (p : M → X) : IsOpen {y | IsEvenlyCovered p y (p ⁻¹' {y})} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨hI, U, hyU, hU, hpU, H, hH⟩ =>
    ⟨U, fun _ hu => IsEvenlyCovered.to_isEvenlyCovered_preimage
      ⟨hI, U, hu, hU, hpU, H, hH⟩, hU, hyU⟩

/-- The set `B` may be made smaller, as long as the map is a covering off it. -/
theorem mono (h : IsBranchedCovering p B) {B' : Set X} (hB : B' ⊆ B) (hp : IsCoveringMapOn p B'ᶜ) :
    IsBranchedCovering p B' where
  surjective := h.surjective
  isCoveringMapOn := hp
  exists_isConnected_diff y N hN := by
    obtain ⟨V, hVN, hV, hyV, hVB⟩ := h.exists_isConnected_diff y hN
    exact ⟨V, hVN, hV, hyV, hVB.nonempty.mono (sdiff_subset_sdiff_right hB),
      hVB.isPreconnected.subset_closure (sdiff_subset_sdiff_right hB) (sdiff_subset.trans
        (subset_closure_diff_of_exists_isConnected_diff
          (fun _ _ => h.exists_isConnected_diff _) hV))⟩
  exists_isConnected_diff_preimage x N hN := by
    obtain ⟨V, hVN, hV, hxV, hVB⟩ := h.exists_isConnected_diff_preimage x hN
    have hB' := preimage_mono (f := p) hB
    exact ⟨V, hVN, hV, hxV, hVB.nonempty.mono (sdiff_subset_sdiff_right hB'),
      hVB.isPreconnected.subset_closure (sdiff_subset_sdiff_right hB') (sdiff_subset.trans
        (subset_closure_diff_of_exists_isConnected_diff
          (fun _ _ => h.exists_isConnected_diff_preimage _) hV))⟩
  hasBasis_nhds := h.hasBasis_nhds
  existsUnique_mem := h.existsUnique_mem

variable {V : Set X} {x : M}

/-- The restriction of a proper map to a component of the preimage of a set is proper. -/
theorem isProperMap_restrict_component (hp : IsProperMap p) (hx : p x ∈ V)
    (hm : MapsTo p (connectedComponentIn (p ⁻¹' V) x) V) : IsProperMap (hm.restrict p _ V) := by
  have hr : IsProperMap (V.restrictPreimage p) := by
    refine isProperMap_iff_ultrafilter.2 ⟨hp.continuous.restrictPreimage, fun 𝒰 v h𝒰 => ?_⟩
    have hv : Tendsto p (𝒰.map Subtype.val) (𝓝 (v : X)) :=
      tendsto_map'_iff.2 ((continuous_subtype_val.tendsto v).comp h𝒰)
    obtain ⟨y, hy, hle⟩ := hp.ultrafilter_le_nhds_of_tendsto hv
    refine ⟨⟨y, show p y ∈ V from hy ▸ v.2⟩, Subtype.ext hy, ?_⟩
    rw [nhds_subtype_eq_comap]
    exact map_le_iff_le_comap.1 hle
  have hi : IsClosedEmbedding (inclusion (connectedComponentIn_subset (p ⁻¹' V) x)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    have h : range (inclusion (connectedComponentIn_subset (p ⁻¹' V) x)) =
        connectedComponent (⟨x, hx⟩ : p ⁻¹' V) := by
      rw [range_inclusion, connectedComponentIn_eq_image (show x ∈ p ⁻¹' V from hx)]
      exact preimage_image_eq _ Subtype.val_injective
    rw [h]
    exact isClosed_connectedComponent
  exact hr.comp hi.isProperMap

/-- A component of the preimage of a connected open set is mapped onto this set. -/
theorem surjective_restrict_component (h : IsBranchedCovering p B) (hp : IsProperMap p)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hx : p x ∈ V)
    (hm : MapsTo p (connectedComponentIn (p ⁻¹' V) x) V) :
    Function.Surjective (hm.restrict p _ V) := by
  have hcl := (isProperMap_restrict_component hp hx hm).isClosedMap.isClosed_range
  set O := connectedComponentIn (p ⁻¹' V) x
  have hO : IsOpen O := h.isOpen_connectedComponentIn x hV
  -- the points off which the map is a covering
  set S : Set X := {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} with hS
  have hSo : IsOpen Sᶜ := by
    convert isOpen_isEvenlyCovered p using 1
    ext y
    simp [hS]
  have hcov : IsCoveringMapOn p Sᶜ := fun y hy => not_not.1 hy
  replace h := h.mono (B' := S) (fun y (hy : ¬ _) => by_contra fun hyB =>
    hy (h.isCoveringMapOn y hyB)) hcov
  obtain ⟨C, hC, hCq⟩ := isClosed_induced_iff.1 hcl
  have hmem : ∀ y ∈ V, y ∈ C → ∃ z ∈ O, p z = y := fun y hy hyC => by
    obtain ⟨z, hz⟩ := hCq.subset (show (⟨y, hy⟩ : V) ∈ _ from hyC)
    exact ⟨z, z.2, congrArg Subtype.val hz⟩
  have hsub : ∀ z ∈ O, p z ∈ C := fun z hz => hCq.superset ⟨⟨z, hz⟩, rfl⟩
  have := isPreconnected_iff_preconnectedSpace.1 hVc
  refine range_eq_univ.1 (IsClopen.eq_univ ⟨hcl, ?_⟩ ⟨_, ⟨x, mem_connectedComponentIn hx⟩, rfl⟩)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨V', hV'V, hV', hyV', hV'c⟩ :=
    h.exists_isConnected_diff (p y) (hV.mem_nhds (connectedComponentIn_subset (p ⁻¹' V) x hy))
  have h1 : V' \ S ⊆ p '' (O ∩ p ⁻¹' Sᶜ) := by
    refine hV'c.isPreconnected.subset_left_of_subset_union (v := Cᶜ) ?_ hC.isOpen_compl ?_ ?_ ?_
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [← hcov.isLocalHomeomorphOn.map_nhds_eq hz.2]
      exact image_mem_map ((hO.inter (hSo.preimage hp.continuous)).mem_nhds hz)
    · rw [disjoint_compl_right_iff_subset]
      rintro _ ⟨z, hz, rfl⟩
      exact hsub z hz.1
    · rintro v ⟨hv, hvS⟩
      by_cases hvC : v ∈ C
      · obtain ⟨z, hz, rfl⟩ := hmem v (hV'V hv) hvC
        exact Or.inl ⟨z, ⟨hz, hvS⟩, rfl⟩
      · exact Or.inr hvC
    · obtain ⟨W, hW, -, -, ⟨z, hz, hzS⟩, -⟩ := h.exists_isConnected_diff_preimage y
        (inter_mem (hO.mem_nhds hy) ((hV'.preimage hp.continuous).mem_nhds hyV'))
      exact ⟨p z, ⟨(hW hz).2, hzS⟩, z, ⟨(hW hz).1, hzS⟩, rfl⟩
  refine mem_of_superset ((hV'.preimage continuous_subtype_val).mem_nhds hyV') fun v hv => ?_
  obtain ⟨z, hz, hzv⟩ := hmem v v.2 (hC.closure_subset_iff.2 (h1.trans (by
    rintro _ ⟨z, hz, rfl⟩
    exact hsub z hz.1)) (subset_closure_diff_of_exists_isConnected_diff
      (fun _ _ => h.exists_isConnected_diff _) hV' hv))
  exact ⟨⟨z, hz⟩, Subtype.ext hzv⟩

omit [TopologicalSpace X] in
/-- In a union `O` of components over `V` the components over subsets of `V` are the same. -/
theorem image_connectedComponentIn_restrict {O : Set M} (hm : MapsTo p O V)
    (hO : ∀ y ∈ O, connectedComponentIn (p ⁻¹' V) y ⊆ O) {U : Set V} {y : O}
    (hy : hm.restrict p O V y ∈ U) :
    Subtype.val '' connectedComponentIn (hm.restrict p O V ⁻¹' U) y =
      connectedComponentIn (p ⁻¹' (Subtype.val '' U)) (y : M) := by
  have hy' : (y : M) ∈ p ⁻¹' (Subtype.val '' U) := ⟨_, hy, rfl⟩
  refine Subset.antisymm ?_ fun z hz => ?_
  · refine (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hy, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, connectedComponentIn_subset (hm.restrict p O V ⁻¹' U) y hz, rfl⟩
  · have hsub : connectedComponentIn (p ⁻¹' (Subtype.val '' U)) (y : M) ⊆ O :=
      (connectedComponentIn_mono _ (preimage_mono (Subtype.coe_image_subset V U))).trans (hO y y.2)
    have hpre : IsPreconnected
        (Subtype.val ⁻¹' connectedComponentIn (p ⁻¹' (Subtype.val '' U)) (y : M) : Set O) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact isPreconnected_connectedComponentIn
    refine ⟨⟨z, hsub hz⟩,
      hpre.subset_connectedComponentIn (mem_connectedComponentIn hy') ?_ hz, rfl⟩
    intro w hw
    obtain ⟨u, hu, e⟩ := connectedComponentIn_subset (p ⁻¹' (Subtype.val '' U)) (y : M) hw
    rwa [mem_preimage, show hm.restrict p O V w = u from Subtype.ext e.symm]

/-- **The restriction of a branched covering to a component** of the preimage of a connected open
set is a branched covering of this set. -/
theorem restrict_component [T2Space M] (h : IsBranchedCovering p B) (hp : IsProperMap p)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hx : p x ∈ V)
    (hm : MapsTo p (connectedComponentIn (p ⁻¹' V) x) V) :
    IsBranchedCovering (hm.restrict p _ V) (Subtype.val ⁻¹' B) := by
  have hO : IsOpen (connectedComponentIn (p ⁻¹' V) x) := h.isOpen_connectedComponentIn x hV
  have hq := isProperMap_restrict_component hp hx hm
  have hcomp : ∀ y ∈ connectedComponentIn (p ⁻¹' V) x,
      connectedComponentIn (p ⁻¹' V) y ⊆ connectedComponentIn (p ⁻¹' V) x :=
    fun y hy => (connectedComponentIn_eq hy).ge
  refine of_isProperMap_of_hasBasis hq (h.surjective_restrict_component hp hV hVc hx hm) ?_
    (fun y _ => exists_isConnected_diff_subtype (fun _ _ => h.exists_isConnected_diff _) hV y)
    (fun y _ => exists_isConnected_diff_subtype
      (fun _ _ => h.exists_isConnected_diff_preimage _) hO y)
    fun y => ⟨fun N => ⟨fun hN => ?_, fun ⟨U, ⟨hU, hyU⟩, hUN⟩ => mem_of_superset ?_ hUN⟩⟩
  · refine hq.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun v hv => ?_)
      (IsLocalHomeomorphOn.of_comp_left (g := Subtype.val) ?_ ?_ fun y _ =>
        hq.continuous.continuousAt)
    · have := ((hp.isCompact_preimage isCompact_singleton).finite
        ⟨(h.isCoveringMapOn v hv).discreteTopology_fiber⟩)
      exact (this.preimage Subtype.val_injective.injOn).subset fun y hy => congrArg Subtype.val hy
    · exact h.isCoveringMapOn.isLocalHomeomorphOn.comp
        hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn fun y hy => hy
    · exact hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
  · obtain ⟨U, ⟨hU, hyU⟩, hUN⟩ := (h.hasBasis_nhds y).mem_iff.1
      (hO.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN)
    refine ⟨Subtype.val ⁻¹' U, ⟨hU.preimage continuous_subtype_val, hyU⟩,
      (image_subset_image_iff Subtype.val_injective).1 (Subset.trans ?_ hUN)⟩
    rw [image_connectedComponentIn_restrict _ hcomp hyU]
    exact connectedComponentIn_mono _ (preimage_mono (image_preimage_subset _ _))
  · refine hO.isOpenEmbedding_subtypeVal.image_mem_nhds.1 ?_
    rw [image_connectedComponentIn_restrict _ hcomp hyU]
    exact (h.hasBasis_nhds y).mem_of_mem ⟨hV.isOpenMap_subtype_val _ hU, _, hyU, rfl⟩

end IsBranchedCovering
