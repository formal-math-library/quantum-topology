import Canon.Lemmas.Topology.BranchedCover.Proper
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Branched coverings with finitely many sheets are proper

* `IsEvenlyCovered.exists_preimage_subset`: near an evenly covered point with a finite fibre the
  preimage is close to the fibre.
* `IsBranchedCovering.diff_subset_image_connectedComponentIn`: over an open set that is connected
  off the branch set each component of the preimage has a point over every point off the branch set.
* `IsBranchedCovering.isProperMap`: a branched covering with finite fibres off the branch set is a
  proper map.
-/

open Set Topology TopologicalSpace Filter

/-- Over small neighbourhoods of an evenly covered point with a finite fibre lies only what is close
to the fibre. -/
theorem IsEvenlyCovered.exists_preimage_subset {M X I : Type*} [TopologicalSpace M]
    [TopologicalSpace X] [TopologicalSpace I] [Finite I] {p : M → X} {y : X}
    (h : IsEvenlyCovered p y I) {D : Set M} (hD : IsOpen D) (hyD : p ⁻¹' {y} ⊆ D) :
    ∃ W ∈ 𝓝 y, p ⁻¹' W ⊆ D := by
  obtain ⟨_, U, hyU, hU, -, H, hH⟩ := h
  have hs (i : I) : Continuous fun u : U => (H.symm (u, i) : M) := by fun_prop
  have hp (q : U × I) : p (H.symm q) = q.1 := by rw [← hH, H.apply_symm_apply]
  have hN : ⋂ i, (fun u : U => (H.symm (u, i) : M)) ⁻¹' D ∈ 𝓝 (⟨y, hyU⟩ : U) := iInter_mem.2
    fun i => (hs i).continuousAt.preimage_mem_nhds (hD.mem_nhds (hyD (hp (⟨y, hyU⟩, i))))
  refine ⟨_, hU.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN, ?_⟩
  rintro x ⟨u, hu, hux⟩
  have hx : x ∈ p ⁻¹' U := by rw [mem_preimage, ← hux]; exact u.2
  have h1 := mem_iInter.1 hu (H ⟨x, hx⟩).2
  have h2 : (u, (H ⟨x, hx⟩).2) = H ⟨x, hx⟩ :=
    Prod.ext (Subtype.ext (hux.trans (hH ⟨x, hx⟩).symm)) rfl
  rwa [mem_preimage, h2, H.symm_apply_apply] at h1

namespace IsBranchedCovering

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}
  (h : IsBranchedCovering p B) (hfin : ∀ y ∉ B, (p ⁻¹' {y}).Finite)

include h hfin

/-- Where an open set is connected off `B`, every component of its preimage is mapped onto its part
off `B`, if the fibres off `B` are finite. -/
theorem diff_subset_image_connectedComponentIn {U : Set X} (hU : IsOpen U)
    (hUB : IsPreconnected (U \ B)) {x : M} (hx : p x ∈ U) :
    U \ B ⊆ p '' connectedComponentIn (p ⁻¹' U) x := by
  set C := connectedComponentIn (p ⁻¹' U) x with hC
  have hCo : IsOpen C := h.isOpen_connectedComponentIn x hU
  have hDo : IsOpen (p ⁻¹' U \ C) := by
    refine isOpen_iff_forall_mem_open.2 fun z hz => ⟨connectedComponentIn (p ⁻¹' U) z, ?_,
      h.isOpen_connectedComponentIn z hU, mem_connectedComponentIn hz.1⟩
    refine subset_sdiff.2 ⟨connectedComponentIn_subset _ _, disjoint_left.2 fun w hw hwC => hz.2 ?_⟩
    rw [hC, connectedComponentIn_eq hwC, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hz.1
  have h1 : U \ B ⊆ interior (p '' C) ∪ interior (p '' C)ᶜ := fun v hv => by
    by_cases hvC : v ∈ p '' C
    · obtain ⟨z, hz, rfl⟩ := hvC
      refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
      rw [← h.isCoveringMapOn.isLocalHomeomorphOn.map_nhds_eq hv.2]
      exact image_mem_map (hCo.mem_nhds hz)
    · have := (hfin v hv.2).to_subtype
      obtain ⟨W, hW, hWD⟩ := (h.isCoveringMapOn v hv.2).exists_preimage_subset hDo fun z hz =>
        ⟨show p z ∈ U from (show p z = v from hz) ▸ hv.1, fun hzC => hvC ⟨z, hzC, hz⟩⟩
      refine Or.inr (mem_interior_iff_mem_nhds.2 (mem_of_superset hW fun w hw => ?_))
      rintro ⟨z, hz, rfl⟩
      exact (hWD hw).2 hz
  refine (hUB.subset_left_of_subset_union isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) h1 ?_).trans interior_subset
  obtain ⟨V, hVC, -, -, ⟨z, hzV, hzB⟩, -⟩ := h.exists_isConnected_diff_preimage x
    (hCo.mem_nhds (mem_connectedComponentIn hx))
  have hzU : p z ∈ U \ B := ⟨connectedComponentIn_subset (p ⁻¹' U) x (hVC hzV), hzB⟩
  exact ⟨p z, hzU, (h1 hzU).resolve_right fun h2 => interior_subset h2 ⟨z, hVC hzV, rfl⟩⟩

/-- **A branched covering with finitely many sheets is a proper map.** -/
theorem isProperMap : IsProperMap p := by
  refine isProperMap_iff_ultrafilter.2 ⟨h.continuous, fun 𝒰 y hy => ?_⟩
  -- one component over each neighbourhood belongs to the ultrafilter
  have h1 (U : OpenNhdsOf y) : ∃ x ∈ p ⁻¹' U, connectedComponentIn (p ⁻¹' U) x ∈ 𝒰 := by
    obtain ⟨V, hVU, hV, hyV, ⟨v, hv⟩, hVB⟩ :=
      h.exists_isConnected_diff y (U.isOpen.mem_nhds U.mem)
    have h2 : p ⁻¹' V ⊆ ⋃ z ∈ p ⁻¹' {v}, connectedComponentIn (p ⁻¹' V) z := fun x hx => by
      obtain ⟨z, hz, hzv⟩ := h.diff_subset_image_connectedComponentIn hfin hV hVB hx hv
      refine mem_biUnion hzv ?_
      rw [← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hx
    obtain ⟨z, hz, hz𝒰⟩ := (Ultrafilter.finite_biUnion_mem_iff (hfin v hv.2)).1
      (mem_of_superset (hy (hV.mem_nhds hyV)) h2)
    exact ⟨z, hVU ((show p z = v from hz) ▸ hv.1),
      mem_of_superset hz𝒰 (connectedComponentIn_mono z (preimage_mono hVU))⟩
  choose x hx hx𝒰 using h1
  -- these components are a consistent choice, and belong to a point over `y`
  obtain ⟨z, ⟨hz, hzK⟩, -⟩ := h.existsUnique_mem
    (K := fun U => connectedComponentIn (p ⁻¹' (U : Set X)) (x U)) (fun U V hUV => by
      obtain ⟨w, hwU, hwV⟩ := 𝒰.nonempty_of_mem (inter_mem (hx𝒰 U) (hx𝒰 V))
      show connectedComponentIn (p ⁻¹' (U : Set X)) (x U) ⊆
        connectedComponentIn (p ⁻¹' (V : Set X)) (x V)
      rw [connectedComponentIn_eq hwU, connectedComponentIn_eq hwV]
      exact connectedComponentIn_mono w (preimage_mono hUV)) fun U => ⟨x U, hx U, rfl⟩
  refine ⟨z, hz, (h.hasBasis_nhds z).ge_iff.2 fun U hU => ?_⟩
  subst hz
  exact connectedComponentIn_eq (hzK ⟨⟨U, hU.1⟩, hU.2⟩) ▸ hx𝒰 ⟨⟨U, hU.1⟩, hU.2⟩

end IsBranchedCovering
