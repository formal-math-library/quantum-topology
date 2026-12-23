/-
An isotopy of a punctured surface fixes the punctures, uniformly in time.
-/
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Canon.Topology.Isotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UnitInterval

/-!
# Isotopies near the punctures

In a locally compact, locally connected Hausdorff space the inverses of a continuous family of
homeomorphisms form a continuous family.  So an isotopy of a punctured surface is proper, and if
it passes through the identity, the points near a puncture stay near it all the time.

* `Teichmuller.continuous_symm_family`: the inverse family.
* `Teichmuller.exists_nhds_isotopy_mem`: the points near a puncture.
-/

open Topology Set Filter

namespace Teichmuller

/-- The inverses of a continuous family of homeomorphisms of a locally compact, locally connected
Hausdorff space form a continuous family. -/
theorem continuous_symm_family {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X] (h : T → X ≃ₜ X)
    (hc : Continuous fun x : T × X => h x.1 x.2) :
    Continuous fun x : T × X => (h x.1).symm x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩ U hU
  set x₀ := (h t₀).symm y₀ with hx₀
  obtain ⟨K, hKn, hKU, hK⟩ := local_compact_nhds hU
  -- a connected neighbourhood of `y₀` whose closure avoids the image of the frontier
  have hy₀ : y₀ ∈ h t₀ '' interior K :=
    ⟨x₀, mem_interior_iff_mem_nhds.2 hKn, (h t₀).apply_symm_apply y₀⟩
  have hKo : IsOpen (h t₀ '' interior K) := (h t₀).isOpenMap _ isOpen_interior
  obtain ⟨C, hCn, hCK, hC⟩ := local_compact_nhds (hKo.mem_nhds hy₀)
  obtain ⟨W, ⟨hWo, hyW, hW⟩, hWC⟩ :=
    (LocallyConnectedSpace.open_connected_basis y₀).mem_iff.1 hCn
  have hfr : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier
    hK.isClosed.frontier_subset
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ frontier K, h t x ∈ Cᶜ := by
    refine hfr.eventually_forall_of_forall_eventually fun x hx => ?_
    refine hc.continuousAt.eventually (hC.isClosed.isOpen_compl.mem_nhds fun hxC => ?_)
    obtain ⟨x', hx', e⟩ := hCK hxC
    exact hx.2 (by rwa [show x' = x from (h t₀).injective e] at hx')
  have hev' : ∀ᶠ t in 𝓝 t₀, h t x₀ ∈ W := by
    have hcx : Continuous fun t => h t x₀ := hc.comp (continuous_id.prodMk continuous_const)
    exact hcx.continuousAt.eventually (hWo.mem_nhds (show h t₀ x₀ ∈ W by
      rwa [hx₀, (h t₀).apply_symm_apply]))
  refine mem_map.2 (mem_of_superset (prod_mem_nhds (hev.and hev') (hWo.mem_nhds hyW)) ?_)
  rintro ⟨t, y⟩ ⟨⟨hfrt, htW⟩, hy⟩
  refine hKU (interior_subset (?_ : (h t).symm y ∈ interior K))
  have hne : ((h t).symm '' W ∩ interior K).Nonempty :=
    ⟨x₀, ⟨_, htW, (h t).symm_apply_apply x₀⟩, mem_interior_iff_mem_nhds.2 hKn⟩
  refine (hW.isPreconnected.image _ (h t).symm.continuous.continuousOn).subset_left_of_subset_union
    isOpen_interior hK.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) ?_
    hne (mem_image_of_mem _ hy)
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzK : (h t).symm z ∈ K
  · refine Or.inl (by_contra fun hint => hfrt _ ⟨subset_closure hzK, hint⟩ ?_)
    rw [(h t).apply_symm_apply]
    exact hWC hz
  · exact Or.inr hzK

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {v : Sbar}

/-- A punctured surface is locally compact and locally connected, and Hausdorff. -/
theorem topology_of_isPuncturedSurface {g n : ℕ} (hι : Surface.IsPuncturedSurface ι g n) :
    T2Space S ∧ LocallyCompactSpace S ∧ LocallyConnectedSpace S := by
  have := t2Space_of_isPuncturedSurface hι
  have hplane : ∀ x : Sbar, ∃ E : ℂ → Sbar, IsOpenEmbedding E ∧ x ∈ range E := fun x => by
    obtain ⟨E, hE, hE0, -⟩ := exists_chart_of_isPuncturedSurface hι (x := x) univ_mem
    exact ⟨E, hE, 0, hE0⟩
  choose E hE hxE using hplane
  let : ChartedSpace ℂ Sbar :=
    { atlas := range fun x => ((hE x).toOpenPartialHomeomorph (E x)).symm
      chartAt := fun x => ((hE x).toOpenPartialHomeomorph (E x)).symm
      mem_chart_source := fun x => by simp [hxE x]
      chart_mem_atlas := fun x => mem_range_self x }
  have := ChartedSpace.locallyCompactSpace ℂ Sbar
  have := ChartedSpace.locallyPathConnectedSpace ℂ Sbar
  exact ⟨T2Space.of_injective_continuous hι.2.1.injective hι.2.1.continuous,
    hι.2.1.locallyCompactSpace,
    hι.2.1.locallyConnectedSpace⟩

/-- **The points near a puncture stay near it.** For an isotopy of a punctured surface that passes
through the identity, the points near a puncture are moved only inside a given neighbourhood. -/
theorem exists_nhds_isotopy_mem {g n : ℕ} (hι : Surface.IsPuncturedSurface ι g n) {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [PreconnectedSpace T] (h : T → S ≃ₜ S)
    (hc : Continuous fun x : T × S => h x.1 x.2) {t₀ : T} (h₀ : ∀ x, h t₀ x = x)
    (hv : v ∉ range ι) {N : Set Sbar} (hN : N ∈ 𝓝 v) :
    ∃ V ∈ 𝓝 v, ∀ (t : T) (x : S), ι x ∈ V → ι (h t x) ∈ N := by
  obtain ⟨hS, hlc, hlcn⟩ := topology_of_isPuncturedSurface hι
  have := t2Space_of_isPuncturedSurface hι
  have hcompact : CompactSpace Sbar := Surface.IsOfType.compactSpace hι.1
  obtain ⟨U, hU, hUd⟩ := hι.2.2.1.t2_separation
  -- the compact part off small neighbourhoods of the punctures
  set N' := interior N ∩ U v
  have hN' : IsOpen N' ∧ v ∈ N' :=
    ⟨isOpen_interior.inter (hU v).2, mem_interior_iff_mem_nhds.2 hN, (hU v).1⟩
  set O := ⋃ w ∈ (range ι)ᶜ \ {v}, U w
  have hO : IsOpen O := isOpen_biUnion fun w _ => (hU w).2
  have hsub : (N' ∪ O)ᶜ ⊆ range ι := by
    intro x hx
    by_contra hxr
    by_cases hxv : x = v
    · exact hx (Or.inl (hxv ▸ hN'.2))
    · exact hx (Or.inr (mem_biUnion ⟨hxr, hxv⟩ (hU x).1))
  have hK : IsCompact (ι ⁻¹' (N' ∪ O)ᶜ) := by
    rw [hι.2.1.isInducing.isCompact_iff, image_preimage_eq_of_subset hsub]
    exact (hN'.1.union hO).isClosed_compl.isCompact
  have hL : IsCompact ((fun x : T × S => (h x.1).symm x.2) '' (univ ×ˢ (ι ⁻¹' (N' ∪ O)ᶜ))) :=
    (isCompact_univ.prod hK).image (continuous_symm_family h hc)
  have hW : N' ∩ (ι '' ((fun x : T × S => (h x.1).symm x.2) '' (univ ×ˢ (ι ⁻¹' (N' ∪ O)ᶜ))))ᶜ ∈
      𝓝 v := by
    refine inter_mem (hN'.1.mem_nhds hN'.2)
      ((hL.image hι.2.1.continuous).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨x, -, rfl⟩
    exact hv (mem_range_self x)
  refine ⟨_, hW, fun t x hx => interior_subset (?_ : ι (h t x) ∈ interior N)⟩
  -- the orbit of the point in time is connected and avoids the compact part
  have hall : ∀ s, ι (h s x) ∈ N' ∪ O := fun s => by
    by_contra hs
    exact hx.2 ⟨x, ⟨(s, h s x), ⟨mem_univ _, hs⟩, (h s).symm_apply_apply x⟩, rfl⟩
  have hdisj : Disjoint N' O := disjoint_iUnion₂_right.2 fun w hw =>
    (hUd hv hw.1 (Ne.symm hw.2)).mono_left inter_subset_right
  have hcont : Continuous fun s => ι (h s x) :=
    hι.2.1.continuous.comp (hc.comp (continuous_id.prodMk continuous_const))
  have hne : (range (fun s => ι (h s x)) ∩ N').Nonempty := ⟨ι x, ⟨t₀, by simp [h₀]⟩, hx.1⟩
  exact ((isPreconnected_range hcont).subset_left_of_subset_union hN'.1 hO hdisj
    (by rintro _ ⟨s, rfl⟩; exact hall s) hne ⟨t, rfl⟩).1

end Teichmuller
