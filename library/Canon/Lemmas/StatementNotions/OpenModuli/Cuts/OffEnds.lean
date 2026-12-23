/-
Moving cut systems off the ends of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CollarReading
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.EndMoves

/-!
# Cut systems off the ends

The arcs of a cut system of a surface with wide ends can be moved off these, which does not change
their classes.

## Main results

* `StatementNotions.OpenModuli.IsCutSystem.map`
* `StatementNotions.OpenModuli.IsEnds.exists_isCutSystem_disjoint`
-/

open Set Filter Topology Function Manifold StableMappingClass.EarleEells
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- Diffeomorphisms carry cut systems to cut systems. -/
theorem IsCutSystem.map {S T ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [T2Space S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] [Finite ι]
    {κ : ι → Strip S} (h : IsCutSystem κ) {f : S → T} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hfi : Injective f) (hfs : Surjective f) : IsCutSystem (Strip.map hf hfi ∘ κ) := by
  have hfe := isOpenEmbedding_of_isLocalDiffeomorph hf hfi
  have hW : (⋃ i, range ((Strip.map hf hfi ∘ κ) i).arc.1)ᶜ =
      f '' (⋃ i, range (κ i).arc.1)ᶜ ∪ ∅ := by
    simp only [comp_apply, range_arc_map, ← image_iUnion, union_empty]
    exact (image_compl_eq ⟨hfi, hfs⟩).symm
  refine ⟨fun i j hij => ?_, fun x hx => ?_⟩
  · simp only [comp_apply, range_arc_map]
    exact (disjoint_image_iff hfi).2 (h.disjoint hij)
  · obtain ⟨x, rfl⟩ := hfs x
    rw [← mem_compl_iff, hW, union_empty, hfi.mem_set_image] at hx
    rw [hW, connectedComponentIn_image_union hfe (isClosed_iUnion_arc κ).isOpen_compl isOpen_empty
      (disjoint_empty _) hx]
    have := h.simplyConnected x hx
    exact (hfe.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace

section Ends

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {κ : Type} [Finite κ] {R r : ℝ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {e : κ → EuclideanHalfSpace 2 → S}

omit [T2Space S] in
/-- Compact sets avoid the outer parts of the ends. -/
theorem IsEnds.exists_notMem (h : IsEnds R o e) {K : Set S} (hK : IsCompact K) :
    ∃ s > 1, ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < s → e k z ∉ K := by
  have h1 : ∀ k, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ z : EuclideanHalfSpace 2, ‖z.1‖ = s → e k z ∉ K :=
    fun k => eventually_comap.1 ((h.tendsto k).eventually hK.compl_mem_cocompact)
  obtain ⟨s, hs, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 h1)
  exact ⟨s, hs, fun k z hz hz' => h2 ⟨hz, hz'⟩ k z rfl⟩

/-- The ends are closed up to each radius. -/
theorem IsEnds.isClosed_iUnion (h : IsEnds R o e) (hr : r < R) :
    IsClosed (⋃ k, e k '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ r}) := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨s, hs, h1⟩ := h.exists_notMem hK
  have h2 : IsCompact (⋃ k, e k '' ({z | ‖z.1‖ ≤ r} ∩ {z | s ≤ ‖z.1‖})) :=
    isCompact_iUnion fun k => ((CappedSurface.isCompact_halfPlane r).inter_right
      (isClosed_le continuous_const continuous_subtype_val.norm)).image_of_continuousOn fun z hz =>
        (h.isLocalDiffeomorphAt k z (hs.trans_le hz.2)
          (hz.1.trans_lt hr)).contMDiffAt.continuousAt.continuousWithinAt
  have h3 : x ∉ ⋃ k, e k '' ({z | ‖z.1‖ ≤ r} ∩ {z | s ≤ ‖z.1‖}) := fun h3 => by
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 h3
    exact hx (mem_iUnion.2 ⟨k, z, ⟨hs.trans_le hz.2, hz.1⟩, rfl⟩)
  filter_upwards [hxK, h2.isClosed.isOpen_compl.mem_nhds h3] with y hy hy' h4
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 h4
  exact hy' (mem_iUnion.2 ⟨k, z, ⟨hz.2, not_lt.1 fun h5 => h1 k z hz.1 h5 hy⟩, rfl⟩)

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Diffeomorphisms that are isotopic to the identity do not change the classes of arcs. -/
theorem mapArcs_move (G : Move (𝓡∂ 2) ℝ S) (h0 : ∀ x, G.toFun (0, x) = x)
    (h : ∀ t, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => G.toFun (t, x))
    (A : ArcClass ((𝓡∂ 2).boundary S)) : mapArcs (h 1) A = A := by
  have hc : Continuous fun p : I × S => G.toFun ((p.1 : ℝ), p.2) :=
    G.contMDiff_toFun.continuous.comp (by fun_prop)
  exact (ArcClass.map_eq_map_of_homotopy (f := .id S) (hf := mapsTo_id _) ⟨_, hc⟩ h0
    (fun _ => rfl) (fun t x hx => ((h t).preimage_boundary (by simp)).ge hx) A).symm.trans
      (ArcClass.map_id A)

/-- **Cut systems off the ends.** -/
theorem IsEnds.exists_isCutSystem_disjoint (h : IsEnds R o e) (hR : 8 < R) {ι : Type*} [Finite ι]
    {c : ι → Strip S} (hc : IsCutSystem c) : ∃ d : ι → Strip S, IsCutSystem d ∧
      arcClasses d = arcClasses c ∧
      ∀ i, Disjoint (range (d i).arc.1) (⋃ k, e k '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ 8}) := by
  obtain ⟨s, hs, h1⟩ := h.exists_notMem
    (isCompact_iUnion fun i => isCompact_range (c i).arc.1.continuous)
  obtain ⟨f, K, hK, hKR, hfK, hf0, hfl, -, hf1⟩ :=
    exists_annulusMove (lt_min hs one_lt_two) ((min_le_right _ _).trans (by norm_num)) hR
  obtain ⟨G, hG, hG0⟩ := h.exists_move f hK hKR hfK
  have hG' : ∀ t, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => G.symm.toFun (t, x) := fun t =>
    (member G.symm t).isLocalDiffeomorph
  have hi : Injective fun x => G.symm.toFun (1, x) := (member G.symm 1).injective
  have hG1 : ∀ x, G.symm.toFun (0, x) = x := fun x => by
    conv_lhs => rw [← hG0 0 hf0 x]
    exact G.left_inv 0 x
  refine ⟨_, hc.map (hG' 1) hi (member G.symm 1).surjective, ?_, fun i => disjoint_left.2 ?_⟩
  · rw [← mapArcs_arcClasses]
    exact (image_congr fun A _ => mapArcs_move G.symm hG1 hG' A).trans (image_id _)
  · rintro x hx hx'
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx'
    rw [comp_apply, range_arc_map] at hx
    obtain ⟨y, hy, hyz⟩ := hx
    have h2 : G.toFun (1, e k z) = y := by
      rw [← hyz]
      exact G.right_inv 1 y
    rw [hG 1 k z hz.1 (hz.2.trans_lt hR)] at h2
    exact h1 k _ (hfl 1 z hz.1) ((hf1 z hz.2).trans_le (min_le_left _ _))
      (mem_iUnion.2 ⟨i, h2 ▸ hy⟩)

end Ends

end StatementNotions.OpenModuli
