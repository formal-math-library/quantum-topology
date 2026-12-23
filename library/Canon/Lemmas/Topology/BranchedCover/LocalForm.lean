import Canon.Lemmas.BranchedCover.FlatChartShrink
import Canon.Lemmas.FurtherTheory.BranchedCover.LinkIndex
import Canon.Lemmas.Topology.BranchedCover.FiniteSheets

/-!
# The local form of a branched covering at a flat point of the branch set

* `hasBranchingIndex_iff_hasIndexOfBranching`: the charts in which a branched covering is
  `(z, t) ↦ (z ^ m, t)` exist at every point over a flat part of the branch set, so that the
  branching index is the number of sheets.
-/

open Set Topology

/-- **The branching index is the number of sheets**: where a chart straightens the branch set, the
charts in which the map is `(z, t) ↦ (z ^ m, t)` exist. -/
theorem hasBranchingIndex_iff_hasIndexOfBranching {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {M X : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace X] {p : M → X} {B : Set X} {x : M} {m : ℕ}
    {e : OpenPartialHomeomorph X (ℂ × F)} (hx : p x ∈ e.source)
    (he : ∀ y ∈ e.source, y ∈ B ↔ (e y).1 = 0) :
    HasBranchingIndex F p B x m ↔ HasIndexOfBranching p B x m := by
  have := FiniteDimensional.proper_real F
  refine ⟨fun h => h.hasIndexOfBranching, fun h => ?_⟩
  have hm := h.1
  have hxB := h.2.1
  obtain ⟨V, O, hOV, -, hV, hxV, hO, hOo, hp, hn⟩ := h.2.2 _ (e.open_source.mem_nhds hx)
  have hxO : x ∈ O := hO ▸ mem_connectedComponentIn hxV
  -- an open copy of `ℂ × F` in `V` with the branch set as the axis
  obtain ⟨d, hdV, hxd, hd, hdB⟩ := (e.restrOpen V hV).exists_source_subset_of_straighten
    (fun z hz => he z hz.1) ⟨hx, hxV⟩ hxB
  have hdt (q : ℂ × F) : q ∈ d.target := hd ▸ mem_univ q
  let c (q : ℂ × F) : V := ⟨d.symm q, (hdV (d.map_target (hdt q))).2⟩
  have hc' : IsOpenEmbedding (Subtype.val ∘ c) := d.symm.isOpenEmbedding hd
  have hc : IsOpenEmbedding c := (IsOpenEmbedding.of_comp_iff c hV.isOpenEmbedding_subtypeVal).1 hc'
  have hcB (q : ℂ × F) : (c q : X) ∈ B ↔ q.1 = 0 := by
    rw [hdB _ (d.map_target (hdt q)), d.right_inv (hdt q)]
  have hxc : hOV.restrict p O V ⟨x, hxO⟩ ∈ range c := ⟨d (p x), Subtype.ext (d.left_inv hxd)⟩
  -- the restriction over `V` is proper
  have hr := hp.isProperMap fun v hv => by
    refine Finite.of_finite_image ((finite_of_ncard_pos ((hn v v.2 hv).symm ▸ hm)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, congrArg Subtype.val hy⟩
  obtain ⟨k, hk, G, hG, hpG, a, ha⟩ := FurtherTheory.exists_power_chart_of_isProperMap hr
    hp.isCoveringMapOn (fun y _ N => hp.exists_isConnected_diff_preimage y) hp.hasBasis_nhds hc hcB
    hxc hxB
  have h' := FurtherTheory.hasBranchingIndex_of_isOpenEmbedding (G := Subtype.val ∘ G) (a := a) hc'
    hcB hk (hOo.isOpenEmbedding_subtypeVal.comp hG) (fun q => congrArg Subtype.val (hpG q))
    (by rw [Function.comp_apply, ha]; exact hxB)
  rw [Function.comp_apply, ha] at h'
  exact h.unique h'.hasIndexOfBranching ▸ h'
