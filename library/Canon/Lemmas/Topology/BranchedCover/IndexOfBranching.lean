import Canon.Lemmas.Topology.BranchedCover.BranchingSheets

/-!
# The index of branching

* `HasBranchingIndex.hasIndexOfBranching`: in a Hausdorff space the branching index is the index of
  branching, the number of sheets over small neighbourhoods.
* `HasIndexOfBranching.continuousAt`: at a point with an index of branching the map is continuous.
-/

open Set

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X} {x : M}
  {m : ℕ}

/-- At a point with an index of branching the map is continuous. -/
theorem HasIndexOfBranching.continuousAt (h : HasIndexOfBranching p B x m) : ContinuousAt p x := by
  obtain ⟨V, O, _, -, -, hx, hO, hOo, hp, -⟩ := h.2.2 univ Filter.univ_mem
  have hc : ContinuousOn p O :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hp.continuous)
  exact hc.continuousAt (hOo.mem_nhds (hO ▸ mem_connectedComponentIn hx))

/-- The branching index is the index of branching, the number of sheets over small
neighbourhoods. -/
theorem HasBranchingIndex.hasIndexOfBranching {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [T2Space M] (h : HasBranchingIndex F p B x m) : HasIndexOfBranching p B x m :=
  ⟨h.pos, h.mem, fun _ hW => h.exists_connectedComponentIn_ncard hW⟩
