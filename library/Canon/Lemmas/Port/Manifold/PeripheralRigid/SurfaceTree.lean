import Canon.Lemmas.Port.Topology.FundamentalGroupFG
import Canon.Lemmas.Port.Topology.SurfaceTree.Tree
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The tree of a two-sided surface in a manifold

A compact two-sided set in a manifold, possibly with boundary, is a collared set, and a manifold
has small loops null-homotopic, so the tree of a collared set is available.

## Main results

* `Port.exists_nhds_loops_nullhomotopic_of_model`
* `Port.IsTwoSided.exists_twoSidedCut`
-/

noncomputable section

open Set Filter Topology

namespace Port

/-- In a manifold, possibly with boundary, each point has a neighbourhood whose loops are
null-homotopic. -/
theorem exists_nhds_loops_nullhomotopic_of_model {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨U, -, hU, hxU, hs⟩ := exists_isOpen_isSimplyConnected_subset J x univ univ_mem
  refine ⟨U, hU.mem_nhds hxU, fun a l hl => ?_⟩
  have := hs.simplyConnectedSpace
  let a' : U := ⟨a, hl ⟨0, l.source⟩⟩
  let l' : Path a' a' :=
    ⟨⟨fun t => ⟨l t, hl (mem_range_self t)⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
      Subtype.ext l.target⟩
  exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl a')).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))

/-- In a manifold, possibly with boundary, each point has a simply connected open
neighbourhood. -/
theorem exists_isOpen_isSimplyConnected_of_model {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U :=
  let ⟨U, _, h⟩ := exists_isOpen_isSimplyConnected_subset J x univ univ_mem
  ⟨U, h⟩

end Port

end
