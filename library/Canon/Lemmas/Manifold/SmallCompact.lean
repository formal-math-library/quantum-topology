/-
Compact manifolds are small in the universe of their model.
-/
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Logic.Small.Set
import Mathlib.Data.Countable.Small
import Mathlib.Data.Fintype.Sets

/-!
# Compact charted spaces are small

## Main results

* `Manifold.small_of_compactSpace_chartedSpace`: a compact space with charts in a space `H` is
  small in the universe of `H`.
-/

universe u v

namespace Manifold

/-- A compact space with charts in a space `H` is small in the universe of `H`: finitely many
chart domains cover it, and each of them is in bijection with a subset of `H`. -/
theorem small_of_compactSpace_chartedSpace (H : Type v) [TopologicalSpace H] (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] : Small.{v} M := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (chartAt H x).source)
    fun x => chart_source_mem_nhds H x
  have hs : ∀ x : M, Small.{v} ((chartAt H x).source) := fun x =>
    small_of_injective (f := fun y : (chartAt H x).source => chartAt H x y)
      fun y y' hyy' => Subtype.ext ((chartAt H x).injOn y.2 y'.2 hyy')
  have hu : (Set.univ : Set M) = ⋃ x : (t : Set M), (chartAt H x.1).source := by
    rw [← Set.top_eq_univ, ← ht]
    exact Set.biUnion_eq_iUnion (t : Set M) fun x _ => (chartAt H x).source
  rw [← small_univ_iff, hu]
  infer_instance

end Manifold
