/-
The interior of a connected manifold with boundary is connected.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Connected interiors

## Main results

* `Manifold.isPreconnected_interior`: the interior of a connected smooth manifold with boundary is
  connected.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The interior of a connected manifold with boundary is connected. -/
theorem isPreconnected_interior [PreconnectedSpace M] : IsPreconnected ((𝓡∂ n).interior M) := by
  rintro u v hu hv huv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  have hc : closure ((𝓡∂ n).interior M ∩ u) ∪ closure ((𝓡∂ n).interior M ∩ v) = univ := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv]
    exact (𝓡∂ n).dense_interior.closure_eq
  obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := M)) _ _
    isClosed_closure isClosed_closure hc.ge ⟨a, mem_univ _, subset_closure ⟨ha, hau⟩⟩
    ⟨b, mem_univ _, subset_closure ⟨hb, hbv⟩⟩
  obtain ⟨B, hB, hxB, -, h⟩ := HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := n) x
    Filter.univ_mem
  obtain ⟨c, hcB, hc, hcu⟩ := mem_closure_iff.1 hxu B hB hxB
  obtain ⟨d, hdB, hd, hdv⟩ := mem_closure_iff.1 hxv B hB hxB
  obtain ⟨e, he, h⟩ := h u v hu hv (inter_subset_right.trans huv) ⟨c, ⟨hcB, hc⟩, hcu⟩
    ⟨d, ⟨hdB, hd⟩, hdv⟩
  exact ⟨e, he.2, h⟩

end Manifold
