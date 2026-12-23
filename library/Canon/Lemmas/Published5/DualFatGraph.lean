/-
The dual fat graph of an ideal triangulation without boundary edges.
-/
import Canon.Published5.DualFatGraph
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# The dual fat graph of an ideal triangulation without boundary edges

If an ideal triangulation has no boundary edges, all half-edges of the dual fat graph start in a
triangle.

## Main results

* `Published5.dualFatGraph.opp_inl`, `Published5.dualFatGraph.facePerm_inl`: the opposite half-edge,
  and the next half-edge around the face on the left.
-/

open Surface Surface.IdealRealization

namespace Published5

variable {S : Type*} [TopologicalSpace S] {F : Type} {E : Type*} (T : IdealTriangulation S F E)
  (hT : ∀ e, T.IsInteriorEdge e)

include hT

/-- No side of a face is a boundary side when all edges are interior edges. -/
theorem not_isBoundarySide (f : F) (k : Fin 3) : ¬ IsBoundarySide T.side f k :=
  fun h => hT (T.side f k) ⟨(f, k), rfl, fun p hp => h p hp⟩

namespace dualFatGraph

/-- The half-edge opposite to the one across a side goes across the side that is glued to it. -/
theorem opp_inl (h : F × Fin 3) :
    (dualFatGraph T).opp (.inl h) = .inl (partner T.side h.1 h.2) :=
  opposite_inl (not_isBoundarySide T hT h.1 h.2)

/-- The half-edge that follows `h` on the boundary of the face on its left. -/
theorem facePerm_inl (h : F × Fin 3) : (dualFatGraph T).facePerm (.inl h) =
    .inl ((partner T.side h.1 h.2).1, (partner T.side h.1 h.2).2 - 1) := by
  refine ((dualFatGraph T).rot.symm_apply_eq).2 ((opp_inl T hT h).trans ?_)
  exact congrArg Sum.inl (Prod.ext rfl (sub_add_cancel (partner T.side h.1 h.2).2 1).symm)

end dualFatGraph

end Published5
