/-
The skew-adjacency matrix depends only on the oriented surface and on the edges.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.SameEdges
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# The skew-adjacency matrix of an oriented surface

The faces of an ideal triangulation list their sides counterclockwise.  On an oriented surface a
smooth triangulation is compatible with the orientation when this order is the one of the
orientation.  Two such triangulations with the same edges have the same skew-adjacency matrix: the
matrix belongs to the edges and to the orientation of the surface, whatever lists are chosen.

## Main results

* `Links5.skewAdjacency_eq_of_edgeSet_eq`
-/

open Canon
open scoped Manifold

namespace Links5

variable {S : MarkedSurface} {F F' E : Type*} [Fintype F] [Fintype F'] [Fintype E] [DecidableEq E]
  {T : Surface.IdealTriangulation S.punctured F E}
  {T' : Surface.IdealTriangulation S.punctured F' E}

/-- The skew-adjacency matrix depends only on the oriented surface and on the edges: two ideal
triangulations with the same edges, whose faces list their sides counterclockwise for the
orientation of the surface, have the same matrix. -/
theorem skewAdjacency_eq_of_edgeSet_eq (he : ∀ e, T.edgeSet e = T'.edgeSet e)
    (h : T.IsSmooth (𝓡∂ 2) (.ofOther S.puncturedOrientation))
    (h' : T'.IsSmooth (𝓡∂ 2) (.ofOther S.puncturedOrientation)) :
    T.skewAdjacency = T'.skewAdjacency := by
  obtain ⟨τ, r, hs, -⟩ := exists_isFaceHomotopic h h' he
  ext i j
  refine Fintype.sum_equiv τ _ _ fun f => Fintype.sum_equiv (Equiv.addRight (r f)) _ _ fun k => ?_
  have h₁ := hs f (k + 1)
  rw [add_right_comm] at h₁
  simp only [Equiv.coe_addRight, hs, h₁]

end Links5
