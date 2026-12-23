import Canon.Lemmas.Cluster.MutationFinite.SideLabelling
import Canon.Published3.Surface.TriangleAdjacency

/-!
# The signed adjacencies within one triangle in two forms

The edge that stands for an edge `i` of an ideal triangulation is the loop around `i`, and the
signed count of the corners of a triangle is the entry of its matrix.

## Main results

* `Published3.Links.TriangleAdjacency.standIn_eq`: the edge that stands for an edge.
* `Published3.Links.TriangleAdjacency.faceTerm_standIn`: the contribution of a triangle.
-/

open Surface Surface.IdealTriangulation

namespace Published3.Links.TriangleAdjacency

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- **The edge that stands for an edge** is the loop around it, and the edge itself if there is no
such loop. -/
theorem standIn_eq (i : E) : T.standIn i = enclosingLoop T i := by
  have h : enclosingLoop T i ∈ enclosingEdges T.side i := Finset.choose_mem _ _ _
  rw [T.enclosingEdges_eq_standIn, Finset.mem_singleton] at h
  exact h.symm

/-- A folded edge stands for no edge. -/
private theorem standIn_ne {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) (i : E) :
    T.standIn i ≠ T.side f k := by
  intro h'
  rcases T.eq_standIn_iff.1 h'.symm with ⟨g, m, h1, h2, h3⟩ | ⟨h1, h2⟩
  · have h4 := T.enclosingEdges_side_add_two (h1.trans h2.symm)
    rw [h3, T.enclosingEdges_of_side_eq h, Finset.singleton_inj] at h4
    exact T.side_add_two_ne_of_side_eq h h4
  · exact h1 f k h2 (h.symm.trans h2)

/-- **The contribution of a triangle** to the signed adjacency matrix, at the edges that stand for
two edges, is the entry of its matrix at these two edges. -/
theorem faceTerm_standIn (f : F) (i j : E) :
    T.faceTerm f (T.standIn i) (T.standIn j) = triangleAdjacency T f i j := by
  have e : (0 : Fin 3) + 1 = 1 ∧ (1 : Fin 3) + 1 = 2 ∧ (2 : Fin 3) + 1 = 0 := by decide
  have h (i : E) (k : Fin 3) (h : T.side f k = T.side f (k + 1)) := standIn_ne T h i
  have h0 := fun i => h i 0
  have h1 := fun i => h i 1
  have h2 := fun i => h i 2
  simp only [e.1, e.2.1, e.2.2] at h0 h1 h2
  simp only [triangleAdjacency, Matrix.of_apply, ← standIn_eq, faceTerm, Fin.exists_fin_succ,
    Fin.sum_univ_three, e.1, e.2.1, e.2.2]
  grind

end Published3.Links.TriangleAdjacency
