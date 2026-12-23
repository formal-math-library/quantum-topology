import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.Published3.ThreeDIndex.EdgeEnds

/-!
# The ends of the edges of a triangulation: two versions that agree

Some proofs in the library take as the ends of an edge of a triangulation by glued tetrahedra the
classes of its smallest and of its largest vertex in a tetrahedron. The official notion takes the
classes of the two vertices as an unordered pair.

## Main results

* `Published3.Links.EdgeEnds.ends_eq_edgeEnds`: the two agree.
-/

open TuraevViro

namespace Published3.Links.EdgeEnds

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The ends of the edge that joins two vertices of a tetrahedron. -/
theorem edgeEnds_joinEdge (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    edgeEnds T (T.joinEdge t a b) = s(T.cuspAt t a, T.cuspAt t b) := by
  refine (Sym2.equivMultiset T.Cusp).symm_apply_eq.2 (Subtype.ext ?_)
  have hv : (TetEdge.join a b).1.val = {a, b} := by
    revert h; revert a b; decide
  change Multiset.map (T.cuspAt t) (TetEdge.join a b).1.val = _
  rw [hv]
  rfl

/-- **The ends of an edge** are the same in both versions. -/
theorem ends_eq_edgeEnds : T.ends = edgeEnds T := by
  funext e
  obtain ⟨t, a, b, h, rfl⟩ := T.exists_joinEdge e
  exact (T.ends_joinEdge t h).trans (edgeEnds_joinEdge T t h).symm

end Published3.Links.EdgeEnds
