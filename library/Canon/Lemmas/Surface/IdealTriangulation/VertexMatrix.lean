/-
The vertex matrix of an ideal triangulation is its orientation matrix.
-/
import Canon.Surface.IdealTriangulation.VertexMatrix
import Canon.Lemmas.Surface.IdealTriangulation.ClockwiseSign

/-!
# The vertex matrix and the orientation matrix

Lê's vertex matrix of a triangulation adds up the local clockwise signs of the half-edges of two
edges at the vertices; Muller's orientation matrix counts pairs of ends of the two edges at a
common vertex, one clockwise of the other.  In the combinatorial form of a triangulation both
are the same signed count of pairs of corners.

## Main results

* `Surface.IdealTriangulation.vertexMatrix_eq_orientationMatrix`: the vertex matrix is the
  orientation matrix.
* `Surface.IdealTriangulation.vertexMatrix_apply_eq_sum`: an entry of the vertex matrix as a sum
  over finite types.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
  (T : IdealTriangulation S F E)

/-- The vertex matrix of an ideal triangulation is its orientation matrix. -/
theorem vertexMatrix_eq_orientationMatrix : T.vertexMatrix = T.orientationMatrix := by
  ext a b
  rw [vertexMatrix, Matrix.of_apply]
  exact T.finsum_clockwiseSign_eq_orientationMatrix a b

/-- An entry of the vertex matrix as a sum of local clockwise signs over finite types, with an
indicator of the half-edges of the two edges. -/
theorem vertexMatrix_apply_eq_sum [Fintype T.Vertex] [Fintype T.HalfEdge] [DecidableEq E]
    (a b : E) :
    T.vertexMatrix a b = ∑ p : T.Vertex, ∑ a' : T.HalfEdge, ∑ b' : T.HalfEdge,
      if a'.edge = a ∧ b'.edge = b then T.clockwiseSign p a' b' else 0 := by
  rw [vertexMatrix, Matrix.of_apply, T.finsum_halfEdge_eq_sum]

end Surface.IdealTriangulation
