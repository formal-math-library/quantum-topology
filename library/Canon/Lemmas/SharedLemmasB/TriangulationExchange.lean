/-
The exchange matrix of an ideal triangulation is skew-symmetric in the exchangeable edges.
-/
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Skein.Cluster.QuantumSurface
import Canon.Surface.IdealTriangulation.ExchangeMatrix

/-!
# Exchange matrices of ideal triangulations

The exchangeable edges of an ideal triangulation are those that are not boundary edges. With its
rows split into these and the boundary edges, the exchange matrix of the triangulation is an
exchange matrix of skew-symmetric type.

## Main results

* `SharedLemmasB.TriangulationExchange.isExchangeMatrix_exchangeMatrix`
-/

namespace SharedLemmasB.TriangulationExchange

open Surface

/-- The exchange matrix of an ideal triangulation, with its rows split into the edges that are not
boundary edges and the boundary edges, is an exchange matrix of skew-symmetric type. -/
theorem isExchangeMatrix_exchangeMatrix {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
    [DecidableEq E] (T : IdealTriangulation S F E) :
    Matrix.IsExchangeMatrix (T.exchangeMatrix.submatrix
      (Sum.elim Subtype.val Subtype.val : _ ⊕ {e : E // T.IsBoundaryEdge e} → E) id) :=
  Matrix.ext fun i j => T.skewAdjacency_apply_eq_neg j i

end SharedLemmasB.TriangulationExchange
