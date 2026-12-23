/-
The exchange matrix of an ideal triangulation consists of the pairings of its edges.
-/
import Canon.Surface.IdealTriangulation.ClockwisePairing
import Canon.Surface.IdealTriangulation.ExchangeMatrix

/-!
# The exchange matrix and the immediate-clockwise pairing

The column of the exchange matrix of an ideal triangulation at an edge that is not a boundary edge
consists of the immediate-clockwise pairings of all the edges with it.

## Main results

* `SharedLemmasB.ExchangePairing.exchangeMatrix_apply`: the entries are the pairings.
-/

namespace SharedLemmasB.ExchangePairing

open Surface

/-- The entry of the exchange matrix at the edges `x` and `y` is their immediate-clockwise
pairing. -/
theorem exchangeMatrix_apply {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
    [DecidableEq E] (T : IdealTriangulation S F E) (x : E) (y : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.exchangeMatrix x y = T.clockwisePairing x y :=
  rfl

end SharedLemmasB.ExchangePairing
