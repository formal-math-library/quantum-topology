/-
The maps that add a crossing of the torus, for two theories of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CrossingMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedCircles

/-!
# Adding a crossing of the torus to signed groups

A surface has a torus in the place of a disc of another one.  For maps of the two surfaces to the
circle the maps `x ↦ x × {p}` of the signed groups join the two theories of circles.

## Main definitions

* `RefinedNotions.SignedNaturality.crossingMaps`: the maps.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) (m : Fin E.k) (u : C(E.Surface, Circle))
  (u' : C((N.model hc).Surface, Circle))

/-- **The maps** `x ↦ x × {p}` of the signed groups for two maps to the circle. -/
def crossingMaps : NeckMaps hc (circleTheory u m) (circleTheory (E := N.model hc) u' m) where
  IsNeck p _ _ _ _ _ _ _ r _ _ _ _ _ _ _ q g := IsCrossingHom m u u' p r q g

end RefinedNotions.SignedNaturality
