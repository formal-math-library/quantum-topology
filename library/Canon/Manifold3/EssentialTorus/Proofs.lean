import Canon.Manifold3.EssentialTorus.Statements
import Canon.Bridge.Proofs.Knot.EssentialTorus
import Canon.Bridge.Proofs.Knot.Satellite

/-!
# Essential tori in knot exteriors and satellite knots: proof

* `Knot.exists_isEssentialTorus_iff_isSatellite_proved`: the exterior of a tame knot contains an
  essential torus exactly when the knot is a satellite knot.
-/

namespace Knot

/-- **The essential torus criterion for satellite knots, proved.**

Route: as in the literature, by Alexander's torus theorem (`Canon.exists_tube_of_bicollared_torus`)
and the loop theorem, by which a pattern off which a non-trivial loop of the boundary torus is
null-homotopic lies in a ball (`Canon.exists_ball_of_boundaryMap_nullhomotopic`), put together in
`Canon.exists_essentialTorus_iff_isSatelliteKnot_proved`. It is carried over by
`Knot.IsExterior.exists_isEssentialTorus_iff_other`, where the loop theorem turns the loop condition
into injectivity on fundamental groups
(`Manifold3.isLoopIncompressible_iff_isPi1Injective_of_isTwoSided`), and by
`Knot.isSatellite_iff_isSatelliteKnot`, where an arbitrary embedded solid torus is shrunk to a
tube. -/
theorem exists_isEssentialTorus_iff_isSatellite_proved
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_hK : Knot.IsTame K)
    (E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hE : Knot.IsExterior K E) :
    (∃ T : Set ↥E, Manifold3.IsEssentialTorus T) ↔ Knot.IsSatellite K :=
  hE.exists_isEssentialTorus_iff_other.trans isSatellite_iff_isSatelliteKnot.symm

end Knot
