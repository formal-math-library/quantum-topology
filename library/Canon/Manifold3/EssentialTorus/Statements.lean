/-
Statement: the exterior of a tame knot contains an essential torus exactly when the knot is a
satellite knot.
-/
import Canon.Manifold3.EssentialTorus
import Canon.Knot.Exterior
import Canon.Knot.Satellite
import Canon.Knot.Tame

/-!
# Essential tori in knot exteriors and satellite knots

The 3-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)` and a knot is a subset `K` of it.
An exterior of `K` is a subset `E` of the sphere with `Knot.IsExterior K E`: the complement of an
open regular neighbourhood of `K`, a compact 3-manifold whose boundary is a torus.  The exterior
is taken as a subtype of the sphere.
-/

namespace Knot

/-- **Essential torus criterion for satellite knots.**  Let `K` be a tame knot in the 3-sphere
and let `E` be an exterior of `K`, the complement of an open regular neighbourhood of `K`.  Then
`E` contains an essential torus (a torus embedded in its interior that is incompressible and not
parallel to the boundary) if and only if `K` is a satellite knot, that is, the image of a pattern
under a tube of a non-trivial companion.

Catalogue: qt-prop-essential-torus-iff-satellite-of-a-nontrivial-companion
Convention: the exterior of the text is that of some tube of K; the statement is made for every exterior E of K, whichever neighbourhood is removed.
First proved or stated (we believe): Schubert (1953), Knoten und Vollringe. -/
theorem exists_isEssentialTorus_iff_isSatellite
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.IsTame K)
    (E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hE : Knot.IsExterior K E) :
    (∃ T : Set ↥E, Manifold3.IsEssentialTorus T) ↔ Knot.IsSatellite K := sorry

end Knot
