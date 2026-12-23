import Canon.Other.Proofs.Knot.Sphere.Satellite
import Canon.Other.Proofs.Knot.Sphere.TorusKnot
import Canon.Other.Proofs.Manifold.Hyperbolic.Volume
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialTorus
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Criterion
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# Proof of the torus criterion for satellite knots
-/

namespace Canon

/-- The exterior of a knot in the three-sphere contains an essential torus exactly when the knot
is a satellite knot.

Route: as in the literature, by Alexander's torus theorem and the loop theorem, on topological
objects made regular by handle straightening (`Smoothing.handleStraightens`, through
`IsTube.exists_isSmoothTube`). An essential torus bounds a solid torus
(`exists_tube_of_bicollared_torus`); the knot lies inside and in no ball of it
(`exists_meridian_nullhomotopic_of_subset_ball`); were it isotopic to the core, the torus would
be boundary parallel (`exists_product_of_nested_tubes`, a product from bijectivity on fundamental
groups); an unknotted core would make the torus compressible
(`IsUnknotInSphere.not_injective_map_torus`). Conversely the companion's torus injects on
fundamental groups (`injective_map_companionTorus`, resting on the loop theorem through
`exists_ball_of_boundaryMap_nullhomotopic` and `isUnknotInSphere_of_nullhomotopic`), and a
product to the boundary would carry the core onto the pattern
(`exists_homeomorph_image_core_of_isBoundaryParallel`). -/
theorem exists_essentialTorus_iff_isSatelliteKnot_proved {K : Set SphereThree}
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hK : tubeCore τ = K) :
    (∃ T : Set (knotExterior τ), IsEssentialTorus T) ↔ IsSatelliteKnot K :=
  exists_isEssentialTorus_iff Smoothing.handleStraightens hτ hK

end Canon
