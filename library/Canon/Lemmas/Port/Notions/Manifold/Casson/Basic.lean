import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.KnotPolynomial.AlexanderModule
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Mathlib.Algebra.Polynomial.Laurent
import Canon.Lemmas.Port.Notions.Manifold.HomologySphere
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.OrientedHomeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Casson's axioms for an invariant of integral homology spheres

An oriented integral homology sphere is a closed oriented smooth 3-manifold with the homology of
the 3-sphere. Casson's invariant is an integer-valued function of these, unchanged by
orientation-preserving homeomorphisms, zero on the 3-sphere and changing under surgery with
coefficient `1 / n` on a knot by `n / 2` times the second derivative of its Alexander polynomial.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Port

/-- An oriented integral homology 3-sphere: a closed oriented smooth 3-manifold which is an
integral homology sphere.

-/
structure OrientedHomologySphere extends ClosedOrientedManifold 3 where
  /-- It has the homology of the 3-sphere. -/
  isIntegralHomologySphere : IsIntegralHomologySphere carrier

namespace OrientedHomologySphere

/-- The same homology sphere with the opposite orientation.
-/
@[reducible]
def reverse (M : OrientedHomologySphere) : OrientedHomologySphere :=
  ⟨M.toClosedOrientedManifold.reverse, M.isIntegralHomologySphere⟩

end OrientedHomologySphere

end Port
