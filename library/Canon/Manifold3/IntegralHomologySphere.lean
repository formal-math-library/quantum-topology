/-
Integral homology 3-spheres among the closed oriented 3-manifolds, by the homology in every
degree.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Bordism.Basic

/-!
# Integral homology 3-spheres

An integral homology 3-sphere is a closed oriented 3-manifold whose integral homology is that of
the 3-sphere in every degree.

## Main definition

* `BordismB.ClosedOrientedManifold.IsIntegralHomologySphere M`: the closed oriented 3-manifold
  `M` has the integral homology of the 3-sphere.

The condition on the homology is `AlgebraicTopology.HasHomologyOfSphere`, which makes sense for
every space.  The predicate `Manifold3.IsIntegralHomologySphere`, used for manifolds that are
given without an orientation, asks for a closed connected 3-manifold with trivial first homology
group; it follows from the notion of this file.
-/

namespace BordismB.ClosedOrientedManifold

/-- The closed oriented 3-manifold `M` is an **integral homology 3-sphere**: its integral
homology coincides with that of the 3-sphere.  In full: for every degree `k`, the singular
homology group `H_k(M; ℤ)` is isomorphic to `H_k(S³; ℤ)`, where `S³` is the unit sphere of `ℝ⁴`.

See more: habiro-le-unified-simple-lie p.5
See more: habiro-unified-wrt p.1
Convention: manifolds are smooth and compact without boundary, as `BordismB.ClosedOrientedManifold` has them; homology is singular homology, and the isomorphisms are isomorphisms of abelian groups. -/
def IsIntegralHomologySphere (M : ClosedOrientedManifold 3) : Prop :=
  AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier

end BordismB.ClosedOrientedManifold
