/-
Essential surfaces in the sense of Culler and Shalen.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Submanifold
import Mathlib.Topology.Connected.Basic

/-!
# Essential systems of surfaces

The surfaces produced by Culler and Shalen from an action of the fundamental group of a
3-manifold on a tree are possibly disconnected: they are nonempty finite disjoint unions of
properly embedded two-sided surfaces, and the conditions that make them essential are imposed on
each component separately.

As in the other files on surfaces in 3-manifolds, the surface is a subset `S` of the ambient
space `M`, the boundary of `M` is the intrinsic boundary `TopManifold.boundary 3 M`, and the
components of `S` are its connected components `connectedComponentIn S s`.

## Main definition

* `Manifold3.IsEssentialSystem S`: `S` is a nonempty properly embedded two-sided surface each of
  whose components is incompressible, is not a 2-sphere and is not parallel into the boundary of
  `M`.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The subset `S` of the 3-manifold `M` is an *essential system of surfaces*, that is, an
essential surface in the sense of Culler and Shalen, which need not be connected:

* `S` is a properly embedded surface in `M`, and it is not empty;
* `S` is two-sided: it has a bicollar neighbourhood in `M`, compatible with the boundary;
* every component of `S` is incompressible, is not homeomorphic to the 2-sphere, and is not
  parallel into the boundary of `M`.

Incompressibility already excludes 2-spheres, projective planes and discs parallel into the
boundary; the exclusion of 2-spheres is repeated, as in the sources' list of conditions.
Boundary-incompressibility is not part of this notion of an essential surface.

See more: afw-3-manifold-groups p.41 ; Culler and Shalen, Knots with only two strict essential surfaces,
arXiv:math/0404195, 1.12; Garden and Tillmann, An invitation to Culler-Shalen theory in arbitrary
characteristic, arXiv:2411.06859 (after Culler and Shalen, 1983)
Convention: essential as in Culler and Shalen, for nonempty two-sided surfaces: each component is incompressible, not a 2-sphere and not boundary-parallel (read for not isotopic to a boundary component); discs that are not boundary-parallel are allowed; boundary-incompressibility is not asked. -/
def IsEssentialSystem (S : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧ IsTwoSided S ∧
    ∀ s ∈ S, IsIncompressible (connectedComponentIn S s) ∧
      ¬ Nonempty (connectedComponentIn S s ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ IsBoundaryParallel (connectedComponentIn S s)

end Manifold3
