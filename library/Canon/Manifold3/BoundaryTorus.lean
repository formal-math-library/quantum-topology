/-
Torus boundary components of a 3-manifold with boundary.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Torus boundary components

A Dehn filling attaches a solid torus along a boundary component of a 3-manifold with boundary
that is a torus. In a compact 3-manifold with boundary whose interior is a hyperbolic manifold of
finite volume these components are at the cusps with torus cross-section.

* `Manifold3.IsBoundaryTorus M T`: the subset `T` of the 3-manifold with boundary `M` is a
  connected component of the boundary of `M` and is homeomorphic to the torus `S¹ × S¹`.
-/

open scoped Manifold

namespace Manifold3

/-- `IsBoundaryTorus M T` says that the subset `T` of the 3-manifold with boundary `M` is a torus
boundary component of `M`: it is the connected component, in the boundary of `M`, of some point
of the boundary, and it is homeomorphic to the torus `S¹ × S¹`. Nothing is required of the other
components of the boundary.

See more: standard textbooks
Convention: a boundary component is a connected component of the boundary of M in its subspace topology, and it is a torus when it is homeomorphic to S¹ × S¹; no parametrisation of the torus and no basis of its homology is chosen. -/
def IsBoundaryTorus (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (T : Set M) : Prop :=
  (∃ x ∈ (𝓡∂ 3).boundary M, T = connectedComponentIn ((𝓡∂ 3).boundary M) x) ∧
    Nonempty (T ≃ₜ Circle × Circle)

end Manifold3
