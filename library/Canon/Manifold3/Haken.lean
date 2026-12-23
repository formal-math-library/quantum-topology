/-
Sufficiently large 3-manifolds and Haken manifolds.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Submanifold

/-!
# Sufficiently large 3-manifolds and Haken manifolds

As elsewhere in this folder a surface in a 3-manifold `M` is a subset `S : Set M` of a
topological space, and the boundary of `M` is the set `TopManifold.boundary 3 M` of its boundary
points; for a manifold in Mathlib's sense this is `(𝓡∂ 3).boundary M`.

## Main definitions

* `Manifold3.IsSufficientlyLarge.IsWitness S`: the kind of surface whose presence makes a
  3-manifold sufficiently large.
* `Manifold3.IsSufficientlyLarge M`: the space `M` contains such a surface.
* `Manifold3.IsHaken M`: the 3-manifold `M` is a Haken manifold.
-/

open scoped Manifold

namespace Manifold3

/-- The surfaces that witness sufficient largeness of a 3-manifold `M`.  The subset `S` is compact
and connected (so nonempty), it is a properly embedded surface (a proper 2-dimensional
submanifold, whose boundary is the part of `S` on the boundary of `M`), it is two-sided (it has a
bicollar neighbourhood), and it is incompressible and boundary-incompressible.  Being
incompressible, it lies in a 3-manifold `M`, and it is neither a 2-sphere, nor a projective
plane, nor a disc parallel into the boundary of `M`. -/
def IsSufficientlyLarge.IsWitness {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
    IsIncompressible S ∧ IsBoundaryIncompressible S

/-- A 3-manifold `M` is *sufficiently large* if it contains an incompressible and
boundary-incompressible surface: a compact, connected, two-sided, properly embedded surface which
is incompressible and boundary-incompressible.

The predicate is stated for an arbitrary topological space `M`, and it holds only when `M` is a
3-manifold, possibly with boundary: incompressibility asks that the ambient space be one
(`TopManifold.IsTopologicalManifold 3 M`: Hausdorff, second countable, and locally the closed
half-space of `ℝ³`).  The boundary of `M` is the set `TopManifold.boundary 3 M` of its boundary
points as a 3-manifold.

See more: thurston-gt3m-notes p.82
Convention: the surface is compact, connected and two-sided, as is standard; incompressibility (`Manifold3.IsIncompressible`) excludes 2-spheres, projective planes and discs parallel into the boundary; M is any 3-manifold, the source's being oriented, irreducible; default: no other space is sufficiently large. -/
def IsSufficientlyLarge (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ S : Set M, IsSufficientlyLarge.IsWitness S

/-- A *Haken manifold* is a compact, orientable, irreducible, sufficiently large 3-manifold.
Here `M` is a 3-manifold with (possibly empty) boundary, modelled on the half-space model
`𝓡∂ 3`; sufficient largeness is that of the underlying topological space, whose boundary points
are those of the manifold.  Hausdorff and second countable are not among the hypotheses on `M`,
but every Haken manifold is both, a sufficiently large space being a topological 3-manifold.

See more: thurston-gt3m-notes p.82
Convention: an oriented manifold is read as an orientable one, being Haken not depending on the orientation; sufficient largeness makes `M` Hausdorff and second countable; a disconnected Hausdorff `M` is Haken when it is compact, orientable and irreducible and one of its components is a Haken manifold. -/
def IsHaken (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] : Prop :=
  CompactSpace M ∧ Manifold.IsOrientableB (𝓡∂ 3) M ∧ IsIrreducible M ∧ IsSufficientlyLarge M

end Manifold3
