/-
Essential surfaces in 3-manifolds, two-sided or one-sided.
-/
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TubularBoundary
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Submanifold

/-!
# Essential surfaces

A surface in a 3-manifold `M` is a subset `S : Set M` of a topological space; the boundary of `M`
is the intrinsic one, `TopManifold.boundary 3 M`.  Essential surfaces carry their setting with
them: `M` is a topological 3-manifold, possibly with boundary
(`TopManifold.IsTopologicalManifold 3 M`).

The source followed here calls a properly embedded surface essential when its fundamental groups
inject into those of `M`, and states this to be equivalent to the surface being incompressible
and boundary-incompressible; for a one-sided surface, such as a Möbius band spanned by a knot,
the two conditions are put on the boundary of a tubular neighbourhood of the surface, which is
two-sided.  The second description is the definition below.  Incompressible is the loop
condition `Manifold3.IsLoopIncompressible`: whenever an embedded disc of `M` meets the surface
exactly in its boundary circle, that circle bounds a disc in the surface.  Boundary-incompressible
is `Manifold3.IsBoundaryIncompressible`: whenever a simple arc of the surface with end points on
the boundary of the surface can be moved in `M` into the boundary of `M`, it can be moved in the
surface into the boundary of the surface.

The two descriptions of the source differ on surfaces parallel into the boundary.  The annulus
`{re z = 0}` of the solid torus is injective on fundamental groups, and the arc across it can be
moved into the boundary of the solid torus and not into that of the annulus.  The exterior of a
non-trivial knot contains such an annulus for every slope, while a knot has finitely many boundary
slopes.  In an orientable 3-manifold the two-sided surfaces are the orientable ones, so these are
the two cases of the definition used for the boundary slopes of a knot and for the surfaces of the
strong slope conjecture.

The surface need not be connected: the disc of the loop condition meets the whole surface
exactly in its boundary circle, and an arc of the surface lies on one component.

## Main definitions

* `Manifold3.IsEssentialSurface S`: `S` is a properly embedded essential surface of `M`.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- `S` is a properly embedded surface of the 3-manifold `M`: a proper `2`-dimensional
submanifold, that is, a closed subset which is locally flat, with its boundary on the boundary of
`M`. -/
def IsProperlyEmbeddedSurface (S : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 S

/-- `S` is a properly embedded essential surface of the 3-manifold `M`; it is not empty, and it
need not be connected.  The space `M` is a topological 3-manifold, possibly with boundary.

If `S` is two-sided in `M`, which in an orientable `M` says that `S` is orientable, this means
that `S` is incompressible and boundary-incompressible.  If `S` is one-sided, it means that the
boundary `D` of some tubular neighbourhood of `S` is a properly embedded surface which is
incompressible and boundary-incompressible.

Incompressible is the loop condition: whenever an embedded disc of `M` meets the surface exactly
in its boundary circle, that circle bounds a disc in the surface.  Spheres and discs are not
excluded.

Boundary-incompressible is the condition on simple arcs: every simple arc of the surface with both
end points on the boundary of the surface that can be moved in `M` into the boundary of `M` can be
moved in the surface into the boundary of the surface, the end points staying on the boundaries.

The source first describes essential surfaces by injectivity on fundamental groups, and states
the description above to be equivalent.  It is not for surfaces parallel into the boundary: the
annulus `{re z = 0}` of the solid torus `D² × S¹`, the exterior of the unknot, is injective on
fundamental groups, and the arc across it can be moved into the boundary torus, but not inside the
annulus.

See more: kalfagianni-tran-knot-cabling p.5
Convention: the source's second description (stated equivalent to the first) is the definition; orientable is read as two-sided, as in orientable `M`; `S` is not empty; incompressible: if a disc meets `S` exactly in its boundary circle, that circle bounds a disc in `S`; ∂-incompressible: a simple arc of `S` that can be moved into `∂M` can be moved in `S` into `∂S`.
-/
def IsEssentialSurface (S : Set M) : Prop :=
  IsProperlyEmbeddedSurface S ∧ S.Nonempty ∧
    (IsTwoSided S → IsLoopIncompressible S ∧ IsBoundaryIncompressible S) ∧
    (¬ IsTwoSided S →
      ∃ D : Set M, IsTubularBoundary S D ∧ IsProperlyEmbeddedSurface D ∧
        IsLoopIncompressible D ∧ IsBoundaryIncompressible D) ∧
    TopManifold.IsTopologicalManifold 3 M

end Manifold3
