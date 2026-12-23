/-
Small 3-manifolds.
-/
import Canon.TopManifold.Submanifold
import Canon.Manifold3.TwoSided
import Canon.Manifold3.Incompressible
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Irreducible

/-!
# Small 3-manifolds

A 3-manifold is small when it contains no incompressible surface other than boundary-parallel
ones.  As for the other notions of surfaces in 3-manifolds, a surface is a subset `S : Set M` of
a topological space `M`; the boundary of `M` is the intrinsic one, `TopManifold.boundary 3 M`,
through `Manifold3.IsBoundaryParallel` and `Manifold3.IsTwoSided`.

A surface here is compact, connected, two-sided and properly embedded:
`TopManifold.IsProperSubmanifold 3 2 S`, `IsCompact S`, `IsConnected S` and
`Manifold3.IsTwoSided S`.  It may have boundary, which then lies on the boundary of `M`: the
meridian disc of a solid torus is such a surface.

Incompressible surfaces are those of `Manifold3.IsIncompressible`, which sets 2-spheres aside,
together with the 2-spheres that bound no 3-ball.  The standard 2-sphere is the unit sphere of
`ℝ³`.

## Main definitions

* `Manifold3.IsSmall.IsObstruction S`: `S` is a surface of the kind that a small 3-manifold does
  not contain.
* `Manifold3.IsSmall M`: the space `M` is small.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The surfaces that obstruct smallness of a space `M`: the subset `S` is a properly embedded
surface (a proper 2-dimensional submanifold, with or without boundary), compact, connected and
two-sided; it is incompressible, or it is a 2-sphere that bounds no 3-ball in `M`; and it is not
boundary-parallel. -/
def IsSmall.IsObstruction (S : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 S ∧ IsCompact S ∧ IsConnected S ∧ IsTwoSided S ∧
    (IsIncompressible S ∨
      (Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ ¬ BoundsBall S)) ∧
    ¬ IsBoundaryParallel S

/-- The space `M` (a 3-manifold) is *small*: it contains no surface that is incompressible and
not boundary-parallel.  Surfaces are the compact, connected, two-sided, properly embedded ones,
with or without boundary; a 2-sphere, which `Manifold3.IsIncompressible` sets aside, counts as
incompressible when it bounds no 3-ball.  A projective plane never counts, as in
`Manifold3.IsIncompressible`; in an orientable 3-manifold, the setting of the source, none is
two-sided.  A solid torus is therefore not small, its meridian
disc being such a surface, and neither is `S² × S¹`.

The condition of the same name that is used for knot exteriors excludes closed surfaces only.
It is weaker, and it is not the one of the cited source: a solid torus satisfies it, while the
skein algebra `V(M)` at `A = -1` of a solid torus is a polynomial ring, of infinite dimension,
against the source's theorem that `V(M)` has finite dimension when `M` is small.

See more: bullock-characters p.16 ; bullock-characters p.17
Convention: we do not read the surfaces as closed: surfaces with boundary count, else the theorem as we formalise it fails for a solid torus; surfaces compact, connected, two-sided, proper; a sphere bounding no ball is incompressible; default outside compact orientable M (any space allowed): a two-sided projective plane is no obstruction.
-/
def IsSmall (M : Type*) [TopologicalSpace M] : Prop :=
  ¬ ∃ S : Set M, IsSmall.IsObstruction S

end Manifold3
