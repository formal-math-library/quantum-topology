/-
Haken manifolds among topological 3-manifolds.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Orientation
import Canon.TopManifold.Submanifold

/-!
# Haken manifolds without an atlas

The algorithms of 3-manifold theory take triangulations as inputs, and the space of a
triangulation carries no atlas, so the notion of a Haken manifold is given here for a topological
space.  It asks less of the surface than `Manifold3.IsHaken`: no boundary-incompressibility.

Two forms are in use.  In the first the surface may have several components and is incompressible
in the sense of compressing discs; in the second it is connected and injective on fundamental
groups.

## Main definitions

* `Manifold3.IsTopologicalHaken M`: the compressing-disc form.
* `Manifold3.IsPi1Haken M`: the form by fundamental groups.
-/

namespace Manifold3

/-- The surfaces that make an orientable irreducible 3-manifold Haken in the compressing-disc
form: proper 2-dimensional submanifolds that are two-sided and incompressible. -/
def IsTopologicalHaken.IsWitness {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧ IsIncompressible S

/-- The surfaces that make an orientable irreducible 3-manifold Haken in the form by fundamental
groups: connected proper 2-dimensional submanifolds that are two-sided, `π₁`-injective, and
neither a 2-sphere nor a boundary-parallel disc. -/
def IsPi1Haken.IsWitness {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
    ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsPi1Injective S ∧
    ¬ (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsBoundaryParallel S)

/-- The space `M` is a *Haken manifold* in the sense of Lackenby: it is a compact, connected,
orientable, irreducible 3-manifold, possibly with boundary, that contains a compact, orientable,
properly embedded, incompressible surface `S`.

The surface is a proper 2-dimensional submanifold of `M`, so it is closed and hence compact.  It
may have several components and is not empty.  Incompressible is `Manifold3.IsIncompressible`: no
component is a 2-sphere or a disc that can be pushed into `∂M`, and the boundary circle of a disc
of `M` that meets `S` in this circle alone bounds a disc in `S`.

See more: lackenby-algorithms-3-manifold-theory p.27
Convention: topological category with locally flat surfaces, in dimension 3 the same as PL; orientable is read as two-sided, the same in an orientable M; a disc is excluded when isotopic into the boundary, in an irreducible M the same as its circle bounding a disc in ∂M; a ball is not Haken. -/
def IsTopologicalHaken (M : Type*) [TopologicalSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ TopManifold.IsTopologicalManifold 3 M ∧
    Nonempty (TopManifold.Orientation 3 M) ∧ IsIrreducible M ∧
    ∃ S : Set M, IsTopologicalHaken.IsWitness S

/-- The space `M` is a *Haken manifold* in the sense of fundamental groups: it is a compact,
connected, orientable, irreducible 3-manifold, possibly with boundary, that contains a compact,
connected, orientable, properly embedded surface `S` such that

* `S` is not a 2-sphere,
* the inclusion induces an injective homomorphism `π₁(S) → π₁(M)`, and
* `S` is not a disc that, together with a disc in `∂M`, bounds a 3-ball in `M`, that is, not a
  boundary-parallel disc: such a ball is a product `S × [0, 1]` from `S` into `∂M` whose side over
  `∂S` lies in `∂M`.

See more: thurston-gt3m-notes p.82; afw-3-manifold-groups p.33
See more: lackenby-algorithms-3-manifold-theory p.27
Convention: Haken as Lackenby defines it, by an incompressible surface alone with no boundary-incompressibility; the surface is connected (a component of one will do) and incompressible in the form by fundamental groups, which Thurston records as equivalent for two-sided surfaces: not a 2-sphere, not a disc that can be pushed into `∂M`, and `π₁`-injective; so a solid torus is Haken and a ball is not; locally flat surfaces; orientable is read as two-sided, the same in an orientable M. -/
def IsPi1Haken (M : Type*) [TopologicalSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ TopManifold.IsTopologicalManifold 3 M ∧
    Nonempty (TopManifold.Orientation 3 M) ∧ IsIrreducible M ∧
    ∃ S : Set M, IsPi1Haken.IsWitness S

end Manifold3
