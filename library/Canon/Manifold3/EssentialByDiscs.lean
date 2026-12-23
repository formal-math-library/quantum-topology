/-
Essential surfaces, with incompressibility and boundary-incompressibility tested on discs.
-/
import Canon.Manifold3.EssentialSurface

/-!
# Essential surfaces tested on discs

A properly embedded surface `S` of a 3-manifold `M` is essential when the boundary of a regular
neighbourhood of `S`, a surface that covers `S` twice, is incompressible and
boundary-incompressible: it has no compressing disc, no component that is a sphere, a projective
plane or a disc that can be pushed into `∂M`, and no boundary compressing disc.  For a two-sided
`S` that surface is two parallel copies of `S`; for a one-sided `S` it is two-sided.

`Manifold3.IsEssentialSurface` tests a two-sided surface on itself and a one-sided one on some
such double, has the same loop condition, excludes no component, and puts its boundary condition
on paths, while the one here is on embedded discs.

## Main definitions

* `Manifold3.IsDiscBoundaryIncompressible S`: `S` has no boundary compressing disc.
* `Manifold3.IsEssentialByDiscs S`: `S` is essential in this sense.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The closed upper half of the unit circle, in the closed unit disc. -/
def upperArc : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}

/-- The closed lower half of the unit circle, in the closed unit disc. -/
def lowerArc : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0}

/-- The subset `S` of `M`, a properly embedded surface of a 3-manifold, is
**boundary-incompressible**, tested on discs: there is no embedded disc `E` of `M` whose boundary
is the union of two arcs `α` and `β` with the same end points, such that `E ∩ S = α`,
`E ∩ ∂M = β`, and `α` does not cut off a disc from `S`. The arc `α` cuts off a disc from `S` when
some disc embedded in `S` has for boundary `α` and an arc lying in `∂M`.

See more: fkp-guts-surfaces-colored p.46
See more: standard textbooks
Convention: discs are topological embeddings of the closed unit disc, with `α` and `β` the images of the upper and lower halves of the unit circle; the boundary of `S` is its part on `∂M`; a disc cutting off is allowed to have more points on `∂M`. -/
def IsDiscBoundaryIncompressible (S : Set M) : Prop :=
  ∀ e : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding e →
    e ⁻¹' S = upperArc → e ⁻¹' TopManifold.boundary 3 M = lowerArc →
      ∃ d : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding d ∧ Set.range d ⊆ S ∧
        d '' upperArc = e '' upperArc ∧ d '' lowerArc ⊆ TopManifold.boundary 3 M

/-- The subset `S` of the 3-manifold `M` is an **essential surface, tested on discs**: it is
properly embedded and not empty, it has a regular neighbourhood, and the boundary `D` of every
regular neighbourhood of `S` is incompressible and boundary-incompressible.  The same condition is
put on two-sided and on one-sided surfaces.  Incompressible is the standard notion
`Manifold3.IsIncompressible`: no embedded disc of `M` meets `D` exactly in its boundary circle
unless that circle bounds a disc in `D`, and no component of `D` is a sphere, a projective plane or
a disc that can be pushed into the boundary of `M`; boundary-incompressible is
`Manifold3.IsDiscBoundaryIncompressible`.  A regular neighbourhood is an interval bundle over `S`
with tame frontier, as in `Manifold3.IsTubularBoundary`.

See more: fkp-guts-surfaces-colored p.7; fkp-guts-surfaces-colored p.46
Convention: incompressible excludes sphere, projective plane and boundary-parallel disc components, so no sphere is essential; regular neighbourhoods are interval bundles with properly embedded frontier, one must exist and all are tested; `M` need not be orientable; `∅` is not essential. -/
def IsEssentialByDiscs (S : Set M) : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧ IsProperlyEmbeddedSurface S ∧ S.Nonempty ∧
    (∃ D : Set M, IsTubularBoundary S D ∧ IsProperlyEmbeddedSurface D) ∧
    ∀ D : Set M, IsTubularBoundary S D → IsProperlyEmbeddedSurface D →
      IsIncompressible D ∧ IsDiscBoundaryIncompressible D

end Manifold3
