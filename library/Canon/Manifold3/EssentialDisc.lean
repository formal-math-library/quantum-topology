/-
Properly embedded and essential discs in a 3-manifold with boundary.
-/
import Canon.Surface.Curve
import Canon.TopManifold.Boundary

/-!
# Properly embedded discs and essential discs

Let `X` be a topological space, thought of as a compact `3`-manifold with boundary: in the
applications `X` is a subspace of a larger space, for instance the exterior of a knot or a
handlebody of a Heegaard splitting.  Its boundary is the intrinsic one,
`TopManifold.boundary 3 X`, the set of the points that have a chart onto an open subset of the
closed half-space sending them to the bounding plane; for the exterior of a knot it is the
boundary torus of the tubular neighbourhood of the knot.  Everything is stated in the topological
category.

## Main definitions

* `Manifold3.IsProperDisc D`: `D` is a disc properly embedded in `X`, that is, an embedded
  closed disc that meets the boundary of `X` exactly in its boundary circle.
* `Manifold3.IsEssentialDisc D`: `D` is a properly embedded disc whose boundary circle bounds no
  disc in the boundary of `X`.
-/

open Topology

namespace Manifold3

variable {X : Type*} [TopologicalSpace X]

/-- `D` is a disc properly embedded in the 3-manifold with boundary `X`: `D` is the image of a
topological embedding of the closed unit disc of `ℂ`, and the points of the disc that are sent
into the boundary of `X` are exactly the points of the unit circle, so that `D ∩ ∂X` is the
boundary circle of `D`.

See more: hass-lagarias-pippenger-complexity p.9
Convention: the boundary of `X` is its boundary as a topological 3-manifold, `TopManifold.boundary 3 X`, and `X` may be any topological space; the disc is a topological embedding, with no piecewise linear or local flatness condition. -/
def IsProperDisc (D : Set X) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → X,
    IsEmbedding f ∧ Set.range f = D ∧
      f ⁻¹' TopManifold.boundary 3 X = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}

/-- `D` is an essential disc of the 3-manifold with boundary `X`: a properly embedded disc whose
boundary circle `D ∩ ∂X`, seen in the boundary `∂X` with its subspace topology, does not bound a
disc in `∂X`, that is, is not the boundary circle of any closed disc embedded in `∂X`.

See more: hass-lagarias-pippenger-complexity p.9
Convention: `∂D` is the part `D ∩ ∂X` of the disc on the boundary of `X`; it bounds a disc in `∂X` when a topological embedding of the closed unit disc into `∂X` maps the unit circle onto it (`Surface.BoundsDisk`); as for `Manifold3.IsProperDisc`, `X` may be any topological space. -/
def IsEssentialDisc (D : Set X) : Prop :=
  IsProperDisc D ∧
    ¬ Surface.BoundsDisk (X := ↥(TopManifold.boundary 3 X)) (Subtype.val ⁻¹' D)

end Manifold3
