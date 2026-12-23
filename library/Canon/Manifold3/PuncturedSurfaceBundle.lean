/-
Bundles over the circle with a punctured surface as fibre.
-/
import Canon.TopManifold.Closed
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Punctured surface bundles over the circle

The interior of the mapping torus of a homeomorphism of a punctured surface is a locally trivial
bundle over the circle whose fibre is the surface.  These are the fibred cusped 3-manifolds, as
`Manifold3.IsFibredOverCircle` are the fibred closed ones.

## Main definition

* `Manifold3.IsPuncturedSurfaceBundle N`: the space `N` is such a total space.
-/

open Bundle

universe u

namespace Manifold3

/-- The space `N` is a **punctured surface bundle over the circle**: some continuous map
`f : N → S¹` is a locally trivial bundle whose fibre is a closed connected surface `F` without a
finite, nonempty set `P` of points.  Equivalently `N` is homeomorphic to the mapping torus of a
homeomorphism of a punctured surface.

See more: standard textbooks
Convention: the surface is orientable or not and the homeomorphism may permute the punctures; `N` is the open manifold, the interior of the compact mapping torus. -/
def IsPuncturedSurfaceBundle (N : Type u) [TopologicalSpace N] : Prop :=
  ∃ (f : C(N, Circle)) (F : Type u) (_ : TopologicalSpace F) (P : Finset F),
    TopManifold.IsClosedManifold 2 F ∧ ConnectedSpace F ∧ P.Nonempty ∧
      ∀ b : Circle, ∃ e : Trivialization ↥(↑P : Set F)ᶜ f, b ∈ e.baseSet

end Manifold3
