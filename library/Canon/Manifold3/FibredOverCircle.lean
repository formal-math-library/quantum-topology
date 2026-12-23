/-
3-manifolds fibred over the circle.
-/
import Canon.TopManifold.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# 3-manifolds fibred over the circle

A 3-manifold is fibred over the circle when it is the total space of a locally trivial bundle
over the circle whose fibre is a compact connected surface, possibly with boundary.  A closed
manifold has closed fibres.

## Main definition

* `Manifold3.IsFibredOverCircle N`: the space `N` is such a total space.

`Manifold3.FibersOverCircle` says of a class in `H¹` that some fibration induces it; its fibres
are orientable and may be disconnected.
-/

open Bundle

universe u

namespace Manifold3

/-- The space `N` is **fibred over the circle**: some continuous map `f : N → S¹` is a locally
trivial bundle whose fibre is a compact connected surface `F`, possibly with boundary, orientable
or not.  Thus every point of the circle has an open neighbourhood over which `f` is the projection
from the product of the neighbourhood with `F`.

See more: afw-3-manifold-groups p.49; afw-3-manifold-groups p.73
Convention: a surface bundle is locally trivial in the topological category; its fibre is a compact surface with or without boundary, as for a compact 3-manifold, orientable or not, and connected, as is usual for "fibred". -/
def IsFibredOverCircle (N : Type u) [TopologicalSpace N] : Prop :=
  ∃ (f : C(N, Circle)) (F : Type u) (_ : TopologicalSpace F),
    CompactSpace F ∧ TopManifold.IsTopologicalManifold 2 F ∧ ConnectedSpace F ∧
      ∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet

end Manifold3
