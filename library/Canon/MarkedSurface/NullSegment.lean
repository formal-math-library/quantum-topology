/-
Closed curves without singular discs and singular monogons.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Null segments

A curve diagram on a marked surface is an immersion of circles and intervals with simple transverse
crossings.  It is strongly positive when it has neither a singular disc, a closed component that
contracts, nor a singular monogon, a segment from a crossing back to the same crossing whose loop
contracts.  The diagrams here consist of one closed curve.

## Main definition

* `MarkedSurface.HasNoNullSegment α`: the closed curve `α` is a strongly positive diagram.  The
  helpers `MarkedSurface.IsTransverseLoop α` and `MarkedSurface.HasSingularMonogon α` state that it
  is a diagram, and that it has a singular monogon.
-/

open Topology

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X]

/-- The closed curve `α` on the surface `X` is a *diagram*: an immersion of the circle in the
interior of the surface whose only multiple points are simple transverse crossings.  So near each of
its times `s` it runs along the real axis of a planar chart, and near any other time `t` at which it
is at the same point it runs along the imaginary axis of this chart.  There is then at most one such
time `t`, as two strands along the same axis do not cross. -/
def IsTransverseLoop (α : C(AddCircle (1 : ℝ), X)) : Prop :=
  ∀ s, ∃ e : OpenPartialHomeomorph X ℂ,
    (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
      ∀ t ≠ s, α t = α s → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I

/-- The diagram of the closed curve `α` on the surface `X` has a *singular monogon*: a segment of
`α`, shorter than one turn, runs from a crossing of the diagram back to the same crossing, and the
closed curve `β` that goes round it once is null-homotopic in `X`. -/
def HasSingularMonogon (α : C(AddCircle (1 : ℝ), X)) : Prop :=
  ∃ s : ℝ, ∃ t ∈ Set.Ioo s (s + 1), IsCrossing ∅ (Set.range α) (α s) ∧
    ∃ β : C(AddCircle (1 : ℝ), X), β.Nullhomotopic ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, β u = α ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ))

/-- The closed curve `α` on the surface `X` is a diagram with **no null segment**, or *strongly
positive*: it is an immersed loop with simple transverse crossings only, it is no singular disc, so
that it is not null-homotopic in `X`, and it has no singular monogon.

See more: thurston-positive-basis-skein p.3
See more: thurston-positive-basis-skein p.2
Convention: as in the source `X` is taken without its marked points, which homotopies avoid; the diagram is one closed curve, parametrised by `ℝ/ℤ`; without a smooth structure, an immersion is a map injective near each point, and strands are transverse if they run along the axes of a topological chart. -/
def HasNoNullSegment (α : C(AddCircle (1 : ℝ), X)) : Prop :=
  IsTransverseLoop α ∧ ¬ α.Nullhomotopic ∧ ¬ HasSingularMonogon α

end MarkedSurface
