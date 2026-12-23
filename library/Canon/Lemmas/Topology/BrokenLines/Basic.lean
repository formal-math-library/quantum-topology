/-
Lines in a pseudometric space which run between rest points.
-/
import Mathlib.Logic.Relation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of lines between rest points

Flow lines of a gradient on a space that is not compact run between rest points, and the value of
the functional falls.  A sequence of them need not converge: parts of the lines may move away in
time.  These are the words for it in a pseudometric space, whose distance may be zero for different
points on one orbit of a group.

## Main definitions

* `BrokenLines.RunsBetween w p p'`: the line `w` runs from `p` to `p'`.
* `BrokenLines.IsDescending P W h`: the lines in `W` run between points in `P` and the height `h`
  falls.
* `BrokenLines.IsStep P W p p'`: a line in `W` that moves runs from `p` to `p'`.
* `BrokenLines.SubconvergesTo γ W`: bounded translates of the lines `γ n` subconverge to lines in
  `W`.
-/

open Filter Topology

namespace BrokenLines

variable {X : Type*} [PseudoMetricSpace X]

/-- The line `w` runs from the point `p` to the point `p'`. -/
def RunsBetween (w : ℝ → X) (p p' : X) : Prop :=
  Tendsto w atBot (𝓝 p) ∧ Tendsto w atTop (𝓝 p')

/-- A line in `W` leaves the point `p` in `P` and tends to the point `p'` in `P`. -/
def IsStep (P : Set X) (W : Set (ℝ → X)) (p p' : X) : Prop :=
  p ∈ P ∧ p' ∈ P ∧ ∃ w ∈ W, RunsBetween w p p' ∧ ∃ t, dist (w t) p ≠ 0

/-- The lines in `W` run between the points in `P`, and the height falls along those that move. -/
structure IsDescending (P : Set X) (W : Set (ℝ → X)) (h : X → ℕ) : Prop where
  /-- The rest points are far from each other. -/
  exists_le_dist : ∃ r > 0, ∀ p ∈ P, ∀ p' ∈ P, dist p p' = 0 ∨ r ≤ dist p p'
  /-- The lines are continuous. -/
  continuous : ∀ w ∈ W, Continuous w
  /-- The lines run between rest points. -/
  exists_runsBetween : ∀ w ∈ W, ∃ p ∈ P, ∃ p' ∈ P, RunsBetween w p p'
  /-- The height falls. -/
  lt (p p' : X) : IsStep P W p p' → h p' < h p

/-- The translates of the lines `γ n` subconverge to lines in `W`, if their values at the time zero
are bounded. -/
def SubconvergesTo (γ : ℕ → ℝ → X) (W : Set (ℝ → X)) : Prop :=
  ∀ (χ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono χ →
    Bornology.IsBounded (Set.range fun n => γ (χ n) (τ n)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w ∈ W,
      TendstoLocallyUniformly (fun n t => γ (χ (φ n)) (τ (φ n) + t)) w atTop

end BrokenLines
