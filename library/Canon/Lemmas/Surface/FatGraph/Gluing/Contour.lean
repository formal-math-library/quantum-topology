/-
Contour functions of plane trees on circles cut into marked arcs.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Contours

A permutation of a finite set and a length for each of its elements give circles, one for each
cycle, cut into arcs.  A contour on them is a height function with the slopes `1` and `-1` and
with a zero on every circle.  It folds each circle into a tree: two points are identified when
their heights are equal and no point of one of the arcs between them is lower.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Contour`, `Surface.Contour.Rel`, `Surface.Contour.IsPeak`.
-/

noncomputable section

namespace Surface

/-- The length of the first `n` arcs from the start of the arc of `d`. -/
def arcSum {D : Type} (π : Equiv.Perm D) (ℓ : D → ℝ) (d : D) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ℓ ((π ^ i) d)

/-- A height function on the circles of the cycles of `π`, where the arc of `d` has the length
`ℓ d`: it is read along the line which covers the circle from the start of the arc of `d`, has
the slopes `1` and `-1`, is not negative and has a zero on each circle. -/
structure Contour {D : Type} (π : Equiv.Perm D) (ℓ : D → ℝ) where
  /-- The height at a distance after the start of an arc. -/
  height : D → ℝ → ℝ
  /-- The next arc starts where an arc ends. -/
  height_shift : ∀ d t, height (π d) t = height d (t + ℓ d)
  /-- Heights are not negative. -/
  height_nonneg : ∀ d t, 0 ≤ height d t
  /-- Every circle has a zero. -/
  exists_height_eq_zero : ∀ d, ∃ t, height d t = 0
  /-- The finitely many points of an arc where the slope may change. -/
  breaks : D → Finset ℝ
  /-- Away from these points the slope is `1` or `-1`. -/
  slope : ∀ d a b, 0 ≤ a → a ≤ b → b ≤ ℓ d → (∀ c ∈ breaks d, c ≤ a ∨ b ≤ c) →
    height d b - height d a = b - a ∨ height d b - height d a = a - b

namespace Contour

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ}

/-- The point `q` follows the point `p` on its circle, at the same height, and no point between
them is lower. -/
def Step (c : Contour π ℓ) (p q : D × ℝ) : Prop :=
  ∃ n : ℕ, (π ^ n) p.1 = q.1 ∧ p.2 ≤ arcSum π ℓ p.1 n + q.2 ∧
    c.height q.1 q.2 = c.height p.1 p.2 ∧
    ∀ u, p.2 ≤ u → u ≤ arcSum π ℓ p.1 n + q.2 → c.height p.1 p.2 ≤ c.height p.1 u

/-- The two points are identified in the tree of the contour. -/
def Rel (c : Contour π ℓ) (p q : D × ℝ) : Prop :=
  c.Step p q ∨ c.Step q p

/-- The start of the arc of `d` is a local maximum: it becomes an end of the tree. -/
def IsPeak (c : Contour π ℓ) (d : D) : Prop :=
  IsLocalMax (c.height d) 0

end Contour

end Surface

end
