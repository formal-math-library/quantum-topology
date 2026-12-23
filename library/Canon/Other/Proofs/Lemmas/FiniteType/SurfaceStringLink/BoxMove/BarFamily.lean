import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Data

/-!
# Bars of box moves and their motions

A box is thinned to its bar, the segment through the middles of its slots. Up to isotopy the move
depends only on the chart near the bar. A motion of a bar with data `d` is a smooth family of
charts along a moving tangle, with the middle of each slot running vertically along its component.
Between two times at which no component meets the bar away from the slots the moves are isotopic,
and a meeting is an event that costs a heavier move.

## Main definitions

* `Canon.SlabTangle.barShrink`: the squeeze of space towards the bar;
* `Canon.SlabTangle.BarFamily`: a motion of a bar along a moving tangle;
* `Canon.SlabTangle.BarFamily.meetings`: the meetings of the bar with the components away from
  the slots, and `Canon.SlabTangle.BarFamily.IsTransverse` for such a meeting.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- The point at `x` of the bar. -/
def barPoint (x : ℝ) : V := !₂[x, 0, 1 / 2]

/-- The squeeze towards the bar by the factor `δ`, which keeps the vertical lines over the bar. -/
def barShrink (δ : ℝ) (x : V) : V := !₂[x 0, δ * x 1, 1 / 2 + δ * (x 2 - 1 / 2)]

/-- The block about the bar with room `ε`. -/
def barBlock (N : ℕ) (ε : ℝ) : Set V :=
  {x | x 0 ∈ Icc (-ε) (N + 2 + 1 + ε) ∧ |x 1| ≤ ε ∧ |x 2 - 1 / 2| ≤ ε}

/-- A motion of a bar with data `d` along a moving tangle. -/
structure BarFamily (d : MoveData n h N) where
  /-- The tangle at each time. -/
  tangle : ℝ → SlabTangle n h
  /-- The chart at each time. -/
  chart : ℝ → V → V
  /-- The parameter on its component of the middle of each slot. -/
  root : Fin (N + 2) → ℝ → ℝ
  smooth_tangle : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (tangle q.1).toFun i q.2
  vertical : ∃ δ > (0 : ℝ), ∀ s i t, t < δ ∨ 1 - δ < t →
    (tangle s).toFun i t = !₂[(i : ℝ) + 1, 0, t]
  smooth_chart : ContDiff ℝ ∞ fun q : ℝ × V => chart q.1 q.2
  smooth_root : ∀ p, ContDiff ℝ ∞ (root p)
  isPositiveEmbedding : ∀ s, Skein.IsPositiveEmbedding (standardOrientation 3) (chart s)
  mem_slab : ∀ s, ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), chart s (barPoint x) 2 ∈ Ioo (0 : ℝ) 1
  root_mem : ∀ p s, root p s ∈ Ioo (0 : ℝ) 1
  root_eq : ∀ p s, (tangle s).component (d.colour p) (root p s) = chart s (barPoint ((p : ℕ) + 1))
  /-- Near its middle each slot lies on its component. -/
  straight : ∃ ε > (0 : ℝ), ∀ p s z, |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
    (tangle s).component (d.colour p) t = chart s !₂[((p : ℕ) : ℝ) + 1, 0, z]

namespace BarFamily

variable {d : MoveData n h N} (F : BarFamily d)

/-- The meetings of the bar with the components away from the middles of the slots: the time,
the place on the bar, the component and its parameter. -/
def meetings : Set (ℝ × ℝ × (Fin n ⊕ Fin h) × ℝ) :=
  {q | q.2.1 ∈ Icc (0 : ℝ) (N + 2 + 1) ∧ q.2.2.2 ∈ Icc (0 : ℝ) 1 ∧
    (∀ p : Fin (N + 2), q.2.1 ≠ (p : ℕ) + 1) ∧
    F.chart q.1 (barPoint q.2.1) = (F.tangle q.1).component q.2.2.1 q.2.2.2}

/-- A meeting is transverse when the bar, moving, crosses the component with full rank. -/
def IsTransverse (q : ℝ × ℝ × (Fin n ⊕ Fin h) × ℝ) : Prop :=
  Function.Injective (fderiv ℝ
    (fun r : ℝ × ℝ × ℝ =>
      F.chart r.1 (barPoint r.2.1) - (F.tangle r.1).component q.2.2.1 r.2.2)
    (q.1, q.2.1, q.2.2.2))

end BarFamily

end Canon.SlabTangle
