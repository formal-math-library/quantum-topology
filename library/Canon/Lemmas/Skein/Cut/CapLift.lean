/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapPictures

/-!
# The lifts of a cup move in normal form

Let a surface be cut along a wall, and let the stated tangles `T` and `T'` be the two members of
a cup move in normal form (`Skein.StatedTangle.IsWallCapMove`): in a chart of the wall, `T` is a
cap beside the wall and `T'` the cap pushed through it.  In the cut surface the chart has two
halves `ψp` and `ψm`, charts at the boundary.  A lift `X` of `T` is a cap in the half-box of
`ψm` and does not meet the half-box of `ψp`; the lifts `Y μ ν` of `T'` with the same states
elsewhere, and the states `μ`, `ν` on the two new wall ends, consist of a returning arc in the
half-box of `ψp` and of two strands ending on the boundary in the half-box of `ψm`.

This file records this configuration as a predicate on stated tangles of an oriented surface
with boundary; the cut itself does not occur in it.

## Main definitions

* `Skein.IsCapMoveLift o ψp ψm f ε X Y`: the stated tangle `X` and the stated tangles `Y μ ν`
  are lifts of the two members of a cup move in normal form of sign `ε`, in the charts `ψp`,
  `ψm` at the boundary and with the change of heights `f`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The stated tangle `X` and the stated tangles `Y μ ν`, for the states `μ`, `ν`, are *lifts
of the two members of a cup move in normal form* of sign `ε`, in the charts `ψp` and `ψm` at
the boundary, whose standard half-discs are disjoint, and with the change of heights `f`:

* `X` does not meet the half-box of `ψp` and is the standard cap in the half-box of `ψm`;
* every `Y μ ν` is, in the half-box of `ψp`, the returning arc of sign `ε`, which is a closed
  and open part of it, and in the half-box of `ψm` the half `x₀ ≤ 0` of the cap pushed through
  the wall, turned by a half turn: two strands ending on the boundary;
* `X` and `Y μ ν` coincide outside the two half-boxes;
* the state of `Y μ ν` is that of `X` with the state `μ` on the two higher new ends and the
  state `ν` on the two lower new ends, one of each in each half-box;
* no boundary point of `X` over the boundary components of the two charts has its height in
  `f '' [-1/4, 5/4]`, the heights of the new ends and what lies between them. -/
structure IsCapMoveLift (o : Manifold.Orientation (𝓡∂ 2) S) (ψp ψm : EuclideanHalfSpace 2 → S)
    (f : ℝ → ℝ) (ε : ℝ) (X : StatedSurfaceTangle (𝓡∂ 2) S)
    (Y : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S) : Prop where
  /-- The first chart is a chart at the boundary. -/
  isOrientedHalfDisc_pos : IsOrientedHalfDisc o ψp
  /-- The second chart is a chart at the boundary. -/
  isOrientedHalfDisc_neg : IsOrientedHalfDisc o ψm
  /-- The heights are changed by a smooth increasing function. -/
  isHeightChange : IsHeightChange f
  /-- The standard half-discs of the two charts are disjoint. -/
  ne : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψp x ≠ ψm y
  /-- The first tangle does not meet the half-box of the first chart. -/
  disjoint_pos : Disjoint (Prod.map ψp f '' standardHalfBall) X.1.1
  /-- The first tangle is the standard cap in the half-box of the second chart. -/
  inter_neg : X.1.1 ∩ Prod.map ψm f '' standardHalfBall =
    Prod.map ψm f '' (endCap ∩ standardHalfBall)
  /-- The other tangles are the returning arc in the half-box of the first chart. -/
  inter_pos' : ∀ μ ν, (Y μ ν).1.1 ∩ Prod.map ψp f '' standardHalfBall =
    Prod.map ψp f '' (turnBackArc ε ∩ standardHalfBall)
  /-- The returning arc is a closed and open part of the other tangles. -/
  isClosed_diff : ∀ μ ν, IsClosed ((Y μ ν).1.1 \ Prod.map ψp f '' standardHalfBall)
  /-- The other tangles are the turned half of the finger in the half-box of the second
  chart. -/
  inter_neg' : ∀ μ ν, (Y μ ν).1.1 ∩ Prod.map ψm f '' standardHalfBall =
    Prod.map ψm f '' ({p | ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCapFinger ε} ∩
      standardHalfBall)
  /-- The tangles coincide outside the two half-boxes. -/
  diff_eq : ∀ μ ν,
    X.1.1 \ (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) =
      (Y μ ν).1.1 \ (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall)
  /-- The states of the other tangles. -/
  snd_eq : ∀ μ ν, (Y μ ν).1.2 = addEnds X.1.2
    (Prod.map ψp f '' turnEndUpper ε ∪ Prod.map ψm f '' turnEndUpper (-ε))
    (Prod.map ψp f '' turnEndLower ε ∪ Prod.map ψm f '' turnEndLower (-ε)) μ ν
  /-- The heights of the first tangle over the boundary components of the two charts. -/
  notMem_heights : ∀ p ∈ X.1.1, p.1 ∈ (𝓡∂ 2).boundary S →
    (connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψp 0) ∨
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψm 0)) →
    p.2 ∉ f '' Icc (-1 / 4) (5 / 4)

end Skein
