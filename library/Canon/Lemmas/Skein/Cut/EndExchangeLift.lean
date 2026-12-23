/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapPictures

/-!
# The lifts of a height exchange in normal form

Let a surface be cut along a wall, and let the stated tangles `T` and `T'` be the two members of
a height exchange in normal form (`Skein.StatedTangle.IsWallEndExchange`): in a chart of the
wall, both are two straight strands through the wall, and the strand which is the higher one on
the wall is not the same for `T` and for `T'`.  In the cut surface the chart has two halves `ψp`
and `ψm`, charts at the boundary.  A lift of `T` consists, in the half-box of `ψp`, of two
strands ending on the boundary with their ends in negative order (`Skein.endStrandsNeg`) and, in
the half-box of `ψm`, of two standard strands (`Skein.endStrands`); for a lift of `T'` the two
half-boxes change their roles.

This file records this configuration as a predicate on stated tangles of an oriented surface
with boundary; the cut itself does not occur in it.

## Main definitions

* `Skein.IsEndExchangeLift o ψp ψm f E X Y`: the stated tangles `X μ ν` and `Y μ ν` are lifts of
  the two members of a height exchange in normal form, in the charts `ψp`, `ψm` at the boundary
  and with the change of heights `f`, the states `μ`, `ν` being those of the higher and of the
  lower of the two wall ends and `E` the states of the other ends.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The stated tangles `X μ ν` and `Y μ ν`, for the states `μ`, `ν`, are *lifts of the two
members of a height exchange in normal form*, in the charts `ψp` and `ψm` at the boundary, whose
standard half-discs are disjoint, and with the change of heights `f`:

* every `X μ ν` is, in the half-box of `ψp`, the pair of mirrored strands, whose higher end
  stands over the boundary point `(0, 1)`, and in the half-box of `ψm` the pair of standard
  strands, whose higher end stands over the boundary point `(0, -1)`;
* every `Y μ ν` is the pair of standard strands in the half-box of `ψp` and the pair of mirrored
  strands in the half-box of `ψm`;
* all these tangles coincide outside the two half-boxes;
* the state of `X μ ν` and of `Y μ ν` is `E`, which has no end in the two half-boxes, with the
  state `μ` on the two higher ends and the state `ν` on the two lower ends, one of each in each
  half-box;
* no boundary point of `X μ ν` outside the half-box of `ψp`, over the boundary component of
  this chart, has its height between those of the two ends in this half-box; likewise for
  `Y μ ν` and `ψm`. -/
structure IsEndExchangeLift (o : Manifold.Orientation (𝓡∂ 2) S)
    (ψp ψm : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (E : ℤˣ → Set (S × ℝ))
    (X Y : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S) : Prop where
  /-- The first chart is a chart at the boundary. -/
  isOrientedHalfDisc_pos : IsOrientedHalfDisc o ψp
  /-- The second chart is a chart at the boundary. -/
  isOrientedHalfDisc_neg : IsOrientedHalfDisc o ψm
  /-- The heights are changed by a smooth increasing function. -/
  isHeightChange : IsHeightChange f
  /-- The standard half-discs of the two charts are disjoint. -/
  ne : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψp x ≠ ψm y
  /-- The first tangles are the mirrored strands in the half-box of the first chart. -/
  inter_pos : ∀ μ ν, (X μ ν).1.1 ∩ Prod.map ψp f '' standardHalfBall =
    Prod.map ψp f '' (endStrandsNeg ∩ standardHalfBall)
  /-- The first tangles are the standard strands in the half-box of the second chart. -/
  inter_neg : ∀ μ ν, (X μ ν).1.1 ∩ Prod.map ψm f '' standardHalfBall =
    Prod.map ψm f '' (endStrands ∩ standardHalfBall)
  /-- The other tangles are the standard strands in the half-box of the first chart. -/
  inter_pos' : ∀ μ ν, (Y μ ν).1.1 ∩ Prod.map ψp f '' standardHalfBall =
    Prod.map ψp f '' (endStrands ∩ standardHalfBall)
  /-- The other tangles are the mirrored strands in the half-box of the second chart. -/
  inter_neg' : ∀ μ ν, (Y μ ν).1.1 ∩ Prod.map ψm f '' standardHalfBall =
    Prod.map ψm f '' (endStrandsNeg ∩ standardHalfBall)
  /-- The tangles coincide outside the two half-boxes. -/
  diff_eq : ∀ μ ν μ' ν',
    (X μ ν).1.1 \ (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) =
      (Y μ' ν').1.1 \ (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall)
  /-- The other ends do not lie in the two half-boxes. -/
  disjoint : ∀ l, Disjoint (E l)
    (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall)
  /-- The states of the first tangles. -/
  snd_eq : ∀ μ ν, (X μ ν).1.2 =
    addEnds (addEnds E (Prod.map ψm f '' upperEnd) (Prod.map ψm f '' lowerEnd) μ ν)
      (Prod.map ψp f '' turnEndUpper 1) (Prod.map ψp f '' turnEndLower 1) μ ν
  /-- The states of the other tangles. -/
  snd_eq' : ∀ μ ν, (Y μ ν).1.2 =
    addEnds (addEnds E (Prod.map ψp f '' upperEnd) (Prod.map ψp f '' lowerEnd) μ ν)
      (Prod.map ψm f '' turnEndUpper 1) (Prod.map ψm f '' turnEndLower 1) μ ν
  /-- The two ends of the first tangles in the half-box of the first chart are consecutive. -/
  noEndBetween_pos : ∀ μ ν,
    NoEndBetween (𝓡∂ 2) ((X μ ν).1.1 \ Prod.map ψp f '' standardHalfBall) (ψp 0)
      (Prod.map ψp f '' turnEndLower 1) (Prod.map ψp f '' turnEndUpper 1)
  /-- The two ends of the other tangles in the half-box of the second chart are consecutive. -/
  noEndBetween_neg : ∀ μ ν,
    NoEndBetween (𝓡∂ 2) ((Y μ ν).1.1 \ Prod.map ψm f '' standardHalfBall) (ψm 0)
      (Prod.map ψm f '' turnEndLower 1) (Prod.map ψm f '' turnEndUpper 1)

end Skein
