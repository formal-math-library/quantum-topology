/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.StraightTurn

/-!
# Reading the straightened strands of a picture at a wall

The straightened squeezed strand `Skein.Bigon.straightStrand θ ψ f b` of a picture at a wall of
the strip keeps the level of the squeezed strand.  This file reads its points in the
coordinates of the thickened strip: the level of the point over the depth `e` is the squeezed
level of the chart on the line of the strand (`Skein.Bigon.straightStrand_fst`); where the cut
is `1` at this level the point is the point, at this level, of the transversal of the end of
the strand (`Skein.Bigon.straightStrand_of_eq_one`); and each of the two legs of the
straightened squeezed turn of the chart is the straightened strand of its side
(`Skein.Bigon.stripChart_straightTurn_of_leg`).
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- The band of a strand of the picture `(ψ, f)` is the chart of the picture over the line
`x₁ = -1` (upper strand, `b = true`) or `x₁ = 1` of the strand. -/
theorem pictureStrand_eq_halfChart (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (b : Bool) (p : ℝ × ℝ) :
    pictureStrand ψ f b p = halfChart ψ f (cond b (upperStrandCurve p) (lowerStrandCurve p)) := by
  cases b <;> rfl

/-- **The level of a straightened strand.**  The level of the point over the depth `e` of the
straightened squeezed strand is the squeezed level of the chart at the depth `e` on the line of
the strand. -/
theorem straightStrand_fst (θ : ℝ → ℝ) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (bb : Bool) (e s : ℝ) : ((straightStrand θ ψ f bb (e, s)).1.1 : ℝ) =
      (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 := by
  rw [straightStrand, straightenPt_fst, pictureStrand_eq_halfChart, collarPt_halfChart_fst,
    collarChart_apply_zero]
  cases bb <;> rfl

/-- **A straightened strand where the cut is `1`.**  At a depth at whose squeezed level the cut
is `1`, the point of the straightened squeezed strand is the point, at this level, of the
transversal of the end of the strand. -/
theorem straightStrand_of_eq_one {θ : ℝ → ℝ} (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ)
    (f : ℝ → ℝ) (bb : Bool) (e s : ℝ)
    (hθ : θ ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3) = 1) :
    straightStrand θ ψ f bb (e, s) = stripPt ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3)
      (pictureEnd ψ f bb).1 (pictureEndHeight f bb s) := by
  have h1 := straightStrand_fst (fun _ => 0) ψ f bb e s
  rw [straightStrand, straightenPt_fst] at h1
  rw [straightStrand, straightenPt_of_eq_one _ _ (by rw [h1]; exact hθ), h1]

/-- **The legs of the straightened turn are the straightened strands.**  At a cap parameter
`q` of a leg (`1/2 ≤ q²`) on the side of the upper strand (`o = true`, `q < 0`) or of the lower
strand (`o = false`, `0 < q`), the straightened squeezed turn of the chart is the straightened
squeezed strand `o` of the picture at the depth `turnDepth ξ μ 1 q`, transversal by
transversal. -/
theorem stripChart_straightTurn_of_leg {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (θ : ℝ → ℝ)
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (ξ μ : ℝ) (o : Bool) {q s : ℝ}
    (hq : cond o 1 (-1) * q < 0) (h : 1 / 2 ≤ q ^ 2) :
    stripChart (stripMid ε) (straightTurn θ ψ f ξ μ (q, s)) =
      straightStrand θ ψ f o (turnDepth ξ μ 1 q, s) := by
  cases o
  · exact stripChart_straightTurn_of_pos hε hε3 θ ψ f ξ μ (p := (q, s))
      (by simpa using hq) h
  · exact stripChart_straightTurn_of_neg hε hε3 θ ψ f ξ μ (p := (q, s))
      (by simpa using hq) h

end Skein.Bigon
