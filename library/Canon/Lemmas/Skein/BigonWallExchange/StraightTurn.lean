/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.LevelCut

/-!
# The straightened turn of the chart of an exchange, read in the strip

The straightened squeezed turn `Skein.Bigon.straightTurn θ ψ f ξ μ` of the chart of a picture
at a wall of the strip is given in the three coordinates of the thickened strip.  This file
reads it through the wall chart of the strip which is the identity over the middle levels
(`Skein.Bigon.stripChart`): it is the squeezed turn, straightened at its level
(`Skein.Bigon.stripChart_straightTurn`); on its two legs it is, transversal by transversal,
the straightened squeezed strand of the picture at the depth of the turn
(`Skein.Bigon.stripChart_straightTurn_of_neg`, `Skein.Bigon.stripChart_straightTurn_of_pos`);
and where the cut is `1` it is ruled between the transversals of the two ends of the picture
(`Skein.Bigon.stripChart_straightTurn_of_eq_one`).
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {ε : ℝ}

/-- The level of a point of the squeezed chart, as a point of the strip. -/
theorem collarPt_halfChart_fst (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) : ((collarPt (halfChart ψ f z)).1.1 : ℝ) = collarChart ψ f z 0 := by
  have hm := collarChart_apply_zero_mem ψ f z
  have h1 : collarPt (halfChart ψ f z) =
      stripPt (collarChart ψ f z 0) (collarChart ψ f z 1) (collarChart ψ f z 2) := by
    rw [← stripChart_collarChart (ε := 1 / 3) (by norm_num) le_rfl,
      stripChart_stripMid_of_mem (by norm_num) ⟨hm.1, by linarith [hm.2]⟩]
  rw [h1]
  simp [stripPt, projIcc_of_mem zero_le_one
    (⟨by linarith [hm.1], by linarith [hm.2]⟩ : collarChart ψ f z 0 ∈ Icc (0 : ℝ) 1)]

/-- **The straightened turn through the wall chart.**  The straightened squeezed turn of the
chart, read through the wall chart of the strip which is the identity over the middle levels,
is the squeezed turn moved at its level towards the point which divides the segment between the
transversals of the two ends in the ratio of its coordinate between the two lines. -/
theorem stripChart_straightTurn (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (θ : ℝ → ℝ)
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (ξ μ : ℝ) (p : ℝ × ℝ) :
    stripChart (stripMid ε) (straightTurn θ ψ f ξ μ p) =
      straightenPt θ
        ((1 - (1 + capCoord p.1) / 2) * (ψ (halfPlanePt 0 (-1))).2 +
          (1 + capCoord p.1) / 2 * (ψ (halfPlanePt 0 1)).2)
        ((1 - (1 + capCoord p.1) / 2) * f (1 + p.2 / 4) + (1 + capCoord p.1) / 2 * f (p.2 / 4))
        (collarPt (halfChart ψ f (chartTurn ξ μ 1 p))) := by
  have hm := collarChart_apply_zero_mem ψ f (chartTurn ξ μ 1 p)
  have h0 : straightTurn θ ψ f ξ μ p 0 = collarChart ψ f (chartTurn ξ μ 1 p) 0 := rfl
  have hpt : collarPt (halfChart ψ f (chartTurn ξ μ 1 p)) =
      stripPt (collarChart ψ f (chartTurn ξ μ 1 p) 0) (collarChart ψ f (chartTurn ξ μ 1 p) 1)
        (collarChart ψ f (chartTurn ξ μ 1 p) 2) := by
    rw [← stripChart_collarChart hε hε3,
      stripChart_stripMid_of_mem hε ⟨by linarith [hm.1], by linarith [hm.2]⟩]
  rw [stripChart_stripMid_of_mem hε (by rw [h0]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩),
    straightenPt, collarPt_halfChart_fst]
  rw [hpt]
  rfl

/-- **The upper leg of the straightened turn is the straightened upper strand.**  At a cap
parameter `q < 0` of the upper leg (`1/2 ≤ q²`) the straightened squeezed turn is the
straightened squeezed upper strand of the picture at the depth `turnDepth ξ μ 1 q`, transversal
by transversal. -/
theorem stripChart_straightTurn_of_neg (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (θ : ℝ → ℝ)
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (ξ μ : ℝ) {p : ℝ × ℝ}
    (hp : p.1 < 0) (h : 1 / 2 ≤ p.1 ^ 2) :
    stripChart (stripMid ε) (straightTurn θ ψ f ξ μ p) =
      straightStrand θ ψ f true (turnDepth ξ μ 1 p.1, p.2) := by
  rw [stripChart_straightTurn hε hε3, capCoord_eq_neg_one hp h,
    chartTurn_eq_upperStrandCurve ξ μ 1 hp h]
  simp [straightStrand, pictureEnd, pictureEndHeight, pictureStrand, upperStrand]

/-- **The lower leg of the straightened turn is the straightened lower strand.**  At a cap
parameter `q > 0` of the lower leg (`1/2 ≤ q²`) the straightened squeezed turn is the
straightened squeezed lower strand of the picture at the depth `turnDepth ξ μ 1 q`, transversal
by transversal. -/
theorem stripChart_straightTurn_of_pos (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (θ : ℝ → ℝ)
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (ξ μ : ℝ) {p : ℝ × ℝ}
    (hp : 0 < p.1) (h : 1 / 2 ≤ p.1 ^ 2) :
    stripChart (stripMid ε) (straightTurn θ ψ f ξ μ p) =
      straightStrand θ ψ f false (turnDepth ξ μ 1 p.1, p.2) := by
  rw [stripChart_straightTurn hε hε3, capCoord_eq_one hp h,
    chartTurn_eq_lowerStrandCurve ξ μ 1 hp h]
  simp [straightStrand, pictureEnd, pictureEndHeight, pictureStrand, lowerStrand]

/-- **The straightened turn where the cut is `1`.**  At a point of the turn at whose level the
cut is `1`, the straightened squeezed turn is the point, at this level, which divides the
segment between the transversals of the two ends in the ratio of the coordinate of the point
between the two lines of the strands. -/
theorem stripChart_straightTurn_of_eq_one (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) {θ : ℝ → ℝ}
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (ξ μ : ℝ) {p : ℝ × ℝ}
    (hθ : θ (collarChart ψ f (chartTurn ξ μ 1 p) 0) = 1) :
    stripChart (stripMid ε) (straightTurn θ ψ f ξ μ p) =
      stripPt (collarChart ψ f (chartTurn ξ μ 1 p) 0)
        ((1 - (1 + capCoord p.1) / 2) * (ψ (halfPlanePt 0 (-1))).2 +
          (1 + capCoord p.1) / 2 * (ψ (halfPlanePt 0 1)).2)
        ((1 - (1 + capCoord p.1) / 2) * f (1 + p.2 / 4) +
          (1 + capCoord p.1) / 2 * f (p.2 / 4)) := by
  rw [stripChart_straightTurn hε hε3, straightenPt_of_eq_one _ _ (by
    rw [collarPt_halfChart_fst]; exact hθ), collarPt_halfChart_fst]

end Skein.Bigon
