/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcPlan
import Canon.Lemmas.Skein.SmoothAbsSlope

/-!
# The strip of a smoothing turns its corner in one quadrant

The core of the strip `Skein.KauffmanSphere.smoothingStrip v v'` of a smoothing enters the box
against the direction `v` and leaves it along the direction `v'`.  Since the slope of the rounded absolute value is at most `1`
(`Skein.abs_deriv_smoothAbs_le`), its velocity stays in the closed quadrant spanned by `-v` and
`v'` all the way: `Skein.KCF.smoothingStrip_vel_quadrant`.  In coordinates, the core of the arc
from the southern to the eastern arm never runs west or south, and so on.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- **The velocity of the core of the strip of a smoothing** is `a v + b v'` with `a ≤ 0 ≤ b`
and `a < b`, where `v` is the direction of the arm through which the strip enters and `v'` the
direction of the arm through which it leaves. -/
theorem smoothingStrip_vel_quadrant (v v' : ℝ × ℝ) (T : ℝ) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ a < b ∧
      deriv (fun τ => smoothingStrip v v' (τ, 0) 0) T = a * v.1 + b * v'.1 ∧
      deriv (fun τ => smoothingStrip v v' (τ, 0) 1) T = a * v.2 + b * v'.2 := by
  have hD := (hasDerivAt_turnStep T).2
  have hs := abs_le.1 (abs_deriv_smoothAbs_le (T + turnStep T / 4))
  refine ⟨(1 + deriv turnStep T / 4) / 2 * (deriv smoothAbs (T + turnStep T / 4) - 1),
    (1 + deriv turnStep T / 4) / 2 * (deriv smoothAbs (T + turnStep T / 4) + 1), ?_, ?_, ?_, ?_,
    ?_⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hs.2])
  · exact mul_nonneg (by positivity) (by linarith [hs.1])
  · nlinarith
  all_goals
    simp only [deriv_smoothingStrip_core, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end Skein.KCF
