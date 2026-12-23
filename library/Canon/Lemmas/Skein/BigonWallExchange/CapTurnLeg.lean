/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.StraightTurnImplant

/-!
# The level along the turn of an exchange of the strip

The band of the cap of an exchange of states, moved to the wall of its chart `ψ`, runs over the
plan curve `p ↦ (turnDepth ξ μ 1 p, capCoord p)` of the chart (`Skein.KRel.turnPlan`), read
through a reparametrisation `ρ` of the window.  This file studies the level of the strip along
it: the function `x ↦ (chartLevel ψ (turnPlan ξ μ (ρ x)) + 1) / 3`, the level after the squeeze
of the strip into its middle third.

On the two legs of the turn the coordinate `capCoord` is stationary, so the level changes only
with the depth, and the depth increases with `|p|`.  Near the wall of the chart the level
varies with the depth in a fixed direction, away from the wall of the strip at which the chart
lies.  So the level is strictly monotone along each leg, in opposite directions on the two
legs.

## Main statements

* `Skein.Bigon.contDiff_turnLevel`: the level along the turn is smooth.
* `Skein.Bigon.deriv_turnLevel_pos`: the sign of its derivative where `capCoord` is stationary,
  at a depth at which the level of the chart is monotone in the depth.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-- The level along the turn `chartTurn ξ μ 1` of a chart of the strip at a wall, read through
a smooth reparametrisation and squeezed into the middle third of the strip, is smooth. -/
theorem contDiff_turnLevel (hψ : IsOrientedHalfDisc orientation ψ) {ξ μ : ℝ} (hξ : 0 < ξ)
    (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ fun x => (chartLevel ψ (turnDepth ξ μ 1 (ρ x), capCoord (ρ x)) + 1) / 3 := by
  have h1 : ContDiff ℝ ∞ fun x => chartLevel ψ (turnPlan ξ μ (ρ x)) :=
    (contDiffOn_chartLevel hψ).comp_contDiff ((contDiff_turnPlan ξ μ).comp hρ)
      fun x => turnPlan_fst_pos hξ hξ' hμ hμ' (ρ x)
  exact (h1.add contDiff_const).div_const 3

/-- The derivative of the level along the turn `chartTurn ξ μ 1` of a chart of the strip at a
wall, at a point of a leg: where the coordinate `capCoord` is stationary, at a depth at most
`ρ₀` up to which the level of the chart moves away from the wall of the strip as the depth
grows, the level along the turn moves away from that wall as the parameter of the turn moves
away from `0`. -/
theorem deriv_turnLevel_pos (hψ : IsOrientedHalfDisc orientation ψ) {ξ μ : ℝ} (hξ : 0 < ξ)
    (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {ρ₀ : ℝ}
    (hCH1 : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) ζ (1, 0))
    {x : ℝ} (hc : deriv capCoord (ρ x) = 0) (hd : turnDepth ξ μ 1 (ρ x) ≤ ρ₀)
    (hρx : deriv ρ x ≠ 0) :
    0 < (1 - 2 * ((ψ 0).1 : ℝ)) * (ρ x * deriv ρ x) *
      deriv (fun x => (chartLevel ψ (turnDepth ξ μ 1 (ρ x), capCoord (ρ x)) + 1) / 3) x := by
  -- the point of the plan under `x` lies in the part of the chart where the level is monotone
  have hpos : 0 < (turnPlan ξ μ (ρ x)).1 := turnPlan_fst_pos hξ hξ' hμ hμ' (ρ x)
  have hmem : turnPlan ξ μ (ρ x) ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨hpos, hd⟩, abs_le.1 (abs_turnPlan_snd_le ξ μ (ρ x))⟩
  have hL := hCH1 _ hmem
  -- the parameter is not `0`, and the depth increases with its absolute value
  have hρ0 : ρ x ≠ 0 := by
    intro h0
    rw [h0, deriv_capCoord_zero] at hc
    norm_num at hc
  have hslope : 0 < turnSlope ξ μ 1 (ρ x) := turnSlope_pos ⟨zero_le_one, le_rfl⟩ hξ' hμ hμ' (ρ x)
  -- the derivative of the level along the turn
  have hU : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hLd : DifferentiableAt ℝ (chartLevel ψ) (turnPlan ξ μ (ρ x)) :=
    ((contDiffOn_chartLevel hψ).contDiffAt (hU.mem_nhds hpos)).differentiableAt (by simp)
  have hρd : HasDerivAt ρ (deriv ρ x) x :=
    (hρ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hplan : HasDerivAt (fun x => turnPlan ξ μ (ρ x))
      (deriv ρ x • ((ρ x * turnSlope ξ μ 1 (ρ x), deriv capCoord (ρ x)) : ℝ × ℝ)) x :=
    (hasDerivAt_turnPlan ξ μ (ρ x)).scomp x hρd
  have hvec : deriv ρ x • ((ρ x * turnSlope ξ μ 1 (ρ x), deriv capCoord (ρ x)) : ℝ × ℝ) =
      (deriv ρ x * (ρ x * turnSlope ξ μ 1 (ρ x))) • ((1, 0) : ℝ × ℝ) := by
    rw [hc]
    ext <;> simp
  have hcomp : HasDerivAt (fun x => chartLevel ψ (turnPlan ξ μ (ρ x)))
      (deriv ρ x * (ρ x * turnSlope ξ μ 1 (ρ x)) *
        fderiv ℝ (chartLevel ψ) (turnPlan ξ μ (ρ x)) (1, 0)) x := by
    have h := hLd.hasFDerivAt.comp_hasDerivAt x hplan
    rw [hvec, map_smul, smul_eq_mul] at h
    exact h
  have hder : HasDerivAt
      (fun x => (chartLevel ψ (turnDepth ξ μ 1 (ρ x), capCoord (ρ x)) + 1) / 3)
      (deriv ρ x * (ρ x * turnSlope ξ μ 1 (ρ x)) *
        fderiv ℝ (chartLevel ψ) (turnPlan ξ μ (ρ x)) (1, 0) / 3) x :=
    (hcomp.add_const 1).div_const 3
  rw [hder.deriv]
  have hsq : 0 < (ρ x * deriv ρ x) ^ 2 := by positivity
  have key : (1 - 2 * ((ψ 0).1 : ℝ)) * (ρ x * deriv ρ x) *
      (deriv ρ x * (ρ x * turnSlope ξ μ 1 (ρ x)) *
        fderiv ℝ (chartLevel ψ) (turnPlan ξ μ (ρ x)) (1, 0) / 3) =
      (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) (turnPlan ξ μ (ρ x)) (1, 0) *
        ((ρ x * deriv ρ x) ^ 2 * turnSlope ξ μ 1 (ρ x) / 3) := by
    ring
  rw [key]
  exact mul_pos hL (by positivity)

end Skein.Bigon
