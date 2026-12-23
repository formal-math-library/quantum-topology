/-
Heights and graphs of the standard pictures of a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinStructure.CrossingWindow.Chart

/-!
# Profiles of a hyperbolic crossing

In coordinates `(x, θ, h)` the two strands of a hyperbolic crossing at parameter `g` are
`x = ± θ` at the heights `0` and `g`, and its smoothing of radius `r` is the pair of graphs
`x = ± √(θ² + r²)` at height `0`.  Both are moved, inside `|θ| ≤ 3` only, to the standard pictures
of a crossing and of its oriented smoothing, by profiles which depend smoothly on `g` or `r` and
on the stage `u` of the move.

## Main definitions

* `SkeinsOnBranes.Hyperbolic.raised`: the heights of the strands during the move.
* `SkeinsOnBranes.Hyperbolic.rounded`: the graph of the smoothing during the move.

## Main results

* `SkeinsOnBranes.Hyperbolic.raised_zero_zero_ne`: the strands stay apart.
* `SkeinsOnBranes.Hyperbolic.rounded_pos`: the two graphs stay apart.
* `SkeinsOnBranes.Hyperbolic.contDiffAt_rounded_zero`: the graph is smooth up to radius `0` at
  the end of the move, where it is the standard one.
-/

open Skein SkeinStructure.CrossingWindow
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

/-- A cut-off which is `1` for `θ² ≤ 8` and `0` for `9 ≤ θ²`. -/
def cutoff (θ : ℝ) : ℝ :=
  Real.smoothTransition (9 - θ * θ)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))

/-- The cut-off is `1` near the crossing. -/
theorem cutoff_eq_one {θ : ℝ} (h : θ * θ ≤ 8) : cutoff θ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off vanishes away from the crossing. -/
theorem cutoff_eq_zero {θ : ℝ} (h : 3 ≤ |θ|) : cutoff θ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self θ, abs_nonneg θ])

/-- The height of the strand `w` of the crossing at parameter `g`. -/
def level (g : ℝ) (w : Fin 2) : ℝ :=
  ![0, g] w

/-- The height of the strand `w` at the stage `u` of the move to the picture with sign `ζ`. -/
def raised (ζ g u : ℝ) (w : Fin 2) (θ : ℝ) : ℝ :=
  level g w + u * cutoff θ * (ζ * strandSign w * hill θ - level g w)

/-- The heights are smooth in all variables. -/
theorem contDiff_raised (ζ : ℝ) (w : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => raised ζ p.1 p.2.1 w p.2.2 := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => level p.1 w := by
    fin_cases w
    · exact contDiff_const
    · exact contDiff_fst
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  exact hl.add (((contDiff_fst.comp contDiff_snd).mul (contDiff_cutoff.comp hθ)).mul
    ((contDiff_const.mul (Skein.contDiff_hill.comp hθ)).sub hl))

/-- Nothing is moved at the stage `0`. -/
theorem raised_stage_zero (ζ g : ℝ) (w : Fin 2) (θ : ℝ) : raised ζ g 0 w θ = level g w := by
  simp [raised]

/-- Nothing is moved away from the crossing. -/
theorem raised_of_three_le (ζ g u : ℝ) (w : Fin 2) {θ : ℝ} (h : 3 ≤ |θ|) :
    raised ζ g u w θ = level g w := by
  simp [raised, cutoff_eq_zero h]

/-- At the end of the move, at parameter `0`, the heights are those of the standard picture. -/
theorem raised_zero_one (ζ : ℝ) (w : Fin 2) (θ : ℝ) :
    raised ζ 0 1 w θ = ζ * strandSign w * hill θ := by
  have hl : level 0 w = 0 := by fin_cases w <;> simp [level]
  rw [raised, hl, zero_add, sub_zero, one_mul]
  rcases le_or_gt |θ| 1 with h | h
  · rw [cutoff_eq_one (by nlinarith [abs_mul_abs_self θ, abs_nonneg θ]), one_mul]
  · rw [hill_of_one_le h.le, mul_zero, mul_zero]

/-- Above the crossing point the strands stay apart: if `ζ` is the sign of `-g`, the strand
`x = θ` is on the side `ζ` of the other. -/
theorem raised_zero_zero_ne {ζ g u : ℝ} (hζg : ζ * g < 0) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    raised ζ g u 0 0 ≠ raised ζ g u 1 0 := by
  have hc : cutoff 0 = 1 := cutoff_eq_one (by norm_num)
  intro h
  have h' : 2 * u * ζ = g * (1 - u) := by
    simp [raised, level, strandSign, hc, hill_zero] at h
    linarith
  have hζ : ζ ≠ 0 := fun h0 => by simp [h0] at hζg
  rcases hu.1.eq_or_lt with h0 | h0
  · subst h0
    rw [mul_zero, zero_mul, sub_zero, mul_one] at h'
    simp [← h'] at hζg
  · have h2 : 2 * u * (ζ * ζ) = ζ * g * (1 - u) := by linear_combination ζ * h'
    nlinarith [mul_pos h0 (mul_self_pos.2 hζ), mul_nonneg (neg_nonneg.2 hζg.le) (sub_nonneg.2 hu.2)]

/-- The graph of the smoothing of radius `r` at the stage `u` of the move. -/
def rounded (r u θ : ℝ) : ℝ :=
  (1 - u * cutoff θ) * Real.sqrt (θ * θ + r * r) + u * cutoff θ * smoothAbs θ

/-- The graph is smooth in the stage and the coordinate for a radius other than `0`. -/
theorem contDiff_rounded {r : ℝ} (hr : r ≠ 0) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => rounded r p.1 p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cutoff p.2 := contDiff_cutoff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sqrt (p.2 * p.2 + r * r) :=
    ((contDiff_snd.mul contDiff_snd).add contDiff_const).sqrt fun p =>
      (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 hr)).ne'
  exact ((contDiff_const.sub (contDiff_fst.mul hc)).mul hs).add
    ((contDiff_fst.mul hc).mul (Skein.contDiff_smoothAbs.comp contDiff_snd))

/-- Nothing is moved at the stage `0`. -/
theorem rounded_stage_zero (r θ : ℝ) : rounded r 0 θ = Real.sqrt (θ * θ + r * r) := by
  simp [rounded]

/-- Nothing is moved away from the crossing. -/
theorem rounded_of_three_le (r u : ℝ) {θ : ℝ} (h : 3 ≤ |θ|) :
    rounded r u θ = Real.sqrt (θ * θ + r * r) := by
  simp [rounded, cutoff_eq_zero h]

/-- The graph stays positive. -/
theorem rounded_pos {r u : ℝ} (hr : r ≠ 0) (hu : u ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    0 < rounded r u θ := by
  have hq : 0 < Real.sqrt (θ * θ + r * r) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 hr))
  have hc0 : 0 ≤ u * cutoff θ := mul_nonneg hu.1 (Real.smoothTransition.nonneg _)
  have hc1 : u * cutoff θ ≤ 1 :=
    mul_le_one₀ hu.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rcases hc1.eq_or_lt with h | h
  · simp [rounded, h, smoothAbs_pos]
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hq)
      (mul_nonneg hc0 (smoothAbs_pos θ).le)

/-- At the end of the move the graph of radius `0` is the standard one. -/
theorem rounded_zero_one (θ : ℝ) : rounded 0 1 θ = smoothAbs θ := by
  rw [rounded, one_mul, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
  rcases le_or_gt (θ * θ) 8 with h | h
  · simp [cutoff_eq_one h]
  · rw [smoothAbs_eq_abs (by linarith)]
    ring

/-- At the end of the move the graph is smooth in the radius and the coordinate up to the
radius `0`. -/
theorem contDiffAt_rounded_zero (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rounded p.1 1 p.2) (0, θ) := by
  rcases lt_or_ge (θ * θ) 8 with h | h
  · refine ((Skein.contDiff_smoothAbs.comp contDiff_snd).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ((continuous_snd (X := ℝ)).mul continuous_snd)
      continuous_const).mem_nhds (show ((0 : ℝ), θ).2 * ((0 : ℝ), θ).2 < 8 from h)] with p hp
    simp [rounded, cutoff_eq_one (le_of_lt hp)]
  · have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cutoff p.2) (0, θ) :=
      (contDiff_cutoff.comp contDiff_snd).contDiffAt
    have hq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (p.2 * p.2 + p.1 * p.1)) (0, θ) :=
      (((contDiff_snd.mul contDiff_snd).add (contDiff_fst.mul contDiff_fst)).contDiffAt).sqrt
        (show θ * θ + (0 : ℝ) * 0 ≠ 0 by linarith)
    exact ((contDiffAt_const.sub (contDiffAt_const.mul hc)).mul hq).add
      ((contDiffAt_const.mul hc).mul (Skein.contDiff_smoothAbs.comp contDiff_snd).contDiffAt)

end SkeinsOnBranes.Hyperbolic
