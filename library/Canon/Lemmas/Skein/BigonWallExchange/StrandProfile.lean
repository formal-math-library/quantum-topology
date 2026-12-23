/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.BigonWallExchange.ChartCoords
import Canon.Lemmas.Skein.BigonWallExchange.CollarStrands

/-!
# The profiles of the two strands of a collar

The collar at the time `1` of a rectangle of a strand parametrisation of the strip which leaves
its end along a standard strand of a picture `(ψ, f)` at a wall is, near this end, a curve with
vertical transversals (`Skein.KRel.IsStrandParam.collarArc_upper`,
`Skein.KRel.IsStrandParam.collarArc_lower`).  This file names its three profiles as functions of
the distance `τ` from the end: the level, the second coordinate and the heights of the
transversal, and proves what the straightening of the strand
(`Skein.Bigon.exists_straighten_end`) asks of them.

## Main definitions

* `Skein.Bigon.strandLevel ψ μ δ b τ`: the level of the collar of width `δ` of the line `x₁ = b`
  of the chart `ψ`, run through at the speed `μ`, at the distance `τ` from the end.
* `Skein.Bigon.strandSecond ψ μ δ b τ`: its second coordinate.
* `Skein.Bigon.upperHeight f μ δ`, `Skein.Bigon.lowerHeight f`: the heights of the transversals
  of the collars of the upper and of the lower strand.

## Main statements

* `Skein.KRel.IsStrandParam.collarArc_upper_eq`, `Skein.KRel.IsStrandParam.collarArc_lower_eq`:
  the collars of the two strands in terms of the profiles.
* `Skein.Bigon.contDiff_strandLevel`, `Skein.Bigon.contDiff_strandSecond`,
  `Skein.Bigon.contDiff_upperHeight`, `Skein.Bigon.contDiff_lowerHeight`: the profiles are
  smooth.
* `Skein.Bigon.strandLevel_mem_Ioo`: from the distance `1/16` on, the level is off the walls.
* `Skein.Bigon.strandSecond_of_le`, `Skein.Bigon.upperHeight_of_le`: up to the distance `1/8`
  the strand is its straight leg.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- The level of the collar of width `δ`, at the time `1`, of the line `x₁ = b` of the chart
`ψ` of the strip at a wall, run through from the wall at the speed `μ`, at the distance `τ` from
the end: the level of the point of the line at the depth `μ · collarParam δ 1 τ`, slid towards
the wall by `collarShift τ`, in the strip squeezed onto its middle third. -/
def strandLevel (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (μ δ b τ : ℝ) : ℝ :=
  (((ψ (halfPlanePt (μ * collarParam δ 1 τ) b)).1 : ℝ) -
    (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3

/-- The second coordinate of the collar of width `δ`, at the time `1`, of the line `x₁ = b` of
the chart `ψ`, run through at the speed `μ`, at the distance `τ` from the end. -/
def strandSecond (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (μ δ b τ : ℝ) : ℝ :=
  (ψ (halfPlanePt (μ * collarParam δ 1 τ) b)).2

/-- The heights of the transversals of the collar of the upper strand of a picture with the
change of heights `f`: at the distance `p.1` from the end, the height of the point `p.2` of the
transversal. -/
def upperHeight (f : ℝ → ℝ) (μ δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  f (Real.smoothTransition (1 - μ * collarParam δ 1 p.1) + p.2 / 4)

/-- The heights of the transversals of the collar of the lower strand of a picture with the
change of heights `f`. -/
def lowerHeight (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f (p.2 / 4)

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {μ δ b τ : ℝ}

/-! ### Smoothness -/

/-- The changed distance from the end, at the time `1`, is not negative. -/
theorem collarParam_time_one_nonneg (hδ : δ ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    0 ≤ collarParam δ 1 τ := by
  rw [collarParam_of_half_le δ (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]
  have h1 := collarStep_mem τ
  have h2 := collarCore_mem τ
  have h3 : 0 ≤ δ * collarStep τ := mul_nonneg hδ.1 h1.1
  have h4 : 0 ≤ (1 - δ) * collarCore τ := mul_nonneg (by linarith [hδ.2]) h2.1
  linarith

/-- The depth of a strand of a collar is a smooth function of the distance from the end. -/
theorem contDiff_mul_collarParam (μ δ : ℝ) :
    ContDiff ℝ ∞ fun τ : ℝ => μ * collarParam δ 1 τ := by
  have h : ContDiff ℝ ∞ fun τ : ℝ => collarParam δ 1 τ :=
    contDiff_collarParam.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  exact contDiff_const.mul h

/-- The level of a strand of a collar is a smooth function of the distance from the end. -/
theorem contDiff_strandLevel (hψ : IsOrientedHalfDisc orientation ψ) (hμ : 0 ≤ μ)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (b : ℝ) : ContDiff ℝ ∞ (strandLevel ψ μ δ b) := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => chartLevel ψ (μ * collarParam δ 1 τ, b) :=
    (contDiffOn_chartLevel_halfPlane hψ.1).comp_contDiff
      ((contDiff_mul_collarParam μ δ).prodMk contDiff_const)
      fun τ => mul_nonneg hμ (collarParam_time_one_nonneg hδ τ)
  exact (((h1.sub (contDiff_const.mul contDiff_collarShift)).add contDiff_const).div_const _ :)

/-- The second coordinate of a strand of a collar is a smooth function of the distance from the
end. -/
theorem contDiff_strandSecond (hψ : IsOrientedHalfDisc orientation ψ) (hμ : 0 ≤ μ)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (b : ℝ) : ContDiff ℝ ∞ (strandSecond ψ μ δ b) :=
  (contDiffOn_chartSecond_halfPlane hψ.1).comp_contDiff
    ((contDiff_mul_collarParam μ δ).prodMk contDiff_const)
    fun τ => mul_nonneg hμ (collarParam_time_one_nonneg hδ τ)

/-- The heights of the transversals of the collar of the upper strand are smooth. -/
theorem contDiff_upperHeight (hf : IsHeightChange f) (μ δ : ℝ) :
    ContDiff ℝ ∞ (upperHeight f μ δ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => μ * collarParam δ 1 p.1 :=
    (contDiff_mul_collarParam μ δ).comp contDiff_fst
  exact hf.1.comp ((Real.smoothTransition.contDiff.comp (contDiff_const.sub h1)).add
    (contDiff_snd.div_const _))

/-- The heights of the transversals of the collar of the lower strand are smooth. -/
theorem contDiff_lowerHeight (hf : IsHeightChange f) : ContDiff ℝ ∞ (lowerHeight f) :=
  hf.1.comp (contDiff_snd.div_const _)

/-- The heights of the transversal of the leg of a strand, `s ↦ f (h + s / 4)`, are smooth. -/
theorem contDiff_height_leg (hf : IsHeightChange f) (h : ℝ) :
    ContDiff ℝ ∞ fun s : ℝ => f (h + s / 4) :=
  hf.1.comp (contDiff_const.add (contDiff_id.div_const _))

/-- The transversal of the leg of a strand, `s ↦ f (h + s / 4)`, runs upwards. -/
theorem deriv_height_leg_pos (hf : IsHeightChange f) (h s : ℝ) :
    0 < deriv (fun s : ℝ => f (h + s / 4)) s := by
  have h1 : HasDerivAt (fun s : ℝ => h + s / 4) (1 / 4) s := by
    simpa using ((hasDerivAt_id s).div_const 4).const_add h
  have h2 : HasDerivAt (fun s : ℝ => f (h + s / 4)) (deriv f (h + s / 4) * (1 / 4)) s :=
    ((hf.1.differentiable (by simp)).differentiableAt.hasDerivAt).comp s h1
  rw [h2.deriv]
  exact mul_pos (hf.2 _) (by norm_num)

/-- The heights of the transversal of the leg of the lower strand, `s ↦ f (s / 4)`, are
smooth. -/
theorem contDiff_lowerLeg (hf : IsHeightChange f) : ContDiff ℝ ∞ fun s : ℝ => f (s / 4) :=
  hf.1.comp (contDiff_id.div_const _)

/-- The transversal of the leg of the lower strand, `s ↦ f (s / 4)`, runs upwards. -/
theorem deriv_lowerLeg_pos (hf : IsHeightChange f) (s : ℝ) :
    0 < deriv (fun s : ℝ => f (s / 4)) s := by
  have h := deriv_height_leg_pos hf 0 s
  simp only [zero_add] at h
  exact h

/-- The transversals of the collar of the upper strand run upwards. -/
theorem deriv_upperHeight_pos (hf : IsHeightChange f) (μ δ τ : ℝ) :
    0 < deriv (fun s : ℝ => upperHeight f μ δ (τ, s)) 0 :=
  deriv_height_leg_pos hf (Real.smoothTransition (1 - μ * collarParam δ 1 τ)) 0

/-- The transversals of the collar of the lower strand run upwards. -/
theorem deriv_lowerHeight_pos (hf : IsHeightChange f) (τ : ℝ) :
    0 < deriv (fun s : ℝ => lowerHeight f (τ, s)) 0 :=
  deriv_lowerLeg_pos hf 0

/-! ### The levels -/

/-- The level of a strand of a collar is a level of the strip. -/
theorem strandLevel_mem_Icc (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (μ δ b : ℝ)
    (hτ : 0 ≤ τ) : strandLevel ψ μ δ b τ ∈ Icc (0 : ℝ) 1 := by
  have h1 := (ψ (halfPlanePt (μ * collarParam δ 1 τ) b)).1.2
  have h2 := (ψ 0).1.2
  have h3 := collarShift_mem hτ
  rw [strandLevel]
  constructor
  · have : (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ ≤ 1 := by nlinarith [h2.1, h2.2, h3.1, h3.2]
    linarith [h1.1]
  · have : -1 ≤ (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ := by
      nlinarith [h2.1, h2.2, h3.1, h3.2]
    linarith [h1.2]

/-- From the distance `1/16` from the end on, the level of a strand of a collar is off the
walls. -/
theorem strandLevel_mem_Ioo (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (μ δ b : ℝ)
    (hτ : 1 / 16 ≤ τ) : strandLevel ψ μ δ b τ ∈ Ioo (0 : ℝ) 1 := by
  have h1 := (ψ (halfPlanePt (μ * collarParam δ 1 τ) b)).1.2
  have h2 := (ψ 0).1.2
  have h3 := collarShift_mem (t := τ) (by linarith)
  have h4 : collarShift τ ≤ 3 / 4 := by
    rcases le_or_gt τ (1 / 8) with h | h
    · rw [collarShift_of_le h]
      linarith
    · exact (collarShift_lt_half h).le.trans (by norm_num)
  rw [strandLevel]
  constructor
  · have : (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ ≤ 3 / 4 := by
      nlinarith [h2.1, h2.2, h3.1, h3.2]
    linarith [h1.1]
  · have : -(3 / 4) ≤ (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ := by
      nlinarith [h2.1, h2.2, h3.1, h3.2]
    linarith [h1.2]

/-- From the distance `1/4` from the end on, the strand of a collar is not slid: its level is
the level of the line in the squeezed strip. -/
theorem strandLevel_of_quarter_le (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (μ δ b : ℝ)
    (hτ : 1 / 4 ≤ τ) : strandLevel ψ μ δ b τ =
      (((ψ (halfPlanePt (μ * collarParam δ 1 τ) b)).1 : ℝ) + 1) / 3 := by
  rw [strandLevel, collarShift_of_ge hτ, mul_zero, sub_zero]

/-! ### The straight leg -/

/-- Up to the distance `1/8` from the end, the second coordinate of a strand of a collar is
that of the end. -/
theorem strandSecond_of_le (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (μ δ b : ℝ)
    (hτ : τ ≤ 1 / 8) : strandSecond ψ μ δ b τ = (ψ (halfPlanePt 0 b)).2 := by
  rw [strandSecond, collarParam_time_one_of_le δ hτ, mul_zero]

/-- Up to the distance `1/8` from the end, the transversals of the collar of the upper strand
are the transversal of the end. -/
theorem upperHeight_of_le (f : ℝ → ℝ) (μ δ : ℝ) (hτ : τ ≤ 1 / 8) (s : ℝ) :
    upperHeight f μ δ (τ, s) = f (1 + s / 4) := by
  rw [upperHeight, collarParam_time_one_of_le δ hτ, mul_zero, sub_zero,
    Real.smoothTransition.one_of_one_le le_rfl]

end Skein.Bigon

namespace Skein.KRel.IsStrandParam

open Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- **The upper strand of the collar, in terms of its profiles.**  At the distance `τ ≤ 3/4`
from the end `eu`, as long as the depth `μu · collarParam δ 1 τ` is at most `5/2`, the collar of
width `δ` of the clamped rectangle `ju` of a strand parametrisation is the point with the level
`strandLevel`, the second coordinate `strandSecond` and the height `upperHeight` of the line
`x₁ = -1` of the chart. -/
theorem collarArc_upper_eq (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) :
    ∀ τ ∈ Icc (0 : ℝ) (3 / 4), μu * collarParam δ 1 τ ≤ 5 / 2 → ∀ s : ℝ, |s| ≤ 1 / 2 →
      collarArc δ 1 (clampArc a ju) (fromEnd eu τ, s) =
        stripPt (strandLevel ψ μu δ (-1) τ) (strandSecond ψ μu δ (-1) τ)
          (upperHeight f μu δ (τ, s)) := by
  intro τ hτ hκ s hs'
  rw [hs.collarArc_upper hδ hτ hκ hs', fst_halfPlanePt_eq hs.chart (-1)]
  rfl

/-- **The lower strand of the collar, in terms of its profiles.**  At the distance `τ ≤ 3/4`
from the end `el`, as long as the depth `μl · collarParam δ 1 τ` is at most `5/2`, the collar of
width `δ` of the clamped rectangle `jl` of a strand parametrisation is the point with the level
`strandLevel`, the second coordinate `strandSecond` and the height `lowerHeight` of the line
`x₁ = 1` of the chart. -/
theorem collarArc_lower_eq (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) :
    ∀ τ ∈ Icc (0 : ℝ) (3 / 4), μl * collarParam δ 1 τ ≤ 5 / 2 → ∀ s : ℝ, |s| ≤ 1 / 2 →
      collarArc δ 1 (clampArc a jl) (fromEnd el τ, s) =
        stripPt (strandLevel ψ μl δ 1 τ) (strandSecond ψ μl δ 1 τ) (lowerHeight f (τ, s)) := by
  intro τ hτ hκ s hs'
  rw [hs.collarArc_lower hδ hτ hκ hs', fst_halfPlanePt_eq hs.chart 1]
  rfl

end Skein.KRel.IsStrandParam
