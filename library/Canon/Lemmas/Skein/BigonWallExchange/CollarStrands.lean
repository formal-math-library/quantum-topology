/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonCollarBasic
import Canon.Lemmas.Skein.BigonCollarProfile
import Canon.Lemmas.Skein.BigonCollarReverse
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# The collar of a standard strand, in closed form

The collar at the time `1` of an arc of a germ of a tangle of the strip is, up to the distance
`3/4` from an end, given by the arc near this end alone: its parameter is changed, and the end
is slid out to the wall.  For a rectangle of a strand parametrisation which leaves its end along
a standard strand of a picture at a wall, this gives the collar in closed form, in the
coordinates of the strip, as long as the changed parameter stays on the strand.

## Main statements

* `Skein.Bigon.collarArc_one_fromEnd`: the collar at the time `1` of an arc, at the distance
  `τ ≤ 3/4` from an end.
* `Skein.KRel.IsStrandParam.collarArc_upper`, `Skein.KRel.IsStrandParam.collarArc_lower`: the
  collars of the two rectangles of a strand parametrisation along the strands.
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

/-! ### The collar of an arc near an end -/

/-- At the time `1`, up to the parameter `1/4`, the change of the parameter in the collar of
width `δ` is the step of the collar, scaled by `δ`. -/
theorem collarParam_time_one_of_le_quarter (δ : ℝ) {t : ℝ} (ht : t ≤ 1 / 4) :
    collarParam δ 1 t = δ * collarStep t := by
  rw [collarParam_of_half_le δ (by norm_num), collarCore_of_le ht,
    Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- **The collar of an arc near an end.**  At the distance `τ ≤ 3/4` from an end, the collar at
the time `1` of an arc `b` is the point of `b` at the changed distance `collarParam δ 1 τ` from
this end, slid towards the wall of the end by `collarShift τ`, in the strip squeezed onto its
middle third. -/
theorem collarArc_one_fromEnd (δ : ℝ) (b : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : Bool) {τ : ℝ}
    (hτ : τ ≤ 3 / 4) (s : ℝ) :
    collarArc δ 1 b (fromEnd e τ, s) =
      stripPt ((((b (fromEnd e (collarParam δ 1 τ), s)).1.1 : ℝ) -
          (1 - 2 * ((b (fromEnd e 0, 0)).1.1 : ℝ)) * collarShift τ + 1) / 3)
        (b (fromEnd e (collarParam δ 1 τ), s)).1.2 (b (fromEnd e (collarParam δ 1 τ), s)).2 := by
  have h1 : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hfar : collarShift (1 - τ) = 0 := collarShift_of_ge (by linarith)
  cases e
  · simp only [collarArc, stripPt, fromEnd_false, h1, hfar, squeeze]
    congr 3
    ring
  · simp only [collarArc, stripPt, fromEnd_true, h1, hfar, squeeze, collarParam_one_sub,
      sub_sub_cancel, sub_zero]
    congr 3
    ring

/-! ### The collars of the two rectangles of a strand parametrisation -/

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- **The upper strand of the collar, in closed form.**  Let the rectangle `ju` of a strand
parametrisation of the strip leave its end `eu` along the upper strand of the picture
`(ψ, f)`.  At the distance `τ ≤ 3/4` from this end, as long as the changed distance
`κ = collarParam δ 1 τ` has `μu κ ≤ 5/2`, the collar of width `δ` at the time `1` of the
clamped rectangle is the point of the strand over `x₀ = μu κ`, slid towards the wall by
`collarShift τ`, in the squeezed strip. -/
theorem _root_.Skein.KRel.IsStrandParam.collarArc_upper
    (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4))
    (hκ : μu * collarParam δ 1 τ ≤ 5 / 2) {s : ℝ} (hs' : |s| ≤ 1 / 2) :
    collarArc δ 1 (clampArc a ju) (fromEnd eu τ, s) =
      stripPt ((((ψ (halfPlanePt (μu * collarParam δ 1 τ) (-1))).1 : ℝ) -
          (1 - 2 * ((ψ (halfPlanePt 0 (-1))).1 : ℝ)) * collarShift τ + 1) / 3)
        (ψ (halfPlanePt (μu * collarParam δ 1 τ) (-1))).2
        (f (Real.smoothTransition (1 - μu * collarParam δ 1 τ) + s / 4)) := by
  have hμ : 0 < μu := lt_of_lt_of_le (by norm_num) hs.speed_upper
  have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδ 1 ⟨hτ.1, by linarith [hτ.2]⟩).1
  have hsI : s ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(abs_le.1 hs').1], by linarith [(abs_le.1 hs').2]⟩
  have e1 : clampArc a ju (fromEnd eu (collarParam δ 1 τ), s) =
      upperStrand ψ f (μu * collarParam δ 1 τ, s) := by
    rw [clampArc_of_abs_le a ju _ hs']
    exact hs.upper _ ⟨hκ0, (le_div_iff₀ hμ).2 (by linarith)⟩ s hsI
  have e0 : clampArc a ju (fromEnd eu 0, 0) = upperStrand ψ f (μu * 0, 0) := by
    rw [clampArc_zero]
    exact hs.upper 0 ⟨le_rfl, by positivity⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [collarArc_one_fromEnd δ _ eu hτ.2 s, e1, e0, upperStrand_apply, upperStrand_apply,
    mul_zero]

/-- **The lower strand of the collar, in closed form.**  Let the rectangle `jl` of a strand
parametrisation of the strip leave its end `el` along the lower strand of the picture
`(ψ, f)`.  At the distance `τ ≤ 3/4` from this end, as long as the changed distance
`κ = collarParam δ 1 τ` has `μl κ ≤ 5/2`, the collar of width `δ` at the time `1` of the
clamped rectangle is the point of the strand over `x₀ = μl κ`, slid towards the wall by
`collarShift τ`, in the squeezed strip. -/
theorem _root_.Skein.KRel.IsStrandParam.collarArc_lower
    (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4))
    (hκ : μl * collarParam δ 1 τ ≤ 5 / 2) {s : ℝ} (hs' : |s| ≤ 1 / 2) :
    collarArc δ 1 (clampArc a jl) (fromEnd el τ, s) =
      stripPt ((((ψ (halfPlanePt (μl * collarParam δ 1 τ) 1)).1 : ℝ) -
          (1 - 2 * ((ψ (halfPlanePt 0 1)).1 : ℝ)) * collarShift τ + 1) / 3)
        (ψ (halfPlanePt (μl * collarParam δ 1 τ) 1)).2 (f (s / 4)) := by
  have hμ : 0 < μl := lt_of_lt_of_le (by norm_num) hs.speed_lower
  have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδ 1 ⟨hτ.1, by linarith [hτ.2]⟩).1
  have hsI : s ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(abs_le.1 hs').1], by linarith [(abs_le.1 hs').2]⟩
  have e1 : clampArc a jl (fromEnd el (collarParam δ 1 τ), s) =
      lowerStrand ψ f (μl * collarParam δ 1 τ, s) := by
    rw [clampArc_of_abs_le a jl _ hs']
    exact hs.lower _ ⟨hκ0, (le_div_iff₀ hμ).2 (by linarith)⟩ s hsI
  have e0 : clampArc a jl (fromEnd el 0, 0) = lowerStrand ψ f (μl * 0, 0) := by
    rw [clampArc_zero]
    exact hs.lower 0 ⟨le_rfl, by positivity⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [collarArc_one_fromEnd δ _ el hτ.2 s, e1, e0, lowerStrand_apply, lowerStrand_apply,
    mul_zero]

end Skein.Bigon

end
