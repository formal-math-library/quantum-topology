/-
The first shear of the change of scale of the `B`-smoothing in a picture chart.
-/
import Canon.Lemmas.Skein.BigonPictureScaleProfile

/-!
# The first shear of the `B`-smoothing

In a picture chart of the box, with the coordinates `(ξ, θ, ζ)`, the standard `B`-smoothing of a
crossing is the pair of curves `|ζ| = smoothAbs ξ` in the plane `θ = 0`.  The shear
`ζ ↦ ζ (1 + scaleCut ζ * depthCut θ * (scaleRatio u m ξ - 1))` along `ζ` maps it onto the
`B`-smoothing `|ζ| = u m(ξ / u)` with a round profile `m` at a scale `u ≤ 1`.  This file contains
the field `Skein.Bigon.turnScale u m` of this shear with the hypotheses of the shears of a
picture chart (`Skein.Bigon.exists_isMoveOf_chartShear`, `Skein.Bigon.IsExactPictureOn.chartShear`)
and the image of the standard `B`-smoothing (`Skein.Bigon.image_turnScale`).
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

variable {u : ℝ} {m : ℝ → ℝ}

/-- The field of the first shear of the `B`-smoothing, along `ζ`. -/
def turnScale (u : ℝ) (m : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.2.2 * scaleCut q.2.2 * depthCut q.2.1 * (scaleRatio u m q.1 - 1)

/-- The field of the first shear of the `B`-smoothing is smooth. -/
theorem contDiff_turnScale (hm : IsRoundAbs m) : ContDiff ℝ ∞ (turnScale u m) := by
  have h22 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have h21 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  exact ((h22.mul (contDiff_scaleCut.comp h22)).mul (contDiff_depthCut.comp h21)).mul
    (((contDiff_scaleRatio hm).comp contDiff_fst).sub contDiff_const)

/-- The field of the first shear of the `B`-smoothing vanishes outside the box `|ξ|, |ζ| ≤ 5/2`,
`|θ| ≤ 5` of the chart. -/
theorem turnScale_support (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) (q : ℝ × ℝ × ℝ)
    (hq : turnScale u m q ≠ 0) : |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ 5 ∧ |q.2.2| ≤ 5 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    refine hq ?_
    have h2 : 2 ≤ q.1 * q.1 := by
      rw [← abs_mul_abs_self]
      nlinarith [not_le.1 h]
    rw [turnScale, scaleRatio_of_two_le hm hu h2, sub_self, mul_zero]
  · by_contra h
    refine hq ?_
    rw [turnScale, depthCut_of_le_abs (not_le.1 h).le, mul_zero, zero_mul]
  · by_contra h
    refine hq ?_
    rw [turnScale, scaleCut_of_le_abs (by linarith [not_le.1 h]), mul_zero, zero_mul, zero_mul]

/-- The differential of a function of space in a direction, from its derivative along the
line in this direction. -/
private theorem fderiv_apply_of_hasDerivAt {F : ℝ × ℝ × ℝ → ℝ} {q e : ℝ × ℝ × ℝ} {d : ℝ}
    (hF : DifferentiableAt ℝ F q) (h : HasDerivAt (fun t : ℝ => F (q + t • e)) d 0) :
    fderiv ℝ F q e = d := by
  rw [← hF.lineDeriv_eq_fderiv]
  exact h.deriv

/-- The field of the first shear of the `B`-smoothing has derivative greater than `-1` along
`ζ`: the shear is increasing on the lines along the box. -/
theorem fderiv_turnScale_gt (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) (q : ℝ × ℝ × ℝ) :
    -1 < fderiv ℝ (turnScale u m) q (0, 0, 1) := by
  have hd : HasDerivAt (fun t : ℝ => turnScale u m (q + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
      ((1 * scaleCut q.2.2 + q.2.2 * deriv scaleCut q.2.2) * depthCut q.2.1 *
        (scaleRatio u m q.1 - 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => q.2.2 + t) 1 0 := (hasDerivAt_id 0).const_add q.2.2
    have h2 : HasDerivAt (fun t : ℝ => scaleCut (q.2.2 + t)) (deriv scaleCut q.2.2) 0 := by
      have := (contDiff_scaleCut.differentiable (by simp)
        (q.2.2 + 0)).hasDerivAt.comp_const_add q.2.2 0
      rwa [add_zero] at this
    have h3 := ((h1.mul h2).mul_const (depthCut q.2.1)).mul_const (scaleRatio u m q.1 - 1)
    simp only [add_zero] at h3
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [turnScale]
  rw [fderiv_apply_of_hasDerivAt
    ((contDiff_turnScale hm).differentiable (by simp) q) hd]
  have hA : 1 * scaleCut q.2.2 + q.2.2 * deriv scaleCut q.2.2 ≤ 1 := by
    linarith [scaleCut_le_one q.2.2, mul_deriv_scaleCut_nonpos q.2.2]
  have hc0 := depthCut_nonneg q.2.1
  have hc1 := depthCut_le_one q.2.1
  have hρ0 : -1 < scaleRatio u m q.1 - 1 := by linarith [scaleRatio_pos hm hu.1 q.1]
  have hρ1 : scaleRatio u m q.1 - 1 ≤ 0 := by linarith [scaleRatio_le_one hm hu q.1]
  generalize 1 * scaleCut q.2.2 + q.2.2 * deriv scaleCut q.2.2 = A at hA
  generalize depthCut q.2.1 = c at hc0 hc1
  generalize scaleRatio u m q.1 - 1 = ρ at hρ0 hρ1
  have hAc : A * c ≤ 1 := by
    by_cases hA0 : 0 ≤ A
    · nlinarith
    · nlinarith
  by_cases h0 : 0 ≤ A * c
  · nlinarith
  · nlinarith

/-- The field of the first shear of the `B`-smoothing does not depend on the depth near the
plane `θ = 0`. -/
theorem fderiv_turnScale_depth (hm : IsRoundAbs m) {q : ℝ × ℝ × ℝ} (hq : q.2.1 = 0) :
    fderiv ℝ (turnScale u m) q (0, 1, 0) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => turnScale u m (q + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ))))
      (q.2.2 * scaleCut q.2.2 * deriv depthCut q.2.1 * (scaleRatio u m q.1 - 1)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => depthCut (q.2.1 + t)) (deriv depthCut q.2.1) 0 := by
      have := (contDiff_depthCut.differentiable (by simp)
        (q.2.1 + 0)).hasDerivAt.comp_const_add q.2.1 0
      rwa [add_zero] at this
    have h3 := (h2.const_mul (q.2.2 * scaleCut q.2.2)).mul_const (scaleRatio u m q.1 - 1)
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [turnScale]
  rw [fderiv_apply_of_hasDerivAt
    ((contDiff_turnScale hm).differentiable (by simp) q) hd, hq,
    deriv_depthCut_of_abs_lt (by simp), mul_zero, zero_mul]

/-- On the standard `B`-smoothing the first shear multiplies `ζ` by the ratio of the profiles. -/
private theorem add_turnScale_smul (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ turnCore smoothAbs 1 fun _ => 0) :
    q + turnScale u m q • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      (q.1, 0, q.2.2 * scaleRatio u m q.1) := by
  obtain ⟨h1, h2⟩ := hq
  simp only [div_one, one_mul] at h1
  have h2' : q.2.1 = 0 := h2
  have key : scaleCut q.2.2 * (scaleRatio u m q.1 - 1) = scaleRatio u m q.1 - 1 := by
    by_cases h : 2 ≤ q.1 * q.1
    · rw [scaleRatio_of_two_le hm hu h, sub_self, mul_zero]
    · rw [scaleCut_of_abs_le (by rw [h1]; exact (smoothAbs_lt_of_mul_self_lt (not_le.1 h)).le),
        one_mul]
  have hV : turnScale u m q = q.2.2 * (scaleRatio u m q.1 - 1) := by
    rw [turnScale, h2', depthCut_of_abs_le (by simp), mul_one, mul_assoc, key]
  rw [hV]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp [h2']
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    ring

/-- **The first shear of the `B`-smoothing.**  It maps the standard `B`-smoothing at the scale
`1` onto the `B`-smoothing with the round profile `m` at the scale `u`, at depth `0`. -/
theorem image_turnScale (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) :
    (fun q : ℝ × ℝ × ℝ => q + turnScale u m q • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ''
      turnCore smoothAbs 1 (fun _ => 0) = turnCore m u fun _ => 0 := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have e := add_turnScale_smul hm hu hq
    simp only [e]
    refine ⟨?_, rfl⟩
    have h1 : |q.2.2| = smoothAbs q.1 := by simpa using hq.1
    change |q.2.2 * scaleRatio u m q.1| = u * m (q.1 / u)
    rw [abs_mul, abs_of_pos (scaleRatio_pos hm hu.1 q.1), h1, mul_comm,
      scaleRatio_mul_smoothAbs]
  · rintro ⟨h1, h2⟩
    have h2' : y.2.1 = 0 := h2
    have hr := scaleRatio_pos hm hu.1 y.1
    have hq : (y.1, (0 : ℝ), y.2.2 / scaleRatio u m y.1) ∈ turnCore smoothAbs 1 fun _ => 0 := by
      refine ⟨?_, rfl⟩
      change |y.2.2 / scaleRatio u m y.1| = 1 * smoothAbs (y.1 / 1)
      rw [abs_div, abs_of_pos hr, h1, ← scaleRatio_mul_smoothAbs, div_one, one_mul,
        mul_div_cancel_left₀ _ hr.ne']
    refine ⟨_, hq, ?_⟩
    simp only [add_turnScale_smul hm hu hq]
    refine Prod.ext rfl (Prod.ext h2'.symm ?_)
    change y.2.2 / scaleRatio u m y.1 * scaleRatio u m y.1 = y.2.2
    exact div_mul_cancel₀ _ hr.ne'

end Skein.Bigon
