/-
The first shear of the `A`-smoothing of a crossing in a picture: the scale.
-/
import Canon.Lemmas.Skein.BigonPictureScaleProfile
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The scale of the `A`-smoothing

The standard `A`-smoothing of a crossing in a picture has the profile `Skein.smoothAbs` at the
scale `1`.  A shear across the box, `ξ ↦ ξ + Skein.Bigon.throughScale u m (ξ, θ, ζ)`, carries it
to the `A`-smoothing with a round profile `m` at the scale `u`: near the depth `0` it multiplies
`ξ` by the ratio `Skein.Bigon.scaleRatio u m ζ` of the two profiles.

## Main results

* `Skein.Bigon.throughScale`: the field of the shear.
* `Skein.Bigon.contDiff_throughScale`, `Skein.Bigon.throughScale_support`,
  `Skein.Bigon.fderiv_throughScale_gt`, `Skein.Bigon.fderiv_throughScale_depth`: it is smooth,
  vanishes off a box, its slope across is more than `-1`, and it does not depend on the depth
  near the depth `0`.
* `Skein.Bigon.image_throughScale`: the image of the standard `A`-smoothing.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

variable {u : ℝ} {m : ℝ → ℝ}

/-- The field of the first shear of the `A`-smoothing, along `ξ`. -/
def throughScale (u : ℝ) (m : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.1 * scaleCut q.1 * depthCut q.2.1 * (scaleRatio u m q.2.2 - 1)

/-- The field of the scale is smooth. -/
theorem contDiff_throughScale (u : ℝ) (hm : IsRoundAbs m) : ContDiff ℝ ∞ (throughScale u m) :=
  ((contDiff_fst.mul (contDiff_scaleCut.comp contDiff_fst)).mul
    (contDiff_depthCut.comp (contDiff_fst.comp contDiff_snd))).mul
    (((contDiff_scaleRatio hm).comp (contDiff_snd.comp contDiff_snd)).sub contDiff_const)

/-- The field of the scale vanishes off a box. -/
theorem throughScale_support (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) (q : ℝ × ℝ × ℝ)
    (hq : throughScale u m q ≠ 0) : |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ 5 ∧ |q.2.2| ≤ 5 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact hq (by rw [throughScale, scaleCut_of_le_abs (by linarith)]; ring)
  · by_contra h
    exact hq (by rw [throughScale, depthCut_of_le_abs (by linarith)]; ring)
  · by_contra h
    have h2 : 2 ≤ q.2.2 * q.2.2 := by
      rw [← abs_mul_abs_self]
      nlinarith
    exact hq (by rw [throughScale, scaleRatio_of_two_le hm hu h2]; ring)

/-- The differential of a function of space in a direction is the derivative along the line. -/
private theorem fderiv_eq_deriv_line {V : ℝ × ℝ × ℝ → ℝ} (hV : Differentiable ℝ V)
    (q e : ℝ × ℝ × ℝ) : fderiv ℝ V q e = deriv (fun t : ℝ => V (q + t • e)) 0 := by
  rw [← (hV q).lineDeriv_eq_fderiv]
  rfl

/-- The identity cut off across has slope at most `1`. -/
private theorem deriv_mul_scaleCut_le_one (x : ℝ) : deriv (fun y => y * scaleCut y) x ≤ 1 := by
  have h := (hasDerivAt_id' x).fun_mul (contDiff_scaleCut.differentiable (by simp) x).hasDerivAt
  rw [h.deriv]
  have h1 := scaleCut_le_one x
  have h2 := mul_deriv_scaleCut_nonpos x
  linarith

/-- The slope across of the field of the scale is more than `-1`: the shear is increasing. -/
theorem fderiv_throughScale_gt (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) (q : ℝ × ℝ × ℝ) :
    -1 < fderiv ℝ (throughScale u m) q (1, 0, 0) := by
  rw [fderiv_eq_deriv_line ((contDiff_throughScale u hm).differentiable (by simp))]
  have h : (fun t : ℝ => throughScale u m (q + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) = fun t =>
      (fun y => y * scaleCut y) (q.1 + t) * (depthCut q.2.1 * (scaleRatio u m q.2.2 - 1)) := by
    funext t
    simp only [throughScale, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  have h0 : HasDerivAt (fun y : ℝ => y * scaleCut y)
      (deriv (fun y : ℝ => y * scaleCut y) (q.1 + 0)) (q.1 + 0) :=
    ((differentiable_id.fun_mul (contDiff_scaleCut.differentiable (by simp))) _).hasDerivAt
  rw [h, ((h0.comp_const_add q.1 0).mul_const _).deriv, add_zero]
  have h1 := deriv_mul_scaleCut_le_one q.1
  have h2 := depthCut_nonneg q.2.1
  have h3 := depthCut_le_one q.2.1
  have h4 := scaleRatio_pos hm hu.1 q.2.2
  have h5 := scaleRatio_le_one hm hu q.2.2
  have h6 : -1 < depthCut q.2.1 * (scaleRatio u m q.2.2 - 1) := by nlinarith
  have h7 : depthCut q.2.1 * (scaleRatio u m q.2.2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
  nlinarith

/-- Near the depth `0` the field of the scale does not depend on the depth. -/
theorem fderiv_throughScale_depth (u : ℝ) (hm : IsRoundAbs m) {q : ℝ × ℝ × ℝ} (hq : q.2.1 = 0) :
    fderiv ℝ (throughScale u m) q (0, 1, 0) = 0 := by
  rw [fderiv_eq_deriv_line ((contDiff_throughScale u hm).differentiable (by simp))]
  have h : (fun t : ℝ => throughScale u m (q + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))) = fun t =>
      depthCut (q.2.1 + t) * (q.1 * scaleCut q.1 * (scaleRatio u m q.2.2 - 1)) := by
    funext t
    simp only [throughScale, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  have h0 : HasDerivAt depthCut (deriv depthCut (q.2.1 + 0)) (q.2.1 + 0) :=
    ((contDiff_depthCut.differentiable (by simp)) _).hasDerivAt
  rw [h, ((h0.comp_const_add q.2.1 0).mul_const _).deriv, add_zero, hq,
    deriv_depthCut_of_abs_lt (by simp), zero_mul]

/-- On the standard `A`-smoothing the shear of the scale multiplies `ξ` by the ratio of the
profiles. -/
theorem add_throughScale_smul (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) {q : ℝ × ℝ × ℝ}
    (h1 : |q.1| = smoothAbs q.2.2) (h2 : q.2.1 = 0) :
    q + throughScale u m q • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      (q.1 * scaleRatio u m q.2.2, 0, q.2.2) := by
  have hV : throughScale u m q = q.1 * (scaleRatio u m q.2.2 - 1) := by
    rw [throughScale, h2, depthCut_of_abs_le (by simp)]
    rcases le_or_gt 2 (q.2.2 * q.2.2) with h | h
    · rw [scaleRatio_of_two_le hm hu h]
      ring
    · rw [scaleCut_of_abs_le (h1 ▸ (smoothAbs_lt_of_mul_self_lt h).le)]
      ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, hV]
    ring
  · simp [h2]
  · simp

/-- The shear of the scale carries the standard `A`-smoothing onto the `A`-smoothing with the
round profile `m` at the scale `u`, in the plane of depth `0`. -/
theorem image_throughScale (hm : IsRoundAbs m) (hu : u ∈ Ioc (0 : ℝ) 1) :
    (fun q : ℝ × ℝ × ℝ => q + throughScale u m q • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ''
      throughCore smoothAbs 1 (fun _ => 0) = throughCore m u fun _ => 0 := by
  ext y
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have h1 : |q.1| = smoothAbs q.2.2 := by simpa using hq1
    change q + throughScale u m q • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ _
    rw [add_throughScale_smul hm hu h1 hq2]
    refine ⟨?_, rfl⟩
    change |q.1 * scaleRatio u m q.2.2| = u * m (q.2.2 / u)
    rw [abs_mul, abs_of_pos (scaleRatio_pos hm hu.1 _), h1, mul_comm, scaleRatio_mul_smoothAbs]
  · rintro ⟨hy1, hy2⟩
    have hy1' : |y.1| = u * m (y.2.2 / u) := hy1
    have hy2' : y.2.1 = 0 := hy2
    have hpos := scaleRatio_pos hm hu.1 y.2.2
    have h1 : |y.1 / scaleRatio u m y.2.2| = smoothAbs y.2.2 := by
      rw [abs_div, abs_of_pos hpos, hy1', ← scaleRatio_mul_smoothAbs,
        mul_div_cancel_left₀ _ hpos.ne']
    refine ⟨(y.1 / scaleRatio u m y.2.2, 0, y.2.2), ⟨by simpa using h1, rfl⟩, ?_⟩
    change (y.1 / scaleRatio u m y.2.2, (0 : ℝ), y.2.2) +
      throughScale u m (y.1 / scaleRatio u m y.2.2, (0 : ℝ), y.2.2) •
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = y
    rw [add_throughScale_smul hm hu h1 rfl]
    refine Prod.ext ?_ (Prod.ext hy2'.symm rfl)
    exact div_mul_cancel₀ _ hpos.ne'

end Skein.Bigon
