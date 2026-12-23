/-
The oval chart along the vertical lines.
-/
import Canon.Lemmas.Skein.TwoCentre.Charts
import Canon.Lemmas.Skein.TwoCentre.Radii

/-!
# The oval chart along the vertical lines

The radius `Skein.TwoCentre.vertRadius f d α` is the radius at which the curve of angle `α` of
the oval chart about two centres crosses the vertical line at the distance `d` from the
midpoint.  This file proves it in terms of the chart, and deduces that the radius decreases in
`d` with a negative derivative: so the vertical strips are bands of the chart whose radius
increases across the band with a positive derivative.

## Main statements

* `Skein.TwoCentre.sub_sq_le_vertRadius`: the radius is at least `f ^ 2 - d ^ 2`.
* `Skein.TwoCentre.contDiffAt_vertRadius`: the radius is smooth in the distance and the angle.
* `Skein.TwoCentre.re_ovalChart_vertRadius`: the point of the oval chart at the radius
  `vertRadius f d (2πs)` lies on the vertical line at the distance `d`.
* `Skein.TwoCentre.eq_vertRadius_of_abs_re_eq`: a point of the vertical line within the
  distance `f` from the midpoint has the radius `vertRadius f d α`.
* `Skein.TwoCentre.exists_hasDerivAt_vertRadius_neg`: the derivative in `d` is negative.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Skein.TwoCentre

open Skein.CircleBand

variable {f d α r : ℝ} {W : ℂ}

/-- A number whose principal square root has positive real part lies off the closed negative
real axis. -/
theorem mem_slitPlane_of_re_csqrt_pos {z : ℂ} (h : 0 < (csqrt z).re) : z ∈ Complex.slitPlane := by
  by_contra hz
  rw [Complex.mem_slitPlane_iff_arg, not_and_or, not_not, not_not] at hz
  rcases hz with hz | hz
  · have hz0 : z ≠ 0 := fun h0 => by
      rw [h0] at hz
      simp at hz
      exact Real.pi_ne_zero hz.symm
    rw [csqrt_eq_exp hz0, Complex.exp_re] at h
    have h1 : (Complex.log z / 2).im = Real.pi / 2 := by
      simp only [Complex.div_ofNat_im, Complex.log_im, hz]
    rw [h1, Real.cos_pi_div_two, mul_zero] at h
    exact lt_irrefl _ h
  · rw [hz] at h
    simp [csqrt] at h

/-- The radius of the first crossing with the vertical lines at the distance `d` is at least
`f ^ 2 - d ^ 2`, its value on the real axis. -/
theorem sub_sq_le_vertRadius (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0) :
    f ^ 2 - d ^ 2 ≤ vertRadius f d α := by
  have h1 : √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) ≤ d := by
    have h2 : √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) ≤ √(d ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f * Real.sin α)])
    rwa [Real.sqrt_sq hd.le] at h2
  have h3 := Real.sqrt_nonneg (d ^ 2 - f ^ 2 * Real.sin α ^ 2)
  have h4 : 0 < √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α := by nlinarith
  have h5 : 0 < f ^ 2 - d ^ 2 := by nlinarith
  have h6 : √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α ≤ 2 * d := by
    nlinarith [Real.neg_one_le_cos α]
  rw [vertRadius, le_div_iff₀ h4]
  calc (f ^ 2 - d ^ 2) * (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α)
      ≤ (f ^ 2 - d ^ 2) * (2 * d) := mul_le_mul_of_nonneg_left h6 h5.le
    _ = 2 * d * (f ^ 2 - d ^ 2) := by ring

/-- At the angles of the negative real axis the radius of the first crossing is
`f ^ 2 - d ^ 2`. -/
theorem vertRadius_of_cos_eq_neg_one (f : ℝ) (hd : 0 < d) (hα : Real.cos α = -1) :
    vertRadius f d α = f ^ 2 - d ^ 2 := by
  have hs : Real.sin α = 0 := by
    have h := Real.sin_sq_add_cos_sq α
    rw [hα] at h
    have h2 : Real.sin α ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  rw [vertRadius, hα, hs, show d ^ 2 - f ^ 2 * 0 ^ 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]
  field_simp
  ring

/-- The radius of the first crossing is a smooth function of the distance and the angle, at
the angles in the left half-plane at which the ray meets the vertical lines. -/
theorem contDiffAt_vertRadius (hd : 0 < d) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => vertRadius f p.1 p.2) (d, α) := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ Real.cos p.2 < 0 ∧
      f ^ 2 * Real.sin p.2 ^ 2 < p.1 ^ 2} := by
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | Real.cos p.2 < 0} :=
      isOpen_lt (Real.continuous_cos.comp continuous_snd) continuous_const
    have h3 : IsOpen {p : ℝ × ℝ | f ^ 2 * Real.sin p.2 ^ 2 < p.1 ^ 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter h3)
  exact (contDiffOn_vertRadius f).contDiffAt (hopen.mem_nhds ⟨hd, hα, hs⟩)

/-- A point `W` with `W ^ 2 = r exp (iα) + f ^ 2` lies within the distance `f` from the origin
if and only if `r ≤ -2 f² cos α`, for `r > 0`. -/
theorem normSq_le_sq_iff (hr : 0 < r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    Complex.normSq W ≤ f ^ 2 ↔ r ≤ -(2 * f ^ 2 * Real.cos α) := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  have h3 : Complex.normSq W = W.re ^ 2 + W.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  have h4 : Complex.normSq W ^ 2 = r ^ 2 + 2 * r * f ^ 2 * Real.cos α + f ^ 4 := by
    rw [h3]
    linear_combination (W.re ^ 2 - W.im ^ 2 + r * Real.cos α + f ^ 2) * h1 +
      (2 * W.re * W.im + r * Real.sin α) * h2 + r ^ 2 * Real.sin_sq_add_cos_sq α
  have h5 : 0 ≤ Complex.normSq W := Complex.normSq_nonneg W
  constructor
  · intro h
    have h6 : Complex.normSq W ^ 2 ≤ (f ^ 2) ^ 2 := pow_le_pow_left₀ h5 h 2
    nlinarith
  · intro h
    have h6 : Complex.normSq W ^ 2 ≤ (f ^ 2) ^ 2 := by nlinarith
    exact le_of_sq_le_sq h6 (sq_nonneg f) |> fun h7 => by simpa using h7

/-- A point at the radius of the first crossing lies on the vertical lines. -/
theorem abs_re_eq_of_eq_vertRadius (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2)
    (hW : W ^ 2 = ((vertRadius f d α : ℝ) : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    |W.re| = d := by
  have hr := vertRadius_pos hd hdf hα
  have hr' := vertRadius_le_neg_mul_cos hd hα hs.le
  have h1 := (abs_re_le_iff_vertRadius_le hd hdf hα hs hr hr' hW).2 le_rfl
  have h2 : ¬ |W.re| < d := fun h =>
    lt_irrefl _ ((abs_re_lt_iff_vertRadius_lt hd hdf hα hs hr hr' hW).1 h)
  exact le_antisymm h1 (not_lt.1 h2)

/-- **The radius of a point of the vertical lines.**  A point of the vertical lines at the
distance `d` from the imaginary axis, within the distance `f` from the origin, has the radius
of the first crossing. -/
theorem eq_vertRadius_of_abs_re_eq (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) (hr : 0 < r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2)
    (hn : Complex.normSq W ≤ f ^ 2) (hre : |W.re| = d) : r = vertRadius f d α := by
  have hr' := (normSq_le_sq_iff hr hW).1 hn
  have h1 := (abs_re_le_iff_vertRadius_le hd hdf hα hs hr hr' hW).1 hre.le
  have h2 : ¬ vertRadius f d α < r := fun h => by
    have h3 := (abs_re_lt_iff_vertRadius_lt hd hdf hα hs hr hr' hW).2 h
    rw [hre] at h3
    exact lt_irrefl _ h3
  exact le_antisymm (not_lt.1 h2) h1

/-- **The oval chart on the vertical lines.**  The point of the oval chart at the radius
`vertRadius f d (2πs)` lies on the vertical line at the distance `d` from the midpoint, on the
side of its centre. -/
theorem re_ovalChart_vertRadius (m : ℂ) {e s : ℝ} (he : e ^ 2 = 1) (hd : 0 < d) (hdf : d < f)
    (hα : Real.cos (2 * Real.pi * s) < 0)
    (hs : f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < d ^ 2) :
    e * (ovalChart m f e (s, vertRadius f d (2 * Real.pi * s)) - m).re = d := by
  have hW := ovalChart_sub_sq_exp m f he s (vertRadius f d (2 * Real.pi * s))
  have h1 := abs_re_eq_of_eq_vertRadius hd hdf hα hs hW
  have h2 : 0 ≤ e * (ovalChart m f e (s, vertRadius f d (2 * Real.pi * s)) - m).re := by
    rw [ovalChart, add_sub_cancel_left, Complex.re_ofReal_mul, ← mul_assoc, ← sq, he, one_mul]
    exact re_csqrt_nonneg _
  have h3 : |e| = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (he.trans (one_pow 2).symm) with h | h <;> simp [h]
  calc e * (ovalChart m f e (s, vertRadius f d (2 * Real.pi * s)) - m).re
      = |e * (ovalChart m f e (s, vertRadius f d (2 * Real.pi * s)) - m).re| :=
        (abs_of_nonneg h2).symm
    _ = d := by rw [abs_mul, h3, one_mul, h1]

/-- The number under the square root of the oval chart at the radius of the first crossing
lies off the closed negative real axis. -/
theorem sq_add_vertRadius_mul_curve_mem_slitPlane {s : ℝ} (hd : 0 < d) (hdf : d < f)
    (hα : Real.cos (2 * Real.pi * s) < 0)
    (hs : f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < d ^ 2) :
    (f : ℂ) ^ 2 + (vertRadius f d (2 * Real.pi * s) : ℝ) * curve s ∈ Complex.slitPlane := by
  refine mem_slitPlane_of_re_csqrt_pos ?_
  have h1 := re_ovalChart_vertRadius (0 : ℂ) (e := 1) (by norm_num) hd hdf hα hs
  rw [ovalChart] at h1
  simp only [Complex.ofReal_one, one_mul, zero_add, sub_zero] at h1
  rw [h1]
  exact hd

/-- **The radius of the first crossing decreases as the line moves away.**  The derivative of
`vertRadius f d α` in `d` is negative. -/
theorem exists_hasDerivAt_vertRadius_neg (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) :
    ∃ v : ℝ, v < 0 ∧ HasDerivAt (fun d' => vertRadius f d' α) v d := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, α = 2 * Real.pi * s :=
    ⟨α / (2 * Real.pi), by field_simp⟩
  have hV : DifferentiableAt ℝ (fun d' => vertRadius f d' (2 * Real.pi * s)) d := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => vertRadius f p.1 p.2) (d, 2 * Real.pi * s) :=
      contDiffAt_vertRadius hd hα hs
    have h2 : DifferentiableAt ℝ (fun d' : ℝ => ((d', 2 * Real.pi * s) : ℝ × ℝ)) d :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact DifferentiableAt.comp d (h1.differentiableAt (by simp)) h2
  have hR₀ : 0 < vertRadius f d (2 * Real.pi * s) := vertRadius_pos hd hdf hα
  have hWre : (ovalChart 0 f 1 (s, vertRadius f d (2 * Real.pi * s)) - 0).re = d := by
    have h1 := re_ovalChart_vertRadius (0 : ℂ) (e := 1) (by norm_num) hd hdf hα hs
    rwa [one_mul] at h1
  obtain ⟨hX, -⟩ := hasDerivAt_re_im_ovalChart (0 : ℂ) (e := 1) (by norm_num) hR₀.ne'
    (sq_add_vertRadius_mul_curve_mem_slitPlane hd hdf hα hs)
  have hcomp := HasDerivAt.comp d hX hV.hasDerivAt
  have hev : (fun R' : ℝ => (ovalChart 0 f 1 (s, R') - 0).re) ∘
      (fun d' => vertRadius f d' (2 * Real.pi * s)) =ᶠ[𝓝 d] id := by
    have hnhds : ∀ᶠ d' in 𝓝 d, 0 < d' ∧ d' < f ∧
        f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < d' ^ 2 :=
      (eventually_gt_nhds hd).and ((eventually_lt_nhds hdf).and
        ((continuous_id.pow 2).continuousAt.eventually (lt_mem_nhds hs)))
    filter_upwards [hnhds] with d' hd'
    have h1 := re_ovalChart_vertRadius (0 : ℂ) (e := 1) (by norm_num) hd'.1 hd'.2.1 hα hd'.2.2
    simpa using h1
  have hprod := hcomp.unique ((hasDerivAt_id d).congr_of_eventuallyEq hev)
  have hW2 := ovalChart_sub_sq_exp (0 : ℂ) f (e := 1) (by norm_num) s
    (vertRadius f d (2 * Real.pi * s))
  have hn : Complex.normSq (ovalChart 0 f 1 (s, vertRadius f d (2 * Real.pi * s)) - 0) ≤
      f ^ 2 :=
    (normSq_le_sq_iff hR₀ hW2).2 (vertRadius_le_neg_mul_cos hd hα hs.le)
  have hnpos : 0 < Complex.normSq (ovalChart 0 f 1 (s, vertRadius f d (2 * Real.pi * s)) - 0) :=
    Complex.normSq_pos.2 fun h0 => by
      rw [h0] at hWre
      simp at hWre
      linarith
  have hxR : (ovalChart 0 f 1 (s, vertRadius f d (2 * Real.pi * s)) - 0).re *
      (1 - f ^ 2 / Complex.normSq (ovalChart 0 f 1 (s, vertRadius f d (2 * Real.pi * s)) - 0)) /
        (2 * vertRadius f d (2 * Real.pi * s)) ≤ 0 := by
    have h1 : 1 - f ^ 2 /
        Complex.normSq (ovalChart 0 f 1 (s, vertRadius f d (2 * Real.pi * s)) - 0) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hnpos]
      linarith
    rw [hWre]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd.le h1)
      (by positivity)
  refine ⟨deriv (fun d' => vertRadius f d' (2 * Real.pi * s)) d, ?_, hV.hasDerivAt⟩
  by_contra hv
  rw [not_lt] at hv
  have h1 := mul_nonpos_of_nonpos_of_nonneg hxR hv
  rw [hprod] at h1
  linarith

end Skein.TwoCentre
