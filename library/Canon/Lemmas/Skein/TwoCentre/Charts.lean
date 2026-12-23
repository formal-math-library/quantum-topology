/-
Charts of angle and radius of the plane about two centres.
-/
import Canon.Lemmas.Skein.ChartAnnuli
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Charts of the plane about two centres

For a point `m` of the plane and a real number `f > 0` the map `z ↦ (z - m) ^ 2 - f ^ 2` sends
a point to the product of its differences from the two centres `m - f` and `m + f`.  Its polar
coordinates give charts of angle and radius of the plane:

* `Skein.TwoCentre.ovalChart m f e`, for `e = 1` or `e = -1`: the point
  `m + e √(f ^ 2 + R exp (2πis))`, on the side of the centre `m + e f`; the curves of constant
  radius `R < f ^ 2` are ovals round this centre.
* `Skein.TwoCentre.loopChart m f`: the point `m + exp (2πis) √(R + f ^ 2 exp (-4πis))`, whose
  image under the map has the polar coordinates `(R, 4πs)`; the curves of constant radius
  `R > f ^ 2` are loops round both centres.

Here `√` is the principal square root `Skein.TwoCentre.csqrt`.  The file proves that the charts
are smooth immersions, injective modulo the period, computes the derivative of the oval chart
along the curves of constant angle, and shows that they are charts of angle and radius
(`Skein.PlanarAnnuli.IsChartRegion`) on every region that avoids the cut of the square root:
`Skein.TwoCentre.isChartRegion_ovalChart`, `Skein.TwoCentre.isChartRegion_loopChart`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Skein.CircleBand

/-- The real part of the point of angle `2πt` of the unit circle. -/
theorem curve_re (t : ℝ) : (curve t).re = Real.cos (2 * Real.pi * t) := by
  have h : curve t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold curve
    push_cast
    rfl
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the point of angle `2πt` of the unit circle. -/
theorem curve_im (t : ℝ) : (curve t).im = Real.sin (2 * Real.pi * t) := by
  have h : curve t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold curve
    push_cast
    rfl
  rw [h, Complex.exp_ofReal_mul_I_im]

/-- The point of the unit circle as an exponential of a real multiple of `i`. -/
theorem curve_eq_exp (t : ℝ) :
    curve t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold curve
  push_cast
  rfl

/-- Adding angles multiplies the points of the unit circle. -/
theorem curve_add (s t : ℝ) : curve (s + t) = curve s * curve t := by
  unfold curve
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The point of angle `0`. -/
theorem curve_zero : curve 0 = 1 := by
  unfold curve
  simp

/-- The opposite angle gives the inverse point. -/
theorem curve_mul_curve_neg (t : ℝ) : curve t * curve (-t) = 1 := by
  rw [← curve_add, add_neg_cancel, curve_zero]

/-- The square of a point of the unit circle. -/
theorem curve_sq (t : ℝ) : curve t ^ 2 = curve (2 * t) := by
  rw [sq, ← curve_add, two_mul]

/-- The point of the unit circle does not change when an integer is added to the angle. -/
theorem curve_add_intCast (t : ℝ) (k : ℤ) : curve (t + k) = curve t :=
  periodic_curve.int_mul k t |> fun h => by simpa using h

/-- Half a turn gives the opposite point. -/
theorem curve_add_half (t : ℝ) : curve (t + 1 / 2) = -curve t := by
  rw [curve_add]
  have h : curve (1 / 2) = -1 := by
    unfold curve
    have : (2 : ℂ) * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  rw [h, mul_neg_one]

/-- The sum of the squares of the real and the imaginary part of a point of the unit circle. -/
theorem curve_re_sq_add_im_sq (t : ℝ) : (curve t).re ^ 2 + (curve t).im ^ 2 = 1 := by
  rw [curve_re, curve_im]
  exact Real.cos_sq_add_sin_sq _

end Skein.CircleBand

namespace Skein.TwoCentre

open Skein.CircleBand Skein.PlanarAnnuli

/-! ### The principal square root -/

/-- The principal square root of a complex number: the square root with non-negative real
part, and with non-negative imaginary part on the negative real axis. -/
def csqrt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

/-- The square of the principal square root. -/
theorem csqrt_sq (z : ℂ) : csqrt z ^ 2 = z :=
  Complex.cpow_ofNat_inv_pow z 2

/-- The principal square root of a non-zero number as an exponential. -/
theorem csqrt_eq_exp {z : ℂ} (hz : z ≠ 0) : csqrt z = Complex.exp (Complex.log z / 2) := by
  rw [csqrt, Complex.cpow_def_of_ne_zero hz, div_eq_mul_inv]

/-- The real part of the principal square root is not negative. -/
theorem re_csqrt_nonneg (z : ℂ) : 0 ≤ (csqrt z).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [csqrt]
  · rw [csqrt_eq_exp hz, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have h := Complex.neg_pi_lt_arg z
      simp only [Complex.div_ofNat_im, Complex.log_im]
      linarith
    · have h := Complex.arg_le_pi z
      simp only [Complex.div_ofNat_im, Complex.log_im]
      linarith

/-- Off the closed negative real axis the real part of the principal square root is
positive. -/
theorem re_csqrt_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (csqrt z).re := by
  obtain ⟨harg, hz0⟩ := Complex.mem_slitPlane_iff_arg.1 hz
  rw [csqrt_eq_exp hz0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have h := Complex.neg_pi_lt_arg z
    simp only [Complex.div_ofNat_im, Complex.log_im]
    linarith
  · have h := lt_of_le_of_ne (Complex.arg_le_pi z) harg
    simp only [Complex.div_ofNat_im, Complex.log_im]
    linarith

/-- The principal square root is smooth off the closed negative real axis. -/
theorem contDiffAt_csqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ csqrt z := by
  have hexp : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  have hlog : ContDiffAt ℝ ∞ Complex.log z :=
    (Complex.contDiffAt_log hz : ContDiffAt ℂ ∞ Complex.log z).restrict_scalars ℝ
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.exp (Complex.log w / 2)) z :=
    hexp.contDiffAt.comp z (hlog.div_const 2)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds (Complex.slitPlane_ne_zero hz)] with w hw
  exact csqrt_eq_exp hw

/-- A number with positive real part is the principal square root of its square. -/
theorem csqrt_eq_of_sq_eq {w z : ℂ} (h : w ^ 2 = z) (hw : 0 < w.re) : csqrt z = w := by
  have h2 : csqrt z ^ 2 = w ^ 2 := by rw [csqrt_sq, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact h3
  · have h4 := re_csqrt_nonneg z
    rw [h3, Complex.neg_re] at h4
    linarith

/-! ### Square roots of affine functions of a real variable -/

/-- A differentiable function `W` of a real variable whose square is `d + R c` has the
derivative `c / (2 W)` where it does not vanish. -/
theorem hasDerivAt_of_sq_eq {W : ℝ → ℂ} {c d : ℂ} {R : ℝ} (hW : DifferentiableAt ℝ W R)
    (hsq : ∀ R' : ℝ, W R' ^ 2 = d + R' * c) (h0 : W R ≠ 0) :
    HasDerivAt W (c / (2 * W R)) R := by
  have h1 : HasDerivAt (fun R' => W R' * W R') (deriv W R * W R + W R * deriv W R) R :=
    hW.hasDerivAt.mul hW.hasDerivAt
  have h2 : HasDerivAt (fun R' : ℝ => d + (R' : ℂ) * c) c R := by
    have := ((hasDerivAt_id R).ofReal_comp.mul_const c).const_add d
    simpa using this
  have h3 : (fun R' => W R' * W R') = fun R' : ℝ => d + (R' : ℂ) * c :=
    funext fun R' => by rw [← sq, hsq]
  rw [h3] at h1
  have h4 := h1.unique h2
  have h5 : deriv W R = c / (2 * W R) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero h0), ← h4]
    ring
  rw [← h5]
  exact hW.hasDerivAt

/-- The real and the imaginary part of the derivative `c / (2 W)` of a square root `W` of
`f ^ 2 + R c`: along the curve the real part of `W` is multiplied by `1 - f ^ 2 / |W| ^ 2`
and the imaginary part by `1 + f ^ 2 / |W| ^ 2`, up to the factor `1 / (2 R)`. -/
theorem re_im_div_two_mul {W c : ℂ} {f R : ℝ} (hsq : W ^ 2 = (f : ℂ) ^ 2 + R * c)
    (hR : R ≠ 0) (hW : W ≠ 0) :
    (c / (2 * W)).re = W.re * (1 - f ^ 2 / Complex.normSq W) / (2 * R) ∧
      (c / (2 * W)).im = W.im * (1 + f ^ 2 / Complex.normSq W) / (2 * R) := by
  have hn : Complex.normSq W ≠ 0 := (Complex.normSq_pos.2 hW).ne'
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
  have hnc : (Complex.normSq W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hc : c = (W ^ 2 - (f : ℂ) ^ 2) / R := by
    rw [hsq]
    field_simp
    ring
  have key : c / (2 * W) = ((1 / (2 * R) : ℝ) : ℂ) *
      (W - ((f ^ 2 / Complex.normSq W : ℝ) : ℂ) * (starRingEnd ℂ) W) := by
    have hinv : (starRingEnd ℂ) W = W⁻¹ * (Complex.normSq W : ℂ) := by
      rw [Complex.inv_def]
      push_cast
      field_simp
    rw [hc, hinv]
    push_cast
    field_simp
  rw [key]
  constructor
  · rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.conj_re]
    field_simp
  · rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.im_ofReal_mul, Complex.conj_im]
    field_simp
    ring

/-! ### The oval chart -/

/-- The oval chart about two centres: the point `m + e √(f ^ 2 + R exp (2πis))` of the plane,
a function of the angle `s` and the radius `R`.  For `e = 1` or `e = -1` it lies on the side of
the centre `m + e f`, and the product of its differences from the two centres `m - f` and
`m + f` has the polar coordinates `(R, 2πs)`. -/
def ovalChart (m : ℂ) (f e : ℝ) (p : ℝ × ℝ) : ℂ :=
  m + e * csqrt ((f : ℂ) ^ 2 + p.2 * curve p.1)

variable {m : ℂ} {f e e' R R' s s' : ℝ}

/-- The square of the difference of a point of the oval chart from the midpoint. -/
theorem ovalChart_sub_sq (m : ℂ) (f : ℝ) (he : e ^ 2 = 1) (p : ℝ × ℝ) :
    (ovalChart m f e p - m) ^ 2 = (f : ℂ) ^ 2 + p.2 * curve p.1 := by
  have he' : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
  rw [ovalChart, add_sub_cancel_left, mul_pow, csqrt_sq, he', one_mul]

/-- The square of the difference of a point of the oval chart from the midpoint, with the
angle as an exponential. -/
theorem ovalChart_sub_sq_exp (m : ℂ) (f : ℝ) (he : e ^ 2 = 1) (s R : ℝ) :
    (ovalChart m f e (s, R) - m) ^ 2 =
      (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) + (f : ℂ) ^ 2 := by
  rw [ovalChart_sub_sq m f he, ← curve_eq_exp, add_comm]

/-- The number under the square root of the oval chart lies off the closed negative real
axis, for a positive radius which is less than `f ^ 2` at the angle of the cut. -/
theorem sq_add_mul_curve_mem_slitPlane (hR : 0 < R) (h : curve s = -1 → R < f ^ 2) :
    (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : ((f : ℂ) ^ 2 + R * curve s).im = 0
  · left
    have him' : (curve s).im = 0 := by
      have h1 : ((f : ℂ) ^ 2 + R * curve s).im = R * (curve s).im := by
        rw [Complex.add_im, Complex.im_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_im,
          zero_add]
      rw [h1] at him
      exact (mul_eq_zero.1 him).resolve_left hR.ne'
    have hre : ((f : ℂ) ^ 2 + R * curve s).re = f ^ 2 + R * (curve s).re := by
      rw [Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    have hsq := curve_re_sq_add_im_sq s
    rw [him', zero_pow two_ne_zero, add_zero] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq.trans (one_pow 2).symm) with h1 | h1
    · rw [h1]
      positivity
    · have hc : curve s = -1 := Complex.ext (by simpa using h1) (by simpa using him')
      rw [h1]
      linarith [h hc]
  · exact Or.inr him

/-- The oval chart is smooth where the number under the square root lies off the closed
negative real axis. -/
theorem contDiffAt_ovalChart (m : ℂ) (f e : ℝ)
    (h : (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (ovalChart m f e) (s, R) := by
  have h1 : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (f : ℂ) ^ 2 + (p.2 : ℂ) * curve p.1) (s, R) :=
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (contDiff_curve.comp contDiff_fst))).contDiffAt
  exact contDiffAt_const.add (contDiffAt_const.mul
    (ContDiffAt.comp (s, R) (contDiffAt_csqrt h) h1))

/-- The oval chart has period `1` in the angle. -/
theorem ovalChart_add_one (m : ℂ) (f e s R : ℝ) :
    ovalChart m f e (s + 1, R) = ovalChart m f e (s, R) := by
  simp only [ovalChart, periodic_curve s]

/-- The points of the oval chart lie on the side of their centre. -/
theorem re_ovalChart_sub_pos (m : ℂ) (he : e ^ 2 = 1)
    (h : (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane) :
    0 < e * (ovalChart m f e (s, R) - m).re := by
  rw [ovalChart, add_sub_cancel_left, Complex.re_ofReal_mul, ← mul_assoc, ← sq, he, one_mul]
  exact re_csqrt_pos h

/-- **The points of the oval chart.**  A point `z` on the side of the centre `m + e f` is the
point of the oval chart with the polar coordinates of `(z - m) ^ 2 - f ^ 2`. -/
theorem ovalChart_eq_of_sq_eq (he : e ^ 2 = 1) {z : ℂ}
    (h : (z - m) ^ 2 = (f : ℂ) ^ 2 + R * curve s) (hre : 0 < e * (z - m).re) :
    ovalChart m f e (s, R) = z := by
  have he' : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
  have h1 : csqrt ((f : ℂ) ^ 2 + R * curve s) = e * (z - m) := by
    refine csqrt_eq_of_sq_eq ?_ ?_
    · rw [mul_pow, he', one_mul, h]
    · rwa [Complex.re_ofReal_mul]
  rw [ovalChart]
  simp only [h1]
  rw [← mul_assoc, ← sq, he', one_mul, add_sub_cancel]

/-- **The derivative of the oval chart along a curve of constant angle.** -/
theorem hasDerivAt_ovalChart (m : ℂ) (he : e ^ 2 = 1)
    (h : (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane) :
    HasDerivAt (fun R' : ℝ => ovalChart m f e (s, R'))
      (curve s / (2 * (ovalChart m f e (s, R) - m))) R := by
  have hd : DifferentiableAt ℝ (fun R' : ℝ => ovalChart m f e (s, R') - m) R := by
    have h1 : DifferentiableAt ℝ (ovalChart m f e) (s, R) :=
      (contDiffAt_ovalChart m f e h).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun R' : ℝ => ((s, R') : ℝ × ℝ)) R :=
      (differentiableAt_const s).prodMk differentiableAt_id
    exact (DifferentiableAt.comp R h1 h2).sub_const m
  have h0 : ovalChart m f e (s, R) - m ≠ 0 := fun h0 => by
    have h1 := re_ovalChart_sub_pos m he h
    rw [h0] at h1
    simp at h1
  have h1 := hasDerivAt_of_sq_eq (c := curve s) (d := (f : ℂ) ^ 2) hd
    (fun R' => ovalChart_sub_sq m f he (s, R')) h0
  simpa using h1.add_const m

/-- Along a curve of constant angle of the oval chart, the real part of the difference `W`
from the midpoint has the derivative `re W (1 - f ^ 2 / |W| ^ 2) / (2 R)` and the imaginary
part the derivative `im W (1 + f ^ 2 / |W| ^ 2) / (2 R)`. -/
theorem hasDerivAt_re_im_ovalChart (m : ℂ) (he : e ^ 2 = 1) (hR : R ≠ 0)
    (h : (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane) :
    HasDerivAt (fun R' : ℝ => (ovalChart m f e (s, R') - m).re)
        ((ovalChart m f e (s, R) - m).re *
          (1 - f ^ 2 / Complex.normSq (ovalChart m f e (s, R) - m)) / (2 * R)) R ∧
      HasDerivAt (fun R' : ℝ => (ovalChart m f e (s, R') - m).im)
        ((ovalChart m f e (s, R) - m).im *
          (1 + f ^ 2 / Complex.normSq (ovalChart m f e (s, R) - m)) / (2 * R)) R := by
  have h0 : ovalChart m f e (s, R) - m ≠ 0 := fun h0 => by
    have h1 := re_ovalChart_sub_pos m he h
    rw [h0] at h1
    simp at h1
  have hd := (hasDerivAt_ovalChart m he h).sub_const m
  obtain ⟨h1, h2⟩ := re_im_div_two_mul (ovalChart_sub_sq m f he (s, R)) hR h0
  constructor
  · rw [← h1]
    exact (Complex.reCLM.hasFDerivAt (x := ovalChart m f e (s, R) - m)).comp_hasDerivAt R hd
  · rw [← h2]
    exact (Complex.imCLM.hasFDerivAt (x := ovalChart m f e (s, R) - m)).comp_hasDerivAt R hd

/-- The oval chart is an immersion. -/
theorem injective_fderiv_ovalChart (m : ℂ) (he : e ^ 2 = 1) (hR : R ≠ 0)
    (h : (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane) :
    Injective (fderiv ℝ (ovalChart m f e) (s, R)) := by
  have hφ : DifferentiableAt ℝ (ovalChart m f e) (s, R) :=
    (contDiffAt_ovalChart m f e h).differentiableAt (by simp)
  have hQ : DifferentiableAt ℝ (fun z : ℂ => (z - m) ^ 2 - (f : ℂ) ^ 2)
      (ovalChart m f e (s, R)) :=
    ((differentiableAt_id.sub_const m).pow 2).sub_const _
  have hcomp : (fun z : ℂ => (z - m) ^ 2 - (f : ℂ) ^ 2) ∘ ovalChart m f e =
      polarBand 0 Prod.snd := by
    funext p
    simp only [comp_apply, ovalChart_sub_sq m f he p, polarBand]
    ring
  have hinj : Injective (fderiv ℝ (polarBand 0 Prod.snd) (s, R)) :=
    injective_fderiv_polarBand 0 contDiff_snd hR (by rw [fderiv_snd]; simp)
  rw [← hcomp, fderiv_comp (s, R) hQ hφ, ContinuousLinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- **The oval charts are injective modulo the period, with disjoint images.** -/
theorem ovalChart_inj (m : ℂ) (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) (hR : 0 < R) (hR' : 0 < R')
    (h : (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane)
    (h' : (f : ℂ) ^ 2 + R' * curve s' ∈ Complex.slitPlane)
    (heq : ovalChart m f e (s, R) = ovalChart m f e' (s', R')) :
    e = e' ∧ R = R' ∧ ∃ k : ℤ, s' = s + k := by
  have h1 := re_ovalChart_sub_pos m he h
  have h2 := re_ovalChart_sub_pos m he' h'
  rw [← heq] at h2
  have hee : e = e' := by
    generalize (ovalChart m f e (s, R) - m).re = x at h1 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (he.trans (one_pow 2).symm) with h3 | h3 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (he'.trans (one_pow 2).symm) with h4 | h4 <;>
      rw [h3] at h1 <;> rw [h4] at h2 <;> first | exact h3.trans h4.symm | (exfalso; linarith)
  have hsq : (R : ℂ) * curve s = R' * curve s' := by
    have a1 := ovalChart_sub_sq m f he (s, R)
    have a2 := ovalChart_sub_sq m f he' (s', R')
    rw [heq, a2] at a1
    exact (add_left_cancel a1).symm
  have hRR : R = R' := by
    have h3 := congrArg norm hsq
    rwa [norm_mul, norm_mul, norm_curve, norm_curve, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hR'.le] at h3
  subst hRR
  exact ⟨hee, rfl, curve_eq_imp (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') hsq)⟩

/-- **The oval charts are charts of angle and radius.**  The two oval charts about the centres
`m - f` and `m + f` are charts of angle and radius on regions `a i s < R < b i s` with
non-negative lower bounds whose upper bounds are at most `f ^ 2` at the angle of the cut. -/
theorem isChartRegion_ovalChart (m : ℂ) (f : ℝ) {a b : Fin 2 → ℝ → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (pa : ∀ i s, a i (s + 1) = a i s) (pb : ∀ i s, b i (s + 1) = b i s)
    (hab : ∀ i s, a i s < b i s) (h0 : ∀ i s, 0 ≤ a i s)
    (hcut : ∀ i s, curve s = -1 → b i s ≤ f ^ 2) :
    IsChartRegion (fun (i : Fin 2) (q : ℝ × ℝ × ℝ) => ovalChart m f (2 * (i : ℝ) - 1) q.2)
      a b := by
  have he : ∀ i : Fin 2, (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
    intro i
    fin_cases i <;> norm_num
  have hslit : ∀ i s R, a i s < R → R < b i s →
      (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane := fun i s R h1 h2 =>
    sq_add_mul_curve_mem_slitPlane (lt_of_le_of_lt (h0 i s) h1) fun hc =>
      lt_of_lt_of_le h2 (hcut i s hc)
  refine isChartRegion_of_static ha hb pa pb hab
    (fun i s R h1 h2 => contDiffAt_ovalChart m f _ (hslit i s R h1 h2))
    (fun i s R _ _ => ovalChart_add_one m f _ s R)
    (fun i s R h1 h2 => injective_fderiv_ovalChart m (he i) (lt_of_le_of_lt (h0 i s) h1).ne'
      (hslit i s R h1 h2))
    fun i j s s' R R' h1 h2 h1' h2' heq => ?_
  obtain ⟨hee, hRR, hk⟩ := ovalChart_inj m (he i) (he j) (lt_of_le_of_lt (h0 i s) h1)
    (lt_of_le_of_lt (h0 j s') h1') (hslit i s R h1 h2) (hslit j s' R' h1' h2') heq
  refine ⟨?_, hRR, hk⟩
  have hij : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hij)

/-! ### The loop chart -/

/-- The loop chart about two centres: the point `m + exp (2πis) √(R + f ^ 2 exp (-4πis))` of
the plane, a function of the angle `s` and the radius `R`.  The product of its differences
from the two centres `m - f` and `m + f` has the polar coordinates `(R, 4πs)`, and the curves
of constant radius `R > f ^ 2` run once round both centres. -/
def loopChart (m : ℂ) (f : ℝ) (p : ℝ × ℝ) : ℂ :=
  m + curve p.1 * csqrt (p.2 + (f : ℂ) ^ 2 * curve (-(2 * p.1)))

/-- The square of the difference of a point of the loop chart from the midpoint. -/
theorem loopChart_sub_sq (m : ℂ) (f : ℝ) (p : ℝ × ℝ) :
    (loopChart m f p - m) ^ 2 = (f : ℂ) ^ 2 + p.2 * curve (2 * p.1) := by
  rw [loopChart, add_sub_cancel_left, mul_pow, csqrt_sq, curve_sq, mul_add]
  have h := curve_mul_curve_neg (2 * p.1)
  calc curve (2 * p.1) * (p.2 : ℂ) + curve (2 * p.1) * ((f : ℂ) ^ 2 * curve (-(2 * p.1)))
      = (f : ℂ) ^ 2 * (curve (2 * p.1) * curve (-(2 * p.1))) + p.2 * curve (2 * p.1) := by ring
    _ = (f : ℂ) ^ 2 + p.2 * curve (2 * p.1) := by rw [h, mul_one]

/-- The square of the difference of a point of the loop chart from the midpoint, with the
angle as an exponential. -/
theorem loopChart_sub_sq_exp (m : ℂ) (f s R : ℝ) :
    (loopChart m f (s, R) - m) ^ 2 =
      (R : ℂ) * Complex.exp (((4 * Real.pi * s : ℝ) : ℂ) * Complex.I) + (f : ℂ) ^ 2 := by
  have h : (2 * Real.pi * (2 * s) : ℝ) = 4 * Real.pi * s := by ring
  rw [loopChart_sub_sq, curve_eq_exp, h, add_comm]

/-- The number under the square root of the loop chart lies off the closed negative real
axis, for a positive radius which is more than `f ^ 2` at the angles of the cut. -/
theorem add_sq_mul_curve_mem_slitPlane (hR : 0 < R) (h : curve (2 * s) = -1 → f ^ 2 < R) :
    (R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : ((R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s))).im = 0
  · left
    have hre : ((R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s))).re =
        R + f ^ 2 * (curve (-(2 * s))).re := by
      rw [Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have him1 : ((R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s))).im =
        f ^ 2 * (curve (-(2 * s))).im := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add, ← Complex.ofReal_pow,
        Complex.im_ofReal_mul]
    rw [hre]
    rw [him1] at him
    rcases mul_eq_zero.1 him with hf | hc
    · rw [hf, zero_mul, add_zero]
      exact hR
    · have hsq := curve_re_sq_add_im_sq (-(2 * s))
      rw [hc, zero_pow two_ne_zero, add_zero] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq.trans (one_pow 2).symm) with h1 | h1
      · rw [h1]
        nlinarith [sq_nonneg f]
      · have hc' : curve (-(2 * s)) = -1 := Complex.ext (by simpa using h1) (by simpa using hc)
        have hc2 : curve (2 * s) = -1 := by
          have h2 := curve_mul_curve_neg (2 * s)
          rw [hc', mul_neg_one] at h2
          linear_combination (-1 : ℂ) * h2
        rw [h1]
        linarith [h hc2]
  · exact Or.inr him

/-- The loop chart is smooth where the number under the square root lies off the closed
negative real axis. -/
theorem contDiffAt_loopChart (m : ℂ) (f : ℝ)
    (h : (R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s)) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (loopChart m f) (s, R) := by
  have h1 : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (p.2 : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * p.1))) (s, R) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add (contDiff_const.mul
      (contDiff_curve.comp (contDiff_const.mul contDiff_fst).neg))).contDiffAt
  exact contDiffAt_const.add (((contDiff_curve.comp contDiff_fst).contDiffAt).mul
    (ContDiffAt.comp (s, R) (contDiffAt_csqrt h) h1))

/-- Half a turn of the angle of the loop chart is the reflection in the midpoint. -/
theorem loopChart_add_half (m : ℂ) (f s R : ℝ) :
    loopChart m f (s + 1 / 2, R) = m - (loopChart m f (s, R) - m) := by
  have h1 : curve (-(2 * (s + 1 / 2))) = curve (-(2 * s)) := by
    have h2 : -(2 * (s + 1 / 2)) = -(2 * s) + ((-1 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h2, curve_add_intCast]
  simp only [loopChart, curve_add_half, h1]
  ring

/-- The loop chart does not change when an integer is added to the angle. -/
theorem loopChart_add_intCast (m : ℂ) (f s R : ℝ) (k : ℤ) :
    loopChart m f (s + k, R) = loopChart m f (s, R) := by
  have h1 : curve (-(2 * (s + k))) = curve (-(2 * s)) := by
    have h2 : -(2 * (s + k)) = -(2 * s) + ((-2 * k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h2, curve_add_intCast]
  simp only [loopChart, curve_add_intCast, h1]

/-- The loop chart has period `1` in the angle. -/
theorem loopChart_add_one (m : ℂ) (f s R : ℝ) :
    loopChart m f (s + 1, R) = loopChart m f (s, R) := by
  have h := loopChart_add_intCast m f s R 1
  simpa using h

/-- **The points of the loop chart.**  A point `z` is the point of the loop chart with the
polar coordinates of `(z - m) ^ 2 - f ^ 2`, at one of the two angles with this double. -/
theorem loopChart_eq_or_of_sq_eq {z : ℂ}
    (h : (z - m) ^ 2 = (f : ℂ) ^ 2 + R * curve (2 * s)) :
    loopChart m f (s, R) = z ∨ loopChart m f (s + 1 / 2, R) = z := by
  have h1 : (loopChart m f (s, R) - m) ^ 2 = (z - m) ^ 2 := by rw [loopChart_sub_sq, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · left
    linear_combination h2
  · right
    rw [loopChart_add_half, h2]
    ring

/-- The points of the loop chart are not the midpoint, for a positive radius which is more
than `f ^ 2` at the angles of the cut. -/
theorem loopChart_sub_ne_zero (m : ℂ) (hR : 0 < R) (h : curve (2 * s) = -1 → f ^ 2 < R) :
    loopChart m f (s, R) - m ≠ 0 := by
  intro h0
  have h1 := loopChart_sub_sq m f (s, R)
  rw [h0] at h1
  have h2 : (R : ℂ) * curve (2 * s) = -((f : ℂ) ^ 2) := by linear_combination -h1
  have h3 := congrArg norm h2
  rw [norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_neg,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
  have h4 : curve (2 * s) = -1 := by
    have h5 : (R : ℂ) * curve (2 * s) = (R : ℂ) * (-1) := by
      rw [h2, h3]
      push_cast
      ring
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h5
  linarith [h h4]

/-- The loop chart is an immersion. -/
theorem injective_fderiv_loopChart (m : ℂ) (hR : 0 < R)
    (h : curve (2 * s) = -1 → f ^ 2 < R) :
    Injective (fderiv ℝ (loopChart m f) (s, R)) := by
  have hφ : DifferentiableAt ℝ (loopChart m f) (s, R) :=
    (contDiffAt_loopChart m f (add_sq_mul_curve_mem_slitPlane hR h)).differentiableAt (by simp)
  have hQ : DifferentiableAt ℝ (fun z : ℂ => (z - m) ^ 2 - (f : ℂ) ^ 2)
      (loopChart m f (s, R)) :=
    ((differentiableAt_id.sub_const m).pow 2).sub_const _
  have hcomp : (fun z : ℂ => (z - m) ^ 2 - (f : ℂ) ^ 2) ∘ loopChart m f =
      polarBand 0 Prod.snd ∘ fun p : ℝ × ℝ => (2 * p.1, p.2) := by
    funext p
    simp only [comp_apply, loopChart_sub_sq, polarBand]
    ring
  have hL : HasFDerivAt (fun p : ℝ × ℝ => ((2 * p.1, p.2) : ℝ × ℝ))
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, R) :=
    (hasFDerivAt_fst.const_mul 2).prodMk hasFDerivAt_snd
  have hpol : Injective (fderiv ℝ (polarBand 0 Prod.snd) (2 * s, R)) :=
    injective_fderiv_polarBand 0 contDiff_snd hR.ne' (by rw [fderiv_snd]; simp)
  have hpd : DifferentiableAt ℝ (polarBand 0 Prod.snd) (2 * s, R) :=
    ((contDiff_polarBand 0 contDiff_snd).differentiable (by simp)).differentiableAt
  have hinj : Injective
      (fderiv ℝ (polarBand 0 Prod.snd ∘ fun p : ℝ × ℝ => (2 * p.1, p.2)) (s, R)) := by
    rw [fderiv_comp (s, R) hpd hL.differentiableAt, hL.fderiv, ContinuousLinearMap.coe_comp]
    refine hpol.comp fun v w hvw => ?_
    simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk.injEq] at hvw
    exact Prod.ext (by linarith [hvw.1]) hvw.2
  rw [← hcomp, fderiv_comp (s, R) hQ hφ, ContinuousLinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- **The loop chart is injective modulo the period.** -/
theorem loopChart_inj (m : ℂ) (hR : 0 < R) (hR' : 0 < R')
    (h : curve (2 * s) = -1 → f ^ 2 < R)
    (heq : loopChart m f (s, R) = loopChart m f (s', R')) :
    R = R' ∧ ∃ k : ℤ, s' = s + k := by
  have hsq : (R : ℂ) * curve (2 * s) = R' * curve (2 * s') := by
    have a1 := loopChart_sub_sq m f (s, R)
    have a2 := loopChart_sub_sq m f (s', R')
    rw [heq, a2] at a1
    exact (add_left_cancel a1).symm
  have hRR : R = R' := by
    have h3 := congrArg norm hsq
    rwa [norm_mul, norm_mul, norm_curve, norm_curve, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hR'.le] at h3
  subst hRR
  obtain ⟨k, hk⟩ := curve_eq_imp (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') hsq)
  refine ⟨rfl, ?_⟩
  rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
  · refine ⟨j, ?_⟩
    rw [hj] at hk
    push_cast at hk
    linarith
  · exfalso
    have hs' : s' = s + 1 / 2 + j := by
      rw [hj] at hk
      push_cast at hk
      linarith
    rw [hs', loopChart_add_intCast, loopChart_add_half] at heq
    exact loopChart_sub_ne_zero m hR h (by linear_combination (1 / 2 : ℂ) * heq)

/-- **The loop chart is a chart of angle and radius.**  The loop chart about the centres
`m - f` and `m + f` is a chart of angle and radius on every region `a s < R < b s` with a
non-negative lower bound which is at least `f ^ 2` at the angles of the cut. -/
theorem isChartRegion_loopChart (m : ℂ) (f : ℝ) {a b : Fin 1 → ℝ → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (pa : ∀ i s, a i (s + 1) = a i s) (pb : ∀ i s, b i (s + 1) = b i s)
    (hab : ∀ i s, a i s < b i s) (h0 : ∀ i s, 0 ≤ a i s)
    (hcut : ∀ i s, curve (2 * s) = -1 → f ^ 2 ≤ a i s) :
    IsChartRegion (fun (_ : Fin 1) (q : ℝ × ℝ × ℝ) => loopChart m f q.2) a b := by
  have hpos : ∀ i s R, a i s < R → 0 < R := fun i s R h1 => lt_of_le_of_lt (h0 i s) h1
  have hc : ∀ i s R, a i s < R → curve (2 * s) = -1 → f ^ 2 < R := fun i s R h1 h =>
    lt_of_le_of_lt (hcut i s h) h1
  refine isChartRegion_of_static ha hb pa pb hab
    (fun i s R h1 _ => contDiffAt_loopChart m f
      (add_sq_mul_curve_mem_slitPlane (hpos i s R h1) (hc i s R h1)))
    (fun i s R _ _ => loopChart_add_one m f s R)
    (fun i s R h1 _ => injective_fderiv_loopChart m (hpos i s R h1) (hc i s R h1))
    fun i j s s' R R' h1 _ h1' _ heq => ?_
  obtain ⟨hRR, hk⟩ := loopChart_inj m (hpos i s R h1) (hpos j s' R' h1') (hc i s R h1) heq
  exact ⟨Subsingleton.elim i j, hRR, hk⟩

end Skein.TwoCentre
