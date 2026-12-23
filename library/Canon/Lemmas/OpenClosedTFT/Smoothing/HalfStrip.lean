/-
The conformal opening of the two corners of a half strip.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The half strip and the upper half plane

The function `z ↦ -cos (π z)` maps the half strip `{z | 0 ≤ Re z ≤ 1, 0 ≤ Im z}` homeomorphically
onto the closed upper half plane.  It is real smooth, its derivative is invertible away from the
two corners `0` and `1`, which go to `-1` and `1`, and its inverse is real smooth on the half
plane away from `±1`.  On a collar of a black interval of an open-closed surface it serves as the
coordinate which turns the two corners into boundary points.

## Main results

* `OpenClosedTFT.openCorners`: the function.
* `OpenClosedTFT.injOn_openCorners`, `OpenClosedTFT.surjOn_openCorners`: it is a bijection of the
  half strip onto the half plane.
* `OpenClosedTFT.closeCorners`: its inverse, continuous on the half plane
  (`continuousOn_closeCorners`) and smooth away from `±1` (`contDiffWithinAt_closeCorners`).
-/

open Set Filter Topology Complex
open scoped ContDiff

noncomputable section

namespace OpenClosedTFT

/-- The closed half strip over the unit interval. -/
def halfStrip : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im}

/-- The closed upper half plane. -/
def upperPlane : Set ℂ := {w | 0 ≤ w.im}

/-- The map `z ↦ -cos (π z)`, which opens the two corners of the half strip. -/
def openCorners (z : ℂ) : ℂ := -Complex.cos (Real.pi * z)

/-- The map that opens the corners is smooth as a map of real vector spaces. -/
theorem contDiff_openCorners {n : WithTop ℕ∞} : ContDiff ℝ n openCorners :=
  (((Complex.contDiff_cos (n := n)).comp (contDiff_const.mul contDiff_id)).neg).restrict_scalars ℝ

/-- The complex derivative of the map that opens the corners. -/
theorem hasStrictDerivAt_openCorners (z : ℂ) :
    HasStrictDerivAt openCorners (Real.pi * Complex.sin (Real.pi * z)) z := by
  have h := ((Complex.hasStrictDerivAt_cos (Real.pi * z)).comp z
    ((hasStrictDerivAt_id z).const_mul (Real.pi : ℂ))).neg
  exact h.congr_deriv (by ring)

/-- The imaginary part of the opened point. -/
theorem openCorners_im (z : ℂ) :
    (openCorners z).im = Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im) := by
  rw [openCorners, Complex.cos_eq, re_ofReal_mul, im_ofReal_mul, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [neg_im, Complex.sub_im, mul_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re,
    ofReal_im]
  ring

/-- The real part of the opened point. -/
theorem openCorners_re (z : ℂ) :
    (openCorners z).re = -(Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im)) := by
  rw [openCorners, Complex.cos_eq, re_ofReal_mul, im_ofReal_mul, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [neg_re, Complex.sub_re, mul_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re,
    ofReal_im]
  ring

/-- The half strip goes into the upper half plane. -/
theorem mapsTo_openCorners : MapsTo openCorners halfStrip upperPlane := by
  rintro z ⟨h0, h1, h2⟩
  show 0 ≤ (openCorners z).im
  rw [openCorners_im]
  exact mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]))
    (Real.sinh_nonneg_iff.2 (by positivity))

/-- The map that opens the corners is injective on the half strip. -/
theorem injOn_openCorners : InjOn openCorners halfStrip := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ hxy
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.1 (neg_inj.1 hxy)
  · have hre : Real.pi * y.re = 2 * (k : ℝ) * Real.pi + Real.pi * x.re := by
      simpa using congrArg Complex.re hk
    have him : Real.pi * y.im = Real.pi * x.im := by simpa using congrArg Complex.im hk
    have h2 : y.re = 2 * (k : ℝ) + x.re := by
      apply mul_left_cancel₀ Real.pi_ne_zero; linarith
    have hk0 : k = 0 := by
      have h3 : (2 * k : ℤ) < 2 := by exact_mod_cast (show (2 * k : ℝ) < 2 by linarith)
      have h4 : (-2 : ℤ) < 2 * k := by exact_mod_cast (show (-2 : ℝ) < 2 * k by linarith)
      omega
    subst hk0
    exact Complex.ext (by simpa using h2.symm) (mul_left_cancel₀ Real.pi_ne_zero him.symm)
  · have hre : Real.pi * y.re = 2 * (k : ℝ) * Real.pi - Real.pi * x.re := by
      simpa using congrArg Complex.re hk
    have him : Real.pi * y.im = -(Real.pi * x.im) := by simpa using congrArg Complex.im hk
    have hxi : x.im = 0 := by nlinarith [Real.pi_pos]
    have hyi : y.im = 0 := by nlinarith [Real.pi_pos]
    have h2 : y.re = 2 * (k : ℝ) - x.re := by
      apply mul_left_cancel₀ Real.pi_ne_zero; linarith
    have hk2 : k = 0 ∨ k = 1 := by
      have h3 : (2 * k : ℤ) ≤ 2 := by exact_mod_cast (show (2 * k : ℝ) ≤ 2 by linarith)
      have h4 : (0 : ℤ) ≤ 2 * k := by exact_mod_cast (show (0 : ℝ) ≤ 2 * k by linarith)
      omega
    rcases hk2 with rfl | rfl
    · simp at h2
      exact Complex.ext (by linarith) (by linarith)
    · simp at h2
      exact Complex.ext (by linarith) (by linarith)

/-- Every point of the upper half plane comes from the half strip. -/
theorem surjOn_openCorners : SurjOn openCorners halfStrip upperPlane := by
  intro w hw
  obtain ⟨u, hu⟩ := Complex.cos_surjective (-w)
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  set v : ℂ := u - toIocDiv hT (-Real.pi) u.re * (2 * Real.pi : ℂ) with hv
  have hcv : Complex.cos v = -w := by rw [hv, Complex.cos_sub_int_mul_two_pi, hu]
  have hvre : v.re ∈ Ioc (-Real.pi) Real.pi := by
    have h := sub_toIocDiv_zsmul_mem_Ioc hT (-Real.pi) u.re
    rw [zsmul_eq_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    simpa [hv] using h
  obtain ⟨v', hcv', hv'0, hv'1⟩ : ∃ v', Complex.cos v' = -w ∧ 0 ≤ v'.re ∧ v'.re ≤ Real.pi := by
    rcases le_or_gt 0 v.re with h | h
    · exact ⟨v, hcv, h, hvre.2⟩
    · exact ⟨-v, by rw [Complex.cos_neg, hcv], by simp; linarith, by simp; linarith [hvre.1]⟩
  obtain ⟨v'', hcv'', h0, h1, h2⟩ : ∃ v'', Complex.cos v'' = -w ∧ 0 ≤ v''.re ∧
      v''.re ≤ Real.pi ∧ 0 ≤ v''.im := by
    rcases le_or_gt 0 v'.im with h | h
    · exact ⟨v', hcv', hv'0, hv'1, h⟩
    · have him : w.im = Real.sin v'.re * Real.sinh v'.im := by
        have h3 := openCorners_im ((Real.pi : ℂ)⁻¹ * v')
        rw [openCorners, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero),
          one_mul, hcv', neg_neg] at h3
        rw [h3, ← ofReal_inv, re_ofReal_mul, im_ofReal_mul,
          mul_inv_cancel_left₀ Real.pi_ne_zero, mul_inv_cancel_left₀ Real.pi_ne_zero]
      have hs : Real.sinh v'.im < 0 := Real.sinh_neg_iff.2 h
      have hsin : Real.sin v'.re = 0 := by
        have hw' : 0 ≤ Real.sin v'.re * Real.sinh v'.im := him ▸ hw
        have := Real.sin_nonneg_of_nonneg_of_le_pi hv'0 hv'1
        nlinarith
      rcases hv'0.eq_or_lt with e | e
      · exact ⟨-v', by rw [Complex.cos_neg, hcv'], by simp [← e], by
          simp [← e, Real.pi_pos.le], by simp; linarith⟩
      · rcases hv'1.eq_or_lt with e' | e'
        · exact ⟨2 * Real.pi - v', by rw [Complex.cos_two_pi_sub, hcv'], by simp [e']; linarith,
            by simp [e']; linarith, by simp; linarith⟩
        · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi e e').ne'
  refine ⟨(Real.pi : ℂ)⁻¹ * v'', ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← ofReal_inv, re_ofReal_mul]; positivity
  · rw [← ofReal_inv, re_ofReal_mul, inv_mul_le_iff₀ Real.pi_pos]; linarith
  · rw [← ofReal_inv, im_ofReal_mul]; positivity
  · rw [openCorners, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero), one_mul,
      hcv'', neg_neg]

/-- The inverse of the map that opens the corners, on the upper half plane. -/
def closeCorners : ℂ → ℂ := Function.invFunOn openCorners halfStrip

/-- The inverse takes the half plane into the half strip. -/
theorem mapsTo_closeCorners : MapsTo closeCorners upperPlane halfStrip :=
  fun _ hw => Function.invFunOn_mem (surjOn_openCorners hw)

/-- Closing and then opening the corners changes nothing on the half plane. -/
theorem openCorners_closeCorners {w : ℂ} (hw : w ∈ upperPlane) :
    openCorners (closeCorners w) = w :=
  Function.invFunOn_eq (surjOn_openCorners hw)

/-- Opening and then closing the corners changes nothing on the half strip. -/
theorem closeCorners_openCorners {z : ℂ} (hz : z ∈ halfStrip) :
    closeCorners (openCorners z) = z :=
  injOn_openCorners (mapsTo_closeCorners (mapsTo_openCorners hz)) hz
    (openCorners_closeCorners (mapsTo_openCorners hz))

/-- The height of a point of the half strip is bounded by the size of its image. -/
theorem pi_mul_im_le_norm {z : ℂ} (hz : z ∈ halfStrip) :
    Real.pi * z.im ≤ 2 * ‖openCorners z‖ := by
  have hp : 0 ≤ Real.pi * z.im := mul_nonneg Real.pi_pos.le hz.2.2
  have hs : Real.pi * z.im ≤ Real.sinh (Real.pi * z.im) := Real.self_le_sinh_iff.2 hp
  have h0 : 0 ≤ Real.sinh (Real.pi * z.im) := Real.sinh_nonneg_iff.2 hp
  have hc : Real.sinh (Real.pi * z.im) ≤ Real.cosh (Real.pi * z.im) :=
    (Real.sinh_lt_cosh _).le
  have h1 := abs_re_le_norm (openCorners z)
  have h2 := abs_im_le_norm (openCorners z)
  rw [openCorners_re, abs_neg, abs_mul, abs_of_pos (Real.cosh_pos _)] at h1
  rw [openCorners_im, abs_mul, abs_of_nonneg h0] at h2
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * z.re)
  have key : 1 ≤ |Real.sin (Real.pi * z.re)| + |Real.cos (Real.pi * z.re)| := by
    nlinarith [abs_nonneg (Real.sin (Real.pi * z.re)), abs_nonneg (Real.cos (Real.pi * z.re)),
      Real.abs_sin_le_one (Real.pi * z.re), Real.abs_cos_le_one (Real.pi * z.re),
      sq_abs (Real.sin (Real.pi * z.re)), sq_abs (Real.cos (Real.pi * z.re))]
  nlinarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (Real.cos (Real.pi * z.re))),
    mul_le_mul_of_nonneg_right key h0]

/-- The half strip is closed. -/
theorem isClosed_halfStrip : IsClosed halfStrip :=
  (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter (isClosed_le continuous_const
      continuous_im))

/-- The inverse of the map that opens the corners is continuous on the half plane. -/
theorem continuousOn_closeCorners : ContinuousOn closeCorners upperPlane := by
  intro w hw
  set b : ℝ := 2 * (‖w‖ + 1) / Real.pi with hb
  set K : Set ℂ := halfStrip ∩ {z : ℂ | z.im ≤ b}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_halfStrip.inter (isClosed_le continuous_im continuous_const))
      ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨1 + b, ?_⟩)
    rintro z ⟨⟨h0, h1, h2⟩, h3⟩
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg h0, abs_of_nonneg h2]
    exact add_le_add h1 h3
  refine hKc.tendsto_nhds_of_unique_mapClusterPt ?_ fun z hz hcl => ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds w one_pos)] with v hv hvw
    refine ⟨mapsTo_closeCorners hv, ?_⟩
    have h := pi_mul_im_le_norm (mapsTo_closeCorners hv)
    rw [openCorners_closeCorners hv] at h
    have hn : ‖v‖ ≤ ‖w‖ + 1 := by
      have := norm_le_norm_add_norm_sub' v w
      rw [mem_closedBall_iff_norm] at hvw
      linarith
    show (closeCorners v).im ≤ b
    rw [hb, le_div_iff₀ Real.pi_pos]
    linarith
  · have h1 : MapClusterPt (openCorners z) (𝓝[upperPlane] w) (openCorners ∘ closeCorners) :=
      hcl.continuousAt_comp (contDiff_openCorners (n := ∞)).continuous.continuousAt
    have h2 : Tendsto (openCorners ∘ closeCorners) (𝓝[upperPlane] w) (𝓝 w) :=
      (tendsto_id'.2 nhdsWithin_le_nhds).congr'
        (eventually_of_mem self_mem_nhdsWithin fun v hv => (openCorners_closeCorners hv).symm)
    have h3 : openCorners z = w := by
      by_contra hne
      exact (h1.clusterPt.mono h2).ne (disjoint_nhds_nhds.2 hne).eq_bot
    rw [← h3, closeCorners_openCorners hz.1]

/-- The derivative of the map that opens the corners is not zero away from the corners. -/
theorem sin_pi_mul_ne_zero {z : ℂ} (hz : z ∈ halfStrip) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    Complex.sin (Real.pi * z) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hz' : z = k := mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (hk.trans (mul_comm _ _))
  subst hz'
  obtain ⟨a, b, -⟩ := hz
  simp only [intCast_re] at a b
  have hk' : k = 0 ∨ k = 1 := by
    have : (0 : ℤ) ≤ k := by exact_mod_cast a
    have : k ≤ (1 : ℤ) := by exact_mod_cast b
    omega
  rcases hk' with rfl | rfl <;> simp at h0 h1

/-- The map that opens the corners takes `0` to `-1`. -/
theorem openCorners_zero : openCorners 0 = -1 := by simp [openCorners]

/-- The map that opens the corners takes `1` to `1`. -/
theorem openCorners_one : openCorners 1 = 1 := by simp [openCorners]

/-- The inverse is smooth on the half plane away from the images of the corners. -/
theorem contDiffWithinAt_closeCorners {w : ℂ} (hw : w ∈ upperPlane) (h0 : w ≠ -1) (h1 : w ≠ 1) :
    ContDiffWithinAt ℝ ∞ closeCorners upperPlane w := by
  set z := closeCorners w with hzdef
  have hzw : openCorners z = w := openCorners_closeCorners hw
  have hz := mapsTo_closeCorners hw
  have hne : (Real.pi : ℂ) * Complex.sin (Real.pi * z) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (sin_pi_mul_ne_zero hz
      (fun e => h0 (by rw [← hzw, show z = 0 from e, openCorners_zero]))
      (fun e => h1 (by rw [← hzw, show z = 1 from e, openCorners_one])))
  let L : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne)).restrictScalars ℝ
  have hL : HasFDerivAt openCorners (L : ℂ →L[ℝ] ℂ) z := by
    refine ((hasStrictDerivAt_openCorners z).hasStrictFDerivAt.restrictScalars ℝ).hasFDerivAt
      |>.congr_fderiv ?_
    ext v
    simp [L]
  have hcd : ContDiffAt ℝ ∞ openCorners z := contDiff_openCorners.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg := (hcd.to_localInverse hL hn).contDiffWithinAt (s := upperPlane)
  rw [hzw] at hg
  refine hg.congr_of_eventuallyEq ?_ ?_
  · have hev : ∀ᶠ v in 𝓝[upperPlane] w,
        closeCorners v ∈ (hcd.toOpenPartialHomeomorph openCorners hL hn).source :=
      (continuousOn_closeCorners w hw).tendsto.eventually
        ((hcd.toOpenPartialHomeomorph openCorners hL hn).open_source.mem_nhds
          (hcd.mem_toOpenPartialHomeomorph_source hL hn))
    filter_upwards [hev, self_mem_nhdsWithin] with v hv hv'
    rw [ContDiffAt.localInverse]
    conv_rhs => rw [← openCorners_closeCorners hv']
    exact ((hcd.toOpenPartialHomeomorph openCorners hL hn).left_inv hv).symm
  · rw [← hzw, hcd.localInverse_apply_image hL hn]
    exact closeCorners_openCorners hz

end OpenClosedTFT
