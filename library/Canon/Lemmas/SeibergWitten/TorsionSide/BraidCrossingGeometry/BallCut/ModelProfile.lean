/-
The profiles of the model of a box as the sum at two balls.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SphereChart
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Real.Sign

/-!
# The profiles of the sum model

In sphere coordinates `(c + i S, η)` a point is given by the latitude `x = S / ρ`,
`ρ = (‖η‖² + c²)^(1/2)`, and the direction `u = η / (ρ + c)` with share `ν = c / ρ` of the north.
The model multiplies `x` by the gain, which is `1 / ν` near the north and constant from the
equator on, blends it into `2` for large `x`, and turns the product `f` into an angle, the arc
tangent of `f` continued by a logarithm, so that the inversion `f ↦ - F² / f` subtracts a full
turn.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.axisGain`, `BallCut.spread`: the gain and the latitude.
* `SeibergWitten.TorsionSide.BallCut.turnAngle`: the angle.

## Main results

* `SeibergWitten.TorsionSide.BallCut.bijective_spread`, `BallCut.bijective_turnAngle`: they are
  increasing bijections.
* `SeibergWitten.TorsionSide.BallCut.turnAngle_inversion`: the inversion subtracts a turn.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The identity below `1 / 64`, `1 / 32` above it. -/
def gainShift (t : ℝ) : ℝ :=
  t + Real.smoothTransition ((t - 1 / 64) / (1 / 64)) * (1 / 32 - t)

theorem gainShift_of_le {t : ℝ} (ht : t ≤ 1 / 64) : gainShift t = t := by
  rw [gainShift, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), zero_mul, add_zero]

theorem gainShift_of_ge {t : ℝ} (ht : 1 / 32 ≤ t) : gainShift t = 1 / 32 := by
  rw [gainShift, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

theorem contDiff_gainShift : ContDiff ℝ ∞ gainShift :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_const.sub contDiff_id))

theorem monotone_gainShift : Monotone gainShift := by
  intro a b hab
  rcases le_or_gt (1 / 32) b with hb | hb
  · rw [gainShift_of_ge hb]
    rcases le_or_gt (1 / 32) a with ha | ha
    · rw [gainShift_of_ge ha]
    · have h1 := Real.smoothTransition.le_one ((a - 1 / 64) / (1 / 64))
      simp only [gainShift]
      nlinarith
  · have h1 : Real.smoothTransition ((a - 1 / 64) / (1 / 64)) ≤
        Real.smoothTransition ((b - 1 / 64) / (1 / 64)) :=
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
    have h2 := Real.smoothTransition.le_one ((b - 1 / 64) / (1 / 64))
    have h3 := Real.smoothTransition.nonneg ((a - 1 / 64) / (1 / 64))
    simp only [gainShift]
    nlinarith

/-- The gain at a share of the north: its inverse near `1`, constant from the equator on. -/
def axisGain (ν : ℝ) : ℝ :=
  if ν < 1 / 2 then 33 / 32 else 1 + gainShift (1 / ν - 1)

theorem axisGain_of_le {ν : ℝ} (hν : ν ≤ 32 / 33) : axisGain ν = 33 / 32 := by
  rw [axisGain]
  split_ifs with h
  · rfl
  · have h0 : 0 < ν := by linarith
    rw [gainShift_of_ge (by rw [le_sub_iff_add_le, le_div_iff₀ h0]; linarith)]
    norm_num

theorem axisGain_of_ge {ν : ℝ} (hν : 64 / 65 ≤ ν) : axisGain ν = 1 / ν := by
  have h0 : 0 < ν := by linarith
  rw [axisGain, if_neg (by linarith),
    gainShift_of_le (by rw [sub_le_iff_le_add, div_le_iff₀ h0]; linarith)]
  ring

theorem axisGain_eventually {ν : ℝ} (hν : ν < 32 / 33) : axisGain =ᶠ[𝓝 ν] fun _ => 33 / 32 := by
  filter_upwards [Iio_mem_nhds hν] with y hy using axisGain_of_le (le_of_lt hy)

theorem contDiff_axisGain : ContDiff ℝ ∞ axisGain := contDiff_iff_contDiffAt.2 fun ν => by
  rcases lt_or_ge ν (32 / 33) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (axisGain_eventually h)
  · have hne : ν ≠ 0 := by linarith
    have hdiv : ContDiffAt ℝ ∞ (fun y : ℝ => 1 / y - 1) ν :=
      (contDiffAt_const.div contDiffAt_id hne).sub contDiffAt_const
    refine ((contDiffAt_const (c := (1 : ℝ))).add (ContDiffAt.comp (g := gainShift) ν
      contDiff_gainShift.contDiffAt hdiv)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) / 2 < ν by linarith)] with y hy
    exact if_neg (not_lt.2 (le_of_lt hy))

theorem antitone_axisGain : Antitone axisGain := by
  intro a b hab
  rcases lt_or_ge a (1 / 2) with ha | ha
  · rw [axisGain_of_le (show a ≤ 32 / 33 by linarith)]
    rcases le_or_gt b (32 / 33) with hb | hb
    · rw [axisGain_of_le hb]
    · rw [axisGain, if_neg (by linarith), ← axisGain_of_le (le_refl (32 / 33 : ℝ)), axisGain,
        if_neg (by norm_num)]
      exact add_le_add le_rfl (monotone_gainShift (sub_le_sub_right
        (one_div_le_one_div_of_le (by norm_num) hb.le) _))
  · rw [axisGain, axisGain, if_neg (by linarith), if_neg (not_lt.2 ha)]
    exact add_le_add le_rfl (monotone_gainShift (sub_le_sub_right
      (one_div_le_one_div_of_le (by linarith) hab) _))

theorem axisGain_mem {ν : ℝ} (hν : ν ≤ 1) : axisGain ν ∈ Icc 1 (33 / 32 : ℝ) := by
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = axisGain 1 := by rw [axisGain_of_ge (by norm_num)]; norm_num
      _ ≤ axisGain ν := antitone_axisGain hν
  · rcases le_or_gt ν (32 / 33) with h | h
    · rw [axisGain_of_le h]
    · exact (antitone_axisGain h.le).trans_eq (axisGain_of_le le_rfl)

/-- The latitude times the gain, blended into twice it. -/
def spread (g x : ℝ) : ℝ :=
  x * ((1 - Real.smoothTransition ((x ^ 2 - 16) / 48)) * g +
    2 * Real.smoothTransition ((x ^ 2 - 16) / 48))

theorem contDiff_spread : ContDiff ℝ ∞ (Function.uncurry spread) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition ((p.2 ^ 2 - 16) / 48) :=
    Real.smoothTransition.contDiff.comp (((contDiff_snd.pow 2).sub contDiff_const).div_const _)
  exact contDiff_snd.mul (((contDiff_const.sub hs).mul contDiff_fst).add (contDiff_const.mul hs))

theorem spread_neg (g x : ℝ) : spread g (-x) = -spread g x := by
  simp only [spread, neg_sq]
  ring

theorem spread_of_le {g x : ℝ} (hx : |x| ≤ 4) : spread g x = x * g := by
  have h : x ^ 2 ≤ 16 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [spread, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem spread_of_ge {g x : ℝ} (hx : 8 ≤ |x|) : spread g x = 2 * x := by
  have h : 64 ≤ x ^ 2 := by nlinarith [sq_abs x]
  rw [spread, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

theorem deriv_spread_pos {g : ℝ} (hg : 0 < g) (hg2 : g ≤ 2) (x : ℝ) : 0 < deriv (spread g) x := by
  set a := Real.smoothTransition ((x ^ 2 - 16) / 48)
  set a' := deriv Real.smoothTransition ((x ^ 2 - 16) / 48)
  have ha : HasDerivAt (fun y => Real.smoothTransition ((y ^ 2 - 16) / 48))
      (a' * (2 * x / 48)) x := by
    simpa [Function.comp_def] using ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) _).hasDerivAt.comp x ((((hasDerivAt_id x).fun_pow 2).sub_const 16).div_const 48)
  have h : HasDerivAt (spread g) ((1 - a) * g + 2 * a + x * (a' * (2 * x / 48) * (2 - g))) x := by
    refine ((hasDerivAt_id x).mul (((ha.const_sub 1).mul_const g).add (ha.const_mul 2))).congr_deriv
      ?_
    simp only [a, id, Pi.add_apply]
    ring
  rw [h.deriv]
  have h0 := Real.smoothTransition.nonneg ((x ^ 2 - 16) / 48)
  have h1 := Real.smoothTransition.le_one ((x ^ 2 - 16) / 48)
  have h2 : 0 ≤ x * (a' * (2 * x / 48) * (2 - g)) := by
    have ha' : 0 ≤ a' := Real.smoothTransition.monotone.deriv_nonneg
    rw [show x * (a' * (2 * x / 48) * (2 - g)) = a' * (2 - g) * (x ^ 2 / 24) by ring]
    exact mul_nonneg (mul_nonneg ha' (sub_nonneg.2 hg2)) (by positivity)
  have h3 : 0 < (1 - a) * g + 2 * a := by
    rcases h0.eq_or_lt with h | h
    · rw [show a = 0 from h.symm]; linarith
    · nlinarith
  linarith

theorem strictMono_spread {g : ℝ} (hg : 0 < g) (hg2 : g ≤ 2) : StrictMono (spread g) :=
  strictMono_of_deriv_pos (deriv_spread_pos hg hg2)

theorem bijective_spread {g : ℝ} (hg : 0 < g) (hg2 : g ≤ 2) : Function.Bijective (spread g) := by
  refine ⟨(strictMono_spread hg hg2).injective, fun y => ?_⟩
  have hc : Continuous (spread g) :=
    (contDiff_spread.comp (contDiff_const.prodMk contDiff_id)).continuous
  set b := 8 + |y|
  have hb : 8 ≤ |b| := by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg y]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -b ≤ b by linarith [abs_nonneg y])
    hc.continuousOn (show y ∈ Icc (spread g (-b)) (spread g b) by
      rw [spread_neg, spread_of_ge hb]
      obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |y|)
      constructor <;> linarith [abs_nonneg y])
  exact ⟨x, hx⟩

/-- The angle of a spread latitude, for the radius `R` of the shells. -/
def turnAngle (R f : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((|f| - R) / R)) * Real.arctan f +
    Real.smoothTransition ((|f| - R) / R) *
      (Real.sign f * (Real.log f - Real.log R + Real.pi / 2))

theorem turnAngle_neg (R f : ℝ) : turnAngle R (-f) = -turnAngle R f := by
  simp only [turnAngle, abs_neg, Real.arctan_neg, Real.log_neg_eq_log]
  rcases lt_trichotomy f 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_pos (show 0 < -f by linarith)]; ring
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_neg (show -f < 0 by linarith)]; ring

theorem turnAngle_of_le {R f : ℝ} (hR : 0 < R) (hf : |f| ≤ R) : turnAngle R f = Real.arctan f := by
  rw [turnAngle, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)]
  ring

theorem turnAngle_of_ge {R f : ℝ} (hR : 0 < R) (hf : 2 * R ≤ f) :
    turnAngle R f = Real.log f - Real.log R + Real.pi / 2 := by
  rw [turnAngle, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ hR, abs_of_pos (by linarith : 0 < f)]; linarith),
    Real.sign_of_pos (by linarith)]
  ring

theorem contDiff_turnAngle {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (turnAngle R) := by
  refine contDiff_iff_contDiffAt.2 fun f => ?_
  rcases lt_or_ge |f| R with h | h
  · refine Real.contDiff_arctan.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
    exact turnAngle_of_le hR (le_of_lt hy)
  · have h0 : f ≠ 0 := fun e => by rw [e, abs_zero] at h; linarith
    have hst : ContDiffAt ℝ ∞ (fun y => Real.smoothTransition ((|y| - R) / R)) f :=
      Real.smoothTransition.contDiffAt.comp f (((contDiffAt_abs h0).sub contDiffAt_const).div_const R)
    have hsign : ContDiffAt ℝ ∞ Real.sign f := by
      rcases lt_or_gt_of_ne h0 with hf | hf
      · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hf] with y hy using Real.sign_of_neg hy
      · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hf] with y hy using Real.sign_of_pos hy
    exact ((contDiffAt_const.sub hst).mul Real.contDiff_arctan.contDiffAt).add
      (hst.mul (hsign.mul (((Real.contDiffAt_log.2 h0).sub contDiffAt_const).add contDiffAt_const)))

theorem deriv_turnAngle_pos_of_pos {R f : ℝ} (hR : 0 < R) (hf : 0 < f) :
    0 < deriv (turnAngle R) f := by
  rcases lt_or_ge f R with h | h
  · rw [EventuallyEq.deriv_eq (f := Real.arctan) ?_, Real.deriv_arctan]
    · positivity
    filter_upwards [Ioo_mem_nhds hf h] with y hy
    exact turnAngle_of_le hR (by rw [abs_of_pos hy.1]; exact hy.2.le)
  set a := Real.smoothTransition ((f - R) / R)
  set a' := deriv Real.smoothTransition ((f - R) / R)
  have ha : HasDerivAt (fun y => Real.smoothTransition ((y - R) / R)) (a' * (1 / R)) f :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp f
      (((hasDerivAt_id f).sub_const R).div_const R)
  have hB : HasDerivAt (fun y => Real.log y - Real.log R + Real.pi / 2) f⁻¹ f :=
    ((Real.hasDerivAt_log hf.ne').sub_const _).add_const _
  have hd : HasDerivAt (turnAngle R) (-(a' * (1 / R)) * Real.arctan f +
      (1 - a) * (1 / (1 + f ^ 2)) +
      (a' * (1 / R) * (Real.log f - Real.log R + Real.pi / 2) + a * f⁻¹)) f := by
    refine ((((ha.const_sub 1).fun_mul (Real.hasDerivAt_arctan f)).fun_add
      (ha.fun_mul hB))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hf] with y hy
    rw [turnAngle, abs_of_pos (mem_Ioi.1 hy), Real.sign_of_pos (mem_Ioi.1 hy), one_mul]
  rw [hd.deriv]
  have hlog : Real.log R ≤ Real.log f := Real.log_le_log hR h
  have hgap := Real.arctan_lt_pi_div_two f
  have ha0 := Real.smoothTransition.nonneg ((f - R) / R)
  have ha1 := Real.smoothTransition.le_one ((f - R) / R)
  have h1 : 0 ≤ a' * (1 / R) * (Real.log f - Real.log R + Real.pi / 2 - Real.arctan f) :=
    mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity))
      (by linarith)
  have h2 : 0 < (1 - a) * (1 / (1 + f ^ 2)) + a * f⁻¹ := by
    rcases ha0.eq_or_lt with h0 | h0
    · rw [show a = 0 from h0.symm]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      positivity
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha1) (by positivity))
        (mul_pos h0 (inv_pos.2 hf))
  linarith

theorem deriv_turnAngle_pos {R : ℝ} (hR : 0 < R) (f : ℝ) : 0 < deriv (turnAngle R) f := by
  rcases lt_trichotomy f 0 with h | rfl | h
  · have he : (fun y => -turnAngle R (-y)) = turnAngle R :=
      funext fun y => by rw [turnAngle_neg, neg_neg]
    rw [← he, deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact deriv_turnAngle_pos_of_pos hR (show 0 < -f by linarith)
  · rw [EventuallyEq.deriv_eq (f := Real.arctan) ?_, Real.deriv_arctan]
    · norm_num
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |(0 : ℝ)| < R by simpa)] with y hy
    exact turnAngle_of_le hR (le_of_lt hy)
  · exact deriv_turnAngle_pos_of_pos hR h

theorem strictMono_turnAngle {R : ℝ} (hR : 0 < R) : StrictMono (turnAngle R) :=
  strictMono_of_deriv_pos (deriv_turnAngle_pos hR)

theorem bijective_turnAngle {R : ℝ} (hR : 0 < R) : Function.Bijective (turnAngle R) := by
  refine ⟨(strictMono_turnAngle hR).injective, fun y => ?_⟩
  set b := 2 * R * Real.exp |y|
  have he : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
  have hb : 2 * R ≤ b := le_mul_of_one_le_right (by linarith) he
  have hlog : |y| ≤ turnAngle R b := by
    rw [turnAngle_of_ge hR hb, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul two_ne_zero hR.ne', Real.log_exp]
    linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2), Real.pi_pos]
  obtain ⟨f, -, hf⟩ := intermediate_value_Icc (show -b ≤ b by linarith)
    (contDiff_turnAngle hR).continuous.continuousOn
    (show y ∈ Icc (turnAngle R (-b)) (turnAngle R b) by
      rw [turnAngle_neg]
      exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
  exact ⟨f, hf⟩

/-- The radius of the shells, where the angle is half a turn. -/
def shellRadius (R : ℝ) : ℝ :=
  R * Real.exp (Real.pi / 2)

theorem two_mul_le_shellRadius {R : ℝ} (hR : 0 < R) : 2 * R ≤ shellRadius R := by
  rw [shellRadius, mul_comm 2 R]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  linarith [Real.add_one_le_exp (Real.pi / 2), Real.two_le_pi]

theorem turnAngle_shellRadius {R : ℝ} (hR : 0 < R) : turnAngle R (shellRadius R) = Real.pi := by
  rw [turnAngle_of_ge hR (two_mul_le_shellRadius hR), shellRadius,
    Real.log_mul hR.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- **The inversion in the shells subtracts a turn.** -/
theorem turnAngle_inversion {R f : ℝ} (hR : 0 < R) (hf : 2 * R ≤ f)
    (hf' : 2 * R ≤ shellRadius R ^ 2 / f) :
    turnAngle R (-(shellRadius R ^ 2 / f)) = turnAngle R f - 2 * Real.pi := by
  have h0 : 0 < f := by linarith
  rw [turnAngle_neg, turnAngle_of_ge hR hf, turnAngle_of_ge hR hf',
    Real.log_div (by rw [shellRadius]; positivity) h0.ne', Real.log_pow, shellRadius,
    Real.log_mul hR.ne' (Real.exp_ne_zero _), Real.log_exp]
  push_cast
  ring

end SeibergWitten.TorsionSide.BallCut

end
