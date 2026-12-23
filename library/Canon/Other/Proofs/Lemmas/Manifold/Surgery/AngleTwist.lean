import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A turn of the plane which joins the identity to a twist

A circle-valued function of a punctured plane is built which is trivial below and on both sides
of a small neighbourhood of the origin, is the profile of a twist above it, and is the inverse of
the phase close to the origin. Turning the fibres of a solid torus by it interpolates, off the
core, between the identity and a twist of the transverse annulus.

## Main results

* `Canon.AngleTwist.contMDiffAt_angleTwist`
* `Canon.AngleTwist.angleTwist_of_abs_re`, `angleTwist_of_im_le`, `angleTwist_of_im_ge`
* `Canon.AngleTwist.angleTwist_of_norm_le`
-/

noncomputable section

open Real Complex Set Filter
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace Canon.AngleTwist

/-- The profile of a twist of an annulus with transverse coordinate `r`. -/
def annulusTwist (r : ℝ) : Circle := Circle.exp (2 * π * Band.step r)

/-- The cutoff which is `1` up to `1/4` and `0` from `1/2`. -/
def cutoff (r : ℝ) : ℝ := 1 - smoothTransition (4 * r - 1)

/-- A positive height which is `s` up to `1/2` and `1` from `1`. -/
def height (s : ℝ) : ℝ :=
  s * (1 - smoothTransition (2 * s - 1)) + smoothTransition (2 * s - 1)

/-- The angle above the horizontal axis, in turns. -/
def upperAngle (x : ℂ) : ℝ :=
  (1 - cutoff ‖x‖) * Band.step (x.re / height x.im) +
    cutoff ‖x‖ * (1 / 2 - arg (-(I * x)) / (2 * π))

/-- The turn at a point of the punctured plane. -/
def angleTwist (x : ℂ) : Circle :=
  if 0 < x.im then Circle.exp (2 * π * upperAngle x)
  else Circle.exp (-(cutoff ‖x‖ * arg (I * x)))

/-- Left of the annulus the profile is trivial. -/
lemma step_of_le {r : ℝ} (h : r ≤ -(1 / 2)) : Band.step r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- Right of the annulus the profile has made one turn. -/
lemma step_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : Band.step r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- Outside the annulus the profile is trivial. -/
lemma annulusTwist_eq_one {r : ℝ} (h : 1 / 2 ≤ |r|) : annulusTwist r = 1 := by
  rcases le_abs'.1 h with h | h
  · simp [annulusTwist, step_of_le h]
  · simp [annulusTwist, step_of_ge h, Circle.exp_two_pi]

/-- Up to `1/4` the cutoff is `1`. -/
lemma cutoff_of_le {r : ℝ} (h : r ≤ 1 / 4) : cutoff r = 1 := by
  simp [cutoff, smoothTransition.zero_of_nonpos (x := 4 * r - 1) (by linarith)]

/-- From `1/2` the cutoff vanishes. -/
lemma cutoff_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : cutoff r = 0 := by
  simp [cutoff, smoothTransition.one_of_one_le (x := 4 * r - 1) (by linarith)]

/-- Low heights are unchanged. -/
lemma height_of_le {s : ℝ} (h : s ≤ 1 / 2) : height s = s := by
  simp [height, smoothTransition.zero_of_nonpos (x := 2 * s - 1) (by linarith)]

/-- High heights become `1`. -/
lemma height_of_ge {s : ℝ} (h : 1 ≤ s) : height s = 1 := by
  simp [height, smoothTransition.one_of_one_le (x := 2 * s - 1) (by linarith)]

/-- Above the axis the height is positive. -/
lemma height_pos {s : ℝ} (h : 0 < s) : 0 < height s := by
  have h0 := smoothTransition.nonneg (2 * s - 1)
  have h1 := smoothTransition.le_one (2 * s - 1)
  unfold height
  rcases h0.eq_or_lt with e | e
  · rw [← e]; simpa
  · nlinarith

/-- The height is at most `1`. -/
lemma height_le_one (s : ℝ) : height s ≤ 1 := by
  rcases le_or_gt 1 s with hs | hs
  · exact (height_of_ge hs).le
  · have := smoothTransition.nonneg (2 * s - 1)
    have := smoothTransition.le_one (2 * s - 1)
    unfold height
    nlinarith

/-- The angle is smooth in the open upper half plane. -/
lemma contDiffAt_upperAngle {x : ℂ} (hx : 0 < x.im) : ContDiffAt ℝ ∞ upperAngle x := by
  have hne : x ≠ 0 := fun h => by simp [h] at hx
  have hcut : ContDiffAt ℝ ∞ (fun y : ℂ => cutoff ‖y‖) x :=
    contDiffAt_const.sub (smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul (contDiffAt_norm ℝ hne)).sub contDiffAt_const))
  have hσ : ContDiffAt ℝ ∞ (fun y : ℂ => smoothTransition (2 * y.im - 1)) x :=
    smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul imCLM.contDiff.contDiffAt).sub contDiffAt_const)
  have hh : ContDiffAt ℝ ∞ (fun y : ℂ => height y.im) x :=
    (imCLM.contDiff.contDiffAt.mul (contDiffAt_const.sub hσ)).add hσ
  have hmem : -(I * x) ∈ slitPlane := mem_slitPlane_iff.2 (.inl (by simpa using hx))
  have harg : ContDiffAt ℝ ∞ (fun y : ℂ => arg (-(I * y))) x := by
    simp only [← log_im]
    exact imCLM.contDiff.contDiffAt.comp x (((contDiffAt_log hmem).restrict_scalars ℝ).comp x
      (contDiffAt_const.mul contDiffAt_id).neg)
  exact ((contDiffAt_const.sub hcut).mul (Band.contDiff_step.contDiffAt.comp x
    (reCLM.contDiff.contDiffAt.div hh (height_pos hx).ne'))).add
      (hcut.mul (contDiffAt_const.sub (harg.div_const _)))

/-- Beside the origin the two formulas agree. -/
lemma angleTwist_eq_lower {x : ℂ} (hs : x.im ≤ 1 / 2) (hr : x.im ≤ 2 * |x.re|) :
    angleTwist x = Circle.exp (-(cutoff ‖x‖ * arg (I * x))) := by
  unfold angleTwist
  split_ifs with h
  · have hd : ∀ r, x.im ≤ 2 * r → 1 / 2 ≤ r / height x.im := fun r hr => by
      rw [height_of_le hs, le_div_iff₀ h]; linarith
    rcases lt_trichotomy x.re 0 with hneg | h0 | hpos
    · have e : arg (-(I * x)) = arg (I * x) + π :=
        arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hneg)
      have hst : Band.step (x.re / height x.im) = 0 := step_of_le (by
        have := hd (-x.re) (by rw [abs_of_neg hneg] at hr; exact hr)
        rw [neg_div] at this
        linarith)
      rw [upperAngle, hst, e]
      congr 1
      field_simp
      ring
    · rw [h0] at hr; simp at hr; linarith
    · have e : arg (-(I * x)) = arg (I * x) - π :=
        arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hpos)
      have hst : Band.step (x.re / height x.im) = 1 :=
        step_of_ge (hd _ (by rw [abs_of_pos hpos] at hr; exact hr))
      rw [upperAngle, hst, e, show 2 * π * ((1 - cutoff ‖x‖) * 1 + cutoff ‖x‖ *
          (1 / 2 - (arg (I * x) - π) / (2 * π))) = -(cutoff ‖x‖ * arg (I * x)) + 2 * π by
        field_simp; ring, Circle.exp_add_two_pi]
  · rfl

/-- The turn is smooth off the origin. -/
theorem contMDiffAt_angleTwist {x : ℂ} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ angleTwist x := by
  by_cases h : 0 < x.im
  · refine (contMDiff_circleExp.contMDiffAt.comp x
      ((contDiffAt_const (c := 2 * π)).mul
        (contDiffAt_upperAngle h)).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_im).mem_nhds h] with y (hy : 0 < y.im)
    exact if_pos hy
  · push Not at h
    have hre : x.re ≠ 0 ∨ x.im < 0 := by
      rcases h.eq_or_lt with e | e
      · exact .inl fun h0 => hx (Complex.ext h0 e)
      · exact .inr e
    have hmem : I * x ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases hre with hr | hi
      · exact .inr (by simpa using hr)
      · exact .inl (by simpa using hi)
    have hcut : ContDiffAt ℝ ∞ (fun y : ℂ => cutoff ‖y‖) x :=
      contDiffAt_const.sub (smoothTransition.contDiff.contDiffAt.comp x
        ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).sub contDiffAt_const))
    have harg : ContDiffAt ℝ ∞ (fun y : ℂ => arg (I * y)) x := by
      simp only [← log_im]
      exact imCLM.contDiff.contDiffAt.comp x (((contDiffAt_log hmem).restrict_scalars ℝ).comp x
        (contDiffAt_const.mul contDiffAt_id))
    refine (contMDiff_circleExp.contMDiffAt.comp x
      (hcut.mul harg).neg.contMDiffAt).congr_of_eventuallyEq ?_
    have hnhds : ∀ᶠ y in 𝓝 x, y.im < 1 / 2 ∧ y.im < 2 * |y.re| ∨ y.im < 0 := by
      rcases hre with hr | hi
      · filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds
            (show x.im < 1 / 2 by linarith),
          (isOpen_lt continuous_im (continuous_const.mul continuous_re.abs)).mem_nhds
            (show x.im < 2 * |x.re| by linarith [abs_pos.2 hr])] with y h1 h2
        exact .inl ⟨h1, h2⟩
      · filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hi] with y hy
        exact .inr hy
    filter_upwards [hnhds] with y hy
    rcases hy with ⟨h1, h2⟩ | hneg
    · exact angleTwist_eq_lower h1.le h2.le
    · exact if_neg (not_lt.2 hneg.le)

/-- On both sides of the annulus the turn is trivial. -/
theorem angleTwist_of_abs_re {x : ℂ} (h : 1 / 2 ≤ |x.re|) : angleTwist x = 1 := by
  have hc : cutoff ‖x‖ = 0 := cutoff_of_ge (h.trans (abs_re_le_norm x))
  unfold angleTwist
  split_ifs with hi
  · have : 1 / 2 ≤ |x.re / height x.im| := by
      rw [abs_div, abs_of_pos (height_pos hi), le_div_iff₀ (height_pos hi)]
      linarith [height_le_one x.im]
    simpa [upperAngle, hc, annulusTwist] using annulusTwist_eq_one this
  · simp [hc]

/-- Below the annulus the turn is trivial. -/
theorem angleTwist_of_im_le {x : ℂ} (h : x.im ≤ -(1 / 2)) : angleTwist x = 1 := by
  have hc : cutoff ‖x‖ = 0 :=
    cutoff_of_ge ((le_abs'.2 (.inl h)).trans (abs_im_le_norm x))
  rw [angleTwist, if_neg (by linarith), hc]
  simp

/-- Above the annulus the turn is the profile of the twist. -/
theorem angleTwist_of_im_ge {x : ℂ} (h : 1 ≤ x.im) : angleTwist x = annulusTwist x.re := by
  have hc : cutoff ‖x‖ = 0 :=
    cutoff_of_ge (by linarith [im_le_norm x])
  rw [angleTwist, if_pos (by linarith), upperAngle, hc, height_of_ge h]
  simp [annulusTwist]

/-- Close to the origin the turn undoes the phase of `i x`. -/
theorem angleTwist_of_norm_le {x : ℂ} (hx : x ≠ 0) (h : ‖x‖ ≤ 1 / 4) :
    angleTwist x = (Circle.exp (arg (I * x)))⁻¹ := by
  have hc : cutoff ‖x‖ = 1 := cutoff_of_le h
  unfold angleTwist
  split_ifs with hi
  · rw [upperAngle, hc, show 2 * π * ((1 - 1) * Band.step (x.re / height x.im) +
      1 * (1 / 2 - arg (-(I * x)) / (2 * π))) = π - arg (-(I * x)) by field_simp; ring,
      ← Circle.exp_neg, Circle.exp_eq_exp]
    have e := Complex.arg_neg_coe_angle (mul_ne_zero I_ne_zero hx)
    rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
    obtain ⟨m, hm⟩ := e
    exact ⟨-m, by push_cast; linarith⟩
  · rw [hc, one_mul, Circle.exp_neg]

end Canon.AngleTwist
