/-
The isometries and the geodesics of the hyperbolic plane.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Isometries and geodesics of the upper half-plane

An isometry of the upper half-plane is given by an element of `SL(2, ℝ)` or by one composed with
the reflection `z ↦ -conj z`, and a geodesic line that comes from infinity is vertical.

* `Teichmuller.exists_eq_smul_or_smul_mirror`: the isometries.
* `Teichmuller.geodesic_re_im`: the geodesics from infinity.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The reflection in the imaginary axis. -/
def mirror (z : ℍ) : ℍ := ⟨⟨-z.re, z.im⟩, z.im_pos⟩

/-- The reflection is an involution. -/
theorem mirror_mirror (z : ℍ) : mirror (mirror z) = z :=
  UpperHalfPlane.ext (Complex.ext (neg_neg z.re) rfl)

/-- The reflection changes the sign of the real part. -/
theorem mirror_re (z : ℍ) : (mirror z).re = -z.re := rfl

/-- The reflection keeps the height. -/
theorem mirror_im (z : ℍ) : (mirror z).im = z.im := rfl

/-- The reflection turns a translation round. -/
theorem mirror_vadd (t : ℝ) (z : ℍ) : mirror (t +ᵥ z) = (-t) +ᵥ mirror z :=
  UpperHalfPlane.ext (Complex.ext (by simp [mirror]; ring) (by simp [mirror]))

/-- The square of the Euclidean distance in coordinates. -/
theorem dist_coe_sq (z w : ℍ) :
    dist (z : ℂ) w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The hyperbolic cosine of the distance in coordinates. -/
theorem cosh_dist_coord (z w : ℍ) :
    Real.cosh (dist z w) = ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) := by
  have hz := z.im_pos
  have hw := w.im_pos
  rw [cosh_dist, dist_coe_sq]
  field_simp
  ring

/-- The distance to a point of the imaginary axis. -/
theorem dist_axis_eq {z w : ℍ} (hz : z.re = 0) :
    Real.cosh (dist z w) = (w.re ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) := by
  rw [cosh_dist_coord, hz]
  ring_nf

/-- Two points of the imaginary axis at two heights fix the height and, up to sign, the real part
of any point by its two distances from them. -/
theorem re_sq_eq_and_im_eq_of_dist {a b z w : ℍ} (ha : a.re = 0) (hb : b.re = 0)
    (hab : a.im ≠ b.im) (h₁ : dist a w = dist a z) (h₂ : dist b w = dist b z) :
    w.re ^ 2 = z.re ^ 2 ∧ w.im = z.im := by
  have e₁ := congrArg Real.cosh h₁
  have e₂ := congrArg Real.cosh h₂
  rw [dist_axis_eq ha, dist_axis_eq ha,
    div_eq_div_iff (by positivity) (by positivity)] at e₁
  rw [dist_axis_eq hb, dist_axis_eq hb,
    div_eq_div_iff (by positivity) (by positivity)] at e₂
  have f₁ : (w.re ^ 2 + a.im ^ 2 + w.im ^ 2) * z.im = (z.re ^ 2 + a.im ^ 2 + z.im ^ 2) * w.im := by
    refine mul_left_cancel₀ (mul_pos two_pos a.im_pos).ne' ?_
    linear_combination e₁
  have f₂ : (w.re ^ 2 + b.im ^ 2 + w.im ^ 2) * z.im = (z.re ^ 2 + b.im ^ 2 + z.im ^ 2) * w.im := by
    refine mul_left_cancel₀ (mul_pos two_pos b.im_pos).ne' ?_
    linear_combination e₂
  have him : w.im = z.im := by
    have hne : a.im ^ 2 - b.im ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by linarith [a.im_pos, b.im_pos]) (sub_ne_zero.2 hab)
    refine (mul_left_cancel₀ hne ?_).symm
    linear_combination f₁ - f₂
  refine ⟨?_, him⟩
  rw [him] at f₁
  have := mul_right_cancel₀ z.im_pos.ne' f₁
  linarith

/-- An isometry that fixes two points of the imaginary axis is the identity or the reflection. -/
theorem eq_id_or_mirror {f : ℍ → ℍ} (hf : Isometry f) {a b : ℍ} (ha : a.re = 0) (hb : b.re = 0)
    (hab : a.im ≠ b.im) (hfa : f a = a) (hfb : f b = b) :
    (∀ z, f z = z) ∨ ∀ z, f z = mirror z := by
  have key : ∀ z, (f z).re ^ 2 = z.re ^ 2 ∧ (f z).im = z.im := fun z =>
    re_sq_eq_and_im_eq_of_dist ha hb hab
      (by conv_lhs => rw [← hfa, hf.dist_eq])
      (by conv_lhs => rw [← hfb, hf.dist_eq])
  have hcases : ∀ z, f z = z ∨ f z = mirror z := fun z => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (key z).1 with h | h
    · exact Or.inl (UpperHalfPlane.ext (Complex.ext h (key z).2))
    · exact Or.inr (UpperHalfPlane.ext (Complex.ext h (key z).2))
  by_contra h
  push Not at h
  obtain ⟨⟨z, hz⟩, w, hw⟩ := h
  have hz' := (hcases z).resolve_left hz
  have hw' := (hcases w).resolve_right hw
  have hzre : z.re ≠ 0 := fun h0 => hz (hz'.trans (UpperHalfPlane.ext
    (Complex.ext (by simp [mirror, h0]) rfl)))
  have hwre : w.re ≠ 0 := fun h0 => hw (hw'.trans (UpperHalfPlane.ext
    (Complex.ext (by simp [mirror, h0]) rfl)))
  have e := congrArg Real.cosh (hf.dist_eq z w)
  rw [hz', hw', cosh_dist_coord, cosh_dist_coord, mirror_re, mirror_im,
    div_left_inj' (by positivity)] at e
  exact mul_ne_zero hzre hwre (by linarith [e, sub_sq (-z.re) w.re, sub_sq z.re w.re])

/-- Any point can be turned about `i` onto the upper or lower part of the imaginary axis. -/
theorem exists_rot_re_eq_zero (w : ℍ) : ∃ θ : ℝ, (rot θ • w).re = 0 := by
  have hc : Continuous fun θ : ℝ => (rot θ • w).re := by
    have h : (fun θ : ℝ => (rot θ • w).re) = fun θ : ℝ => (((Real.cos θ : ℂ) * w +
        (Real.sin θ : ℂ)) / (-(Real.sin θ : ℂ) * w + (Real.cos θ : ℂ))).re :=
      funext fun θ => by rw [← coe_re, rot_smul_coe]
    rw [h]
    refine Complex.continuous_re.comp (Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_)
    have := sl2_denom_ne_zero (rot θ) w
    simpa [rot_apply] using this
  have h0 : (rot 0 • w).re = w.re := by rw [← coe_re, rot_smul_coe]; simp
  have h1 : (rot (Real.pi / 2) • w).re = -(w.re / (w.re ^ 2 + w.im ^ 2)) := by
    rw [← coe_re, rot_smul_coe]
    simp [Complex.normSq_apply]
    ring
  rcases le_total 0 w.re with h | h
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (a := 0) (b := Real.pi / 2) (by positivity)
      hc.continuousOn ⟨h1.le.trans (neg_nonpos.2 (by positivity)), h0.symm ▸ h⟩
    exact ⟨θ, hθ⟩
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (a := 0) (b := Real.pi / 2) (by positivity)
      hc.continuousOn ⟨h0.trans_le h, h1.symm ▸ neg_nonneg.2
        (div_nonpos_of_nonpos_of_nonneg h (by positivity))⟩
    exact ⟨θ, hθ⟩

/-- **The isometries of the upper half-plane.** -/
theorem exists_eq_smul_or_smul_mirror {f : ℍ → ℍ} (hf : Isometry f) :
    ∃ M : SL(2, ℝ), (∀ z, f z = M • z) ∨ ∀ z, f z = M • mirror z := by
  let two : ℍ := ⟨⟨0, 2⟩, two_pos⟩
  set s := Real.log (f UpperHalfPlane.I).im / 2
  set N := trans (f UpperHalfPlane.I).re * dil s
  have hN : N • UpperHalfPlane.I = f UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rw [coe_re, coe_re, mul_smul, trans_smul_re, dil_smul_re]
      simp
    · rw [coe_im, coe_im, mul_smul, trans_smul_im, dil_smul_im, mul_div_cancel₀ _ two_ne_zero,
        Real.exp_log (f _).im_pos]
      simp
  obtain ⟨θ, hθ⟩ := exists_rot_re_eq_zero (N⁻¹ • f two)
  have him : (rot θ • N⁻¹ • f two).im ≠ UpperHalfPlane.I.im := fun h => by
    have h0 : rot θ • N⁻¹ • f two = rot θ • UpperHalfPlane.I := by
      rw [rot_smul_I]
      exact UpperHalfPlane.ext (Complex.ext (hθ.trans (by simp)) h)
    have h2 : two = UpperHalfPlane.I :=
      hf.injective ((inv_smul_eq_iff.1 ((smul_left_cancel_iff _).1 h0)).trans hN)
    have := congrArg UpperHalfPlane.im h2
    simp [two] at this
  set a := (rot θ • N⁻¹ • f two).im with ha
  have hd : dist UpperHalfPlane.I (rot θ • N⁻¹ • f two) = dist UpperHalfPlane.I two := by
    conv_lhs => rw [← rot_smul_I θ, dist_smul, ← dist_smul N, smul_inv_smul, hN, hf.dist_eq]
  have h1 := congrArg Real.cosh hd
  have hI : UpperHalfPlane.I.re = 0 := by simp
  rw [dist_axis_eq hI, dist_axis_eq hI, hθ, div_eq_div_iff (by positivity) (by positivity)] at h1
  simp only [two, mul_one, UpperHalfPlane.I_im, ← ha] at h1
  have h1' : (a - 2) * (2 * a - 1) = 0 := by
    simp at h1
    linarith
  -- an element that fixes `i` and carries `f (2 i)` to `2 i`
  obtain ⟨R, hRI, hR2⟩ : ∃ R : SL(2, ℝ), R • UpperHalfPlane.I = UpperHalfPlane.I ∧
      R • N⁻¹ • f two = two := by
    rcases mul_eq_zero.1 h1' with h2 | h2
    · exact ⟨rot θ, rot_smul_I θ, UpperHalfPlane.ext (Complex.ext hθ (sub_eq_zero.1 h2))⟩
    · refine ⟨rot (Real.pi / 2) * rot θ, by rw [mul_smul, rot_smul_I, rot_smul_I],
        UpperHalfPlane.ext ?_⟩
      rw [mul_smul, rot_smul_coe]
      have hc : ((rot θ • N⁻¹ • f two : ℍ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * Complex.I :=
        Complex.ext (by simp [hθ]) (by simp [← ha]; linarith)
      rw [hc]
      apply Complex.ext <;> simp [two]
  have hg : Isometry fun z => R • N⁻¹ • f z :=
    (isometry_smul ℍ R).comp ((isometry_smul ℍ N⁻¹).comp hf)
  refine ⟨N * R⁻¹, ?_⟩
  rcases eq_id_or_mirror hg hI (b := two) rfl (by simp [two])
      (by simp [← hN, hRI]) hR2 with h | h
  · exact Or.inl fun z => by
      conv_rhs => rw [← h z]
      rw [mul_smul, inv_smul_smul, smul_inv_smul]
  · exact Or.inr fun z => by
      rw [← h z, mul_smul, inv_smul_smul, smul_inv_smul]

/-- **Geodesics from infinity.** A geodesic line that rises to infinity in the past is vertical,
and its height falls exponentially. -/
theorem geodesic_re_im {γ : ℝ → ℍ} (hγ : Isometry γ) (h : Tendsto γ atBot atImInfty) (t : ℝ) :
    (γ t).re = (γ 0).re ∧ (γ t).im = (γ 0).im * Real.exp (-t) := by
  have hdist : ∀ s u : ℝ, dist (γ s) (γ u) = |s - u| := fun s u => by
    rw [hγ.dist_eq, Real.dist_eq]
  have him : Tendsto (fun s => (γ s).im) atBot atTop :=
    (tendsto_comap (f := UpperHalfPlane.im)).comp h
  have hsq : Tendsto (fun s => (γ s).re ^ 2 + (γ s).im ^ 2) atBot atTop := by
    refine tendsto_atTop_mono' _ ?_ him
    filter_upwards [him.eventually_ge_atTop 1] with s hs
    nlinarith [sq_nonneg (γ s).re]
  -- the cosines of the distances from a far point compare like the reciprocals of the heights
  have key : ∀ u, Tendsto (fun s => Real.cosh (s - u) * (γ s).im /
      ((γ s).re ^ 2 + (γ s).im ^ 2)) atBot (𝓝 (1 / (2 * (γ u).im))) := by
    intro u
    have e : ∀ s, Real.cosh (s - u) * (γ s).im / ((γ s).re ^ 2 + (γ s).im ^ 2) =
        (1 / (2 * (γ u).im)) * (1 - 2 * (γ u).re * ((γ s).re / ((γ s).re ^ 2 + (γ s).im ^ 2)) +
          ((γ u).re ^ 2 + (γ u).im ^ 2) / ((γ s).re ^ 2 + (γ s).im ^ 2)) := by
      intro s
      rw [← Real.cosh_abs (s - u), ← hdist, cosh_dist_coord]
      have := (γ s).im_pos
      have := (γ u).im_pos
      field_simp
      ring
    have h0 : Tendsto (fun s => (γ s).re / ((γ s).re ^ 2 + (γ s).im ^ 2)) atBot (𝓝 0) := by
      refine squeeze_zero_norm' ?_ him.inv_tendsto_atTop
      filter_upwards with s
      have := (γ s).im_pos
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < (γ s).re ^ 2 + (γ s).im ^ 2 by
        positivity), Pi.inv_apply, ← one_div, div_le_div_iff₀ (by positivity) this]
      nlinarith [sq_nonneg (|(γ s).re| - (γ s).im), sq_abs (γ s).re,
        mul_nonneg (abs_nonneg (γ s).re) this.le]
    simp only [e]
    simpa using (((h0.const_mul (2 * (γ u).re)).const_sub 1).add
      (hsq.const_div_atTop ((γ u).re ^ 2 + (γ u).im ^ 2))).const_mul (1 / (2 * (γ u).im))
  have hlim : Tendsto (fun s => Real.cosh (s - t) / Real.cosh (s - 0)) atBot (𝓝 (Real.exp t)) := by
    have e : ∀ s : ℝ, Real.cosh (s - t) / Real.cosh (s - 0) =
        (Real.exp (2 * s - t) + Real.exp t) / (Real.exp (2 * s) + 1) := by
      intro s
      rw [sub_zero, Real.cosh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
        div_eq_div_iff (by positivity) (by positivity)]
      simp only [add_mul, mul_add, ← Real.exp_add, mul_one]
      ring_nf
    have h2 : Tendsto (fun s : ℝ => 2 * s) atBot atBot :=
      tendsto_id.const_mul_atBot (zero_lt_two' ℝ)
    simp only [e]
    simpa [Function.comp_def, sub_eq_add_neg, Pi.div_def] using
      (((Real.tendsto_exp_atBot.comp (h2.atBot_add tendsto_const_nhds)).add_const (Real.exp t)).div
        ((Real.tendsto_exp_atBot.comp h2).add_const 1) (by norm_num))
  have hquot := (key t).div (key 0) (by have := (γ 0).im_pos; positivity)
  have hsame : (1 / (2 * (γ t).im)) / (1 / (2 * (γ 0).im)) = Real.exp t := by
    refine tendsto_nhds_unique_of_eventuallyEq hquot hlim (Eventually.of_forall fun s => ?_)
    have := (γ s).im_pos
    have := Real.cosh_pos (s - 0)
    simp only [Pi.div_apply]
    field_simp
  have hy : (γ t).im = (γ 0).im * Real.exp (-t) := by
    have := (γ t).im_pos
    rw [Real.exp_neg, ← hsame]
    field_simp
  refine ⟨?_, hy⟩
  have hc := congrArg Real.cosh (hdist t 0)
  rw [sub_zero, Real.cosh_abs, cosh_dist_coord, Real.cosh_eq,
    div_eq_div_iff (by positivity) two_ne_zero, hy] at hc
  have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h0 : ((γ t).re - (γ 0).re) ^ 2 = 0 := by
    linear_combination hc / 2 + (γ 0).im ^ 2 * h1
  linarith [pow_eq_zero_iff two_ne_zero |>.1 h0]

end Teichmuller
