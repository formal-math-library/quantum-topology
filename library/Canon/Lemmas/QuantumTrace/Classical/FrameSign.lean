/-
The sign of the forward vector of a lifted frame in the upper half-plane.
-/
import Canon.Lemmas.Teichmuller.SecantLift

/-!
# The forward vector of a frame

A *frame* at the point `p` of the upper half-plane with the direction `u` is a matrix `G` of
`SL(2, ℝ)` carrying the point `i` with the upward direction to `p` with the direction `u`
(`Teichmuller.CarriesFrame G I I p u`).  Its first column is the *forward vector* of the frame:
the ratio of its two entries is the end point on the boundary of the geodesic ray issued from
`p` in the direction `u`.  The directions used with it are the secant directions
`Teichmuller.secantDir z w`, which point from `z` along the geodesic towards `w`.

## Main statements

* `Teichmuller.sl2_smul_re_mul_denom`: the real part of the image of a point under a Möbius
  transformation.
* `Teichmuller.exists_carriesFrame_I`: every point with a nonzero direction has a frame.
* `Teichmuller.CarriesFrame.apply_one_zero_ne_zero`: the lower entry of the forward vector of a
  frame vanishes only when the direction points straight up.
* `Teichmuller.CarriesFrame.exists_pos_mul_re`: the sign of the real part of the direction of a
  frame, read on its forward vector.
-/

open UpperHalfPlane Set
open scoped MatrixGroups

namespace Teichmuller

/-! ### Secant directions -/

/-- The secant direction depends continuously on its two points. -/
theorem continuous_secantDir {X : Type*} [TopologicalSpace X] {z w : X → ℍ}
    (hz : Continuous z) (hw : Continuous w) : Continuous fun x => secantDir (z x) (w x) :=
  continuousOn_univ.1 (continuousOn_secantDir hz.continuousOn hw.continuousOn)

/-! ### The real part of the image of a point under a Möbius transformation -/

/-- The squared modulus of the denominator of a Möbius transformation is positive. -/
theorem sl2_denom_sq_pos (g : SL(2, ℝ)) (w : ℍ) :
    0 < (g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0 * w.im) ^ 2 := by
  rcases eq_or_ne (g 1 0) 0 with h0 | h0
  · have hdet := sl2_det g
    rw [h0, mul_zero, sub_zero] at hdet
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    rw [h0]
    simp only [zero_mul, zero_add]
    positivity
  · have := mul_ne_zero h0 w.im_pos.ne'
    positivity

/-- The real part of the image of a point under a Möbius transformation, times the squared
modulus of the denominator. -/
theorem sl2_smul_re_mul_denom (g : SL(2, ℝ)) (w : ℍ) :
    (g • w).re * ((g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0 * w.im) ^ 2) =
      g 0 0 * g 1 0 * (w.re ^ 2 + w.im ^ 2) + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * w.re +
        g 0 1 * g 1 1 := by
  have hne := sl2_denom_ne_zero g w
  have hpc : ((g • w : ℍ) : ℂ) * (((g 1 0 : ℝ) : ℂ) * (w : ℂ) + ((g 1 1 : ℝ) : ℂ)) =
      ((g 0 0 : ℝ) : ℂ) * (w : ℂ) + ((g 0 1 : ℝ) : ℂ) := by
    rw [sl2_smul_coe, div_mul_cancel₀ _ hne]
  have hre := congrArg Complex.re hpc
  have him := congrArg Complex.im hpc
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero,
    add_zero] at hre him
  linear_combination (g 1 0 * w.re + g 1 1) * hre + (g 1 0 * w.im) * him

/-- The imaginary part of the image of a point under a Möbius transformation, times the squared
modulus of the denominator. -/
theorem sl2_smul_im_mul_denom (g : SL(2, ℝ)) (w : ℍ) :
    (g • w).im * ((g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0 * w.im) ^ 2) = w.im := by
  rw [sl2_smul_im, div_mul_cancel₀ _ (sl2_denom_sq_pos g w).ne']

/-! ### The forward vector of a frame -/

/-- The opposite matrix carries the same frames. -/
theorem CarriesFrame.neg {A : SL(2, ℝ)} {z w : ℍ} {v d : ℂ} (h : CarriesFrame A z v w d) :
    CarriesFrame (-A) z v w d := by
  obtain ⟨hz, μ, hμ, hv⟩ := h
  refine ⟨by rw [neg_smul_eq, hz], μ, hμ, ?_⟩
  rw [hv]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Complex.ofReal_neg]
  ring

/-- Every point of the upper half-plane with a nonzero direction has a frame: a matrix carrying
the point `i` with the upward direction to it. -/
theorem exists_carriesFrame_I (p : ℍ) {u : ℂ} (hu : u ≠ 0) :
    ∃ G : SL(2, ℝ), CarriesFrame G UpperHalfPlane.I Complex.I p u := by
  have h1 : CarriesFrame (frame p u.arg) UpperHalfPlane.I 1 p u :=
    carriesFrame_frame p u.arg (norm_pos_iff.2 hu) (Complex.norm_mul_exp_arg_mul_I u).symm
  have h2 : CarriesFrame (rot (-(Real.pi / 4))) UpperHalfPlane.I Complex.I UpperHalfPlane.I 1 := by
    refine ⟨rot_smul_I _, 1, one_pos, ?_⟩
    have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp only [rot_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Real.sin_neg, Real.cos_neg, neg_neg, hs, hc, UpperHalfPlane.coe_I]
    push_cast
    linear_combination (-(Complex.I / 2)) * h2 - ((Real.sqrt 2 : ℂ) ^ 2 / 4) * Complex.I_sq
  exact ⟨frame p u.arg * rot (-(Real.pi / 4)), h2.mul h1⟩

/-- The lower entry of the forward vector of a frame vanishes only if the direction of the frame
points straight up. -/
theorem CarriesFrame.apply_one_zero_ne_zero {G : SL(2, ℝ)} {p : ℍ} {u : ℂ}
    (h : CarriesFrame G UpperHalfPlane.I Complex.I p u) (hu : ¬(u.re = 0 ∧ 0 < u.im)) :
    G 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, μ, hμ, hv⟩ := h
  have hdet := sl2_det G
  rw [h0, mul_zero, sub_zero] at hdet
  have hd : G 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  rw [h0, Complex.ofReal_zero, zero_mul, zero_add] at hv
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  have e : (μ : ℂ) * ((G 1 1 : ℝ) : ℂ) ^ 2 * u = ((μ * G 1 1 ^ 2 : ℝ) : ℂ) * u := by
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.I_re] at hre
  rw [e, Complex.im_ofReal_mul, Complex.I_im] at him
  have hpos : 0 < μ * G 1 1 ^ 2 := mul_pos hμ (by positivity)
  refine hu ⟨?_, ?_⟩
  · exact (mul_eq_zero.1 hre.symm).resolve_left hpos.ne'
  · by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hneg)
    linarith

/-- The sign of the real part of the direction of a frame at the point `p`, read on its forward
vector `(a, c)`: it is the sign of `(a - p.re * c) * c`. -/
theorem CarriesFrame.exists_pos_mul_re {G : SL(2, ℝ)} {p : ℍ} {u : ℂ}
    (h : CarriesFrame G UpperHalfPlane.I Complex.I p u) :
    ∃ r : ℝ, 0 < r ∧ (G 0 0 - p.re * G 1 0) * G 1 0 = r * u.re := by
  obtain ⟨hp, μ, hμ, hv⟩ := h
  have hdet := sl2_det G
  have hne := sl2_denom_ne_zero G UpperHalfPlane.I
  have hD : 0 < G 1 0 ^ 2 + G 1 1 ^ 2 := by
    rcases eq_or_ne (G 1 0) 0 with h0 | h0
    · rw [h0, mul_zero, sub_zero] at hdet
      have hd : G 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
      positivity
    · positivity
  -- the point
  have hpc : (p : ℂ) * (((G 1 0 : ℝ) : ℂ) * Complex.I + ((G 1 1 : ℝ) : ℂ)) =
      ((G 0 0 : ℝ) : ℂ) * Complex.I + ((G 0 1 : ℝ) : ℂ) := by
    rw [← hp, sl2_smul_coe, UpperHalfPlane.coe_I, div_mul_cancel₀]
    simpa using hne
  have hre := congrArg Complex.re hpc
  have him := congrArg Complex.im hpc
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  -- the direction
  have hure := congrArg Complex.re hv
  have huim := congrArg Complex.im hv
  simp only [UpperHalfPlane.coe_I, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, zero_mul, sub_zero, add_zero, zero_add] at hure huim
  refine ⟨μ * (G 1 0 ^ 2 + G 1 1 ^ 2) / 2, by positivity, ?_⟩
  have hpre : p.re * (G 1 0 ^ 2 + G 1 1 ^ 2) = G 0 0 * G 1 0 + G 0 1 * G 1 1 := by
    linear_combination G 1 1 * hre + G 1 0 * him
  have hu2 : 2 * (G 1 0 * G 1 1) = μ * (G 1 0 ^ 2 + G 1 1 ^ 2) ^ 2 * u.re := by
    linear_combination (G 1 1 ^ 2 - G 1 0 ^ 2) * hure + 2 * (G 1 0 * G 1 1) * huim
  have key : ((G 0 0 - p.re * G 1 0) * G 1 0) * (G 1 0 ^ 2 + G 1 1 ^ 2) = G 1 0 * G 1 1 := by
    linear_combination (-(G 1 0 ^ 2)) * hpre + (G 1 0 * G 1 1) * hdet
  have h3 : ((G 0 0 - p.re * G 1 0) * G 1 0) * (G 1 0 ^ 2 + G 1 1 ^ 2) =
      (μ * (G 1 0 ^ 2 + G 1 1 ^ 2) / 2 * u.re) * (G 1 0 ^ 2 + G 1 1 ^ 2) := by
    rw [key]
    linear_combination (1 / 2 : ℝ) * hu2
  exact mul_right_cancel₀ hD.ne' h3

/-- A continuous real function without zero on an interval has the same sign at the two
ends. -/
theorem mul_pos_of_forall_ne_zero {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (h : ∀ r ∈ Icc a b, φ r ≠ 0) : 0 < φ a * φ b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne (h a ha) with h1 | h1 <;> rcases lt_or_gt_of_ne (h b hb) with h2 | h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · obtain ⟨r, hr, h0⟩ := intermediate_value_Icc hab hφ ⟨h1.le, h2.le⟩
    exact absurd h0 (h r hr)
  · obtain ⟨r, hr, h0⟩ := intermediate_value_Icc' hab hφ ⟨h2.le, h1.le⟩
    exact absurd h0 (h r hr)
  · exact mul_pos h1 h2

end Teichmuller
