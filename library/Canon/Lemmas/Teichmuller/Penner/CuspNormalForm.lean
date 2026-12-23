/-
Normal forms of Möbius maps without fixed points in the upper half-plane.
-/
import Canon.Lemmas.Geometry.Hyperbolic.PlaneIsometry
import Canon.Lemmas.Teichmuller.Fuchsian

/-!
# Normal forms of fixed point free Möbius maps

A Möbius map of the upper half-plane without fixed points is, in suitable coordinates, a
translation or a dilation. The regions of the plane that these maps preserve are covered by the
translates of compact sets when they stay away from the boundary.

* `Teichmuller.exists_translation_or_dilation`: the normal forms.
* `Teichmuller.zpow_smul_of_smul`: powers in the coordinates.
* `Teichmuller.isCompact_box`: the compact rectangles.
* `Teichmuller.band_subset_translates`, `Teichmuller.cone_subset_translates`: bands and cones
  are covered by the translates of rectangles.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

/-- A translation adds to the real part. -/
theorem trans_smul_re (b : ℝ) (w : ℍ) : (trans b • w).re = w.re + b := by
  simpa using congrArg Complex.re (trans_smul_coe b w)

/-- A translation keeps the imaginary part. -/
theorem trans_smul_im (b : ℝ) (w : ℍ) : (trans b • w).im = w.im := by
  simpa using congrArg Complex.im (trans_smul_coe b w)

/-- A dilation multiplies the real part. -/
theorem dil_smul_re (s : ℝ) (w : ℍ) : (dil s • w).re = Real.exp (2 * s) * w.re := by
  have h := congrArg Complex.re (dil_smul_coe s w)
  rwa [Complex.re_ofReal_mul] at h

/-- A dilation multiplies the imaginary part. -/
theorem dil_smul_im (s : ℝ) (w : ℍ) : (dil s • w).im = Real.exp (2 * s) * w.im := by
  have h := congrArg Complex.im (dil_smul_coe s w)
  rwa [Complex.im_ofReal_mul] at h

/-- A matrix with equal diagonal entries and lower left entry `0` acts as a translation. -/
theorem smul_eq_trans_of_triangular {M : SL(2, ℝ)} (hc : M 1 0 = 0) (hd : M 1 1 = M 0 0) (w : ℍ) :
    M • w = trans (M 0 1 / M 0 0) • w := by
  have hdet := sl2_det M
  rw [hc, mul_zero, sub_zero, hd] at hdet
  have h0 : M 0 0 ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  have h0' : (M 0 0 : ℂ) ≠ 0 := by exact_mod_cast h0
  apply UpperHalfPlane.ext
  rw [trans_smul_coe, sl2_smul_coe, hc, hd]
  push_cast
  rw [zero_mul, zero_add, eq_comm]
  field_simp

/-- A Möbius map without a fixed point is a translation or a dilation in suitable coordinates. -/
theorem exists_translation_or_dilation {g : SL(2, ℝ)} (hg : ∀ z : ℍ, g • z ≠ z) :
    ∃ c : SL(2, ℝ), (∃ t : ℝ, t ≠ 0 ∧ ∀ w : ℍ, g • c • w = c • trans t • w) ∨
      ∃ s : ℝ, s ≠ 0 ∧ ∀ w : ℍ, g • c • w = c • dil s • w := by
  rcases lt_trichotomy ((g 0 0 + g 1 1) ^ 2) 4 with ht | ht | ht
  · obtain ⟨z, hz⟩ := exists_fix_of_trace_sq_lt g ht
    exact absurd hz (hg z)
  · -- the coordinate moves the fixed point of the projective line to infinity
    obtain ⟨c, hc⟩ : ∃ c : SL(2, ℝ),
        (c⁻¹ * g * c) 1 0 = 0 ∧ (c⁻¹ * g * c) 1 1 = (c⁻¹ * g * c) 0 0 := by
      have hdet := sl2_det g
      by_cases hc : g 1 0 = 0
      · refine ⟨1, ?_, ?_⟩
        · simp [hc]
        · rw [hc, mul_zero, sub_zero] at hdet
          simp only [inv_one, one_mul, mul_one]
          nlinarith
      · have hx : g 1 0 * ((g 0 0 - g 1 1) / (2 * g 1 0)) = (g 0 0 - g 1 1) / 2 := by field_simp
        let c : SL(2, ℝ) := slMk ((g 0 0 - g 1 1) / (2 * g 1 0)) (-1) 1 0 (by ring)
        have hM : c⁻¹ * g * c =
            slMk ((g 0 0 + g 1 1) / 2) (-g 1 0) 0 ((g 0 0 + g 1 1) / 2) (by nlinarith) := by
          rw [mul_assoc]
          refine inv_mul_eq_iff_eq_mul.2 ?_
          ext i j
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
          fin_cases i <;> fin_cases j <;>
            simp [c, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith
        refine ⟨c, ?_, ?_⟩ <;> simp [hM, coe_slMk]
    obtain ⟨hc0, hcd⟩ := hc
    set M := c⁻¹ * g * c with hM
    have key : ∀ w : ℍ, g • c • w = c • trans (M 0 1 / M 0 0) • w := fun w => by
      rw [← smul_eq_trans_of_triangular hc0 hcd w, hM, mul_smul, mul_smul, smul_inv_smul]
    refine ⟨c, Or.inl ⟨_, fun h => ?_, key⟩⟩
    refine hg (c • UpperHalfPlane.I) ?_
    rw [key, h, trans_zero, one_smul]
  · obtain ⟨h, a, ha, ha1, hgh⟩ := exists_conj_slDilation g ht
    refine ⟨h, Or.inr ⟨Real.log (a ^ 2) / 2, ?_, fun w => ?_⟩⟩
    · refine div_ne_zero (fun h0 => ?_) two_ne_zero
      rcases Real.log_eq_zero.1 h0 with h0 | h0 | h0
      · exact absurd h0 (by positivity)
      · exact ha1 h0
      · nlinarith [sq_nonneg a]
    · have e : slDilation a ha • w = dil (Real.log (a ^ 2) / 2) • w := by
        apply UpperHalfPlane.ext
        rw [coe_slDilation_smul, dil_smul_coe, mul_div_cancel₀ _ two_ne_zero,
          Real.exp_log (by positivity)]
      rw [hgh, mul_smul, mul_smul, inv_smul_smul, e]

/-- Powers of a Möbius map in coordinates in which it is the map of `h`. -/
theorem zpow_smul_of_smul {g c h : SL(2, ℝ)} (hgc : ∀ w : ℍ, g • c • w = c • h • w) (n : ℤ) :
    ∀ w : ℍ, g ^ n • c • w = c • h ^ n • w := by
  induction n using Int.induction_on with
  | zero => intro w; simp
  | succ k ih => intro w; rw [zpow_add_one, zpow_add_one, mul_smul, mul_smul, hgc, ih]
  | pred k ih =>
    intro w
    rw [zpow_sub_one, zpow_sub_one, mul_smul, mul_smul, ← ih]
    congr 1
    rw [inv_smul_eq_iff, hgc, smul_inv_smul]

/-- The closed rectangles of the upper half-plane are compact. -/
theorem isCompact_box (M : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) (y₁ : ℝ) :
    IsCompact {w : ℍ | |w.re| ≤ M ∧ y₀ ≤ w.im ∧ w.im ≤ y₁} := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  convert (isCompact_Icc (a := -M) (b := M)).reProdIm (isCompact_Icc (a := y₀) (b := y₁)) using 1
  ext z
  refine ⟨?_, fun h => ⟨⟨z, hy₀.trans_le h.2.1⟩, ⟨abs_le.2 h.1, h.2.1, h.2.2⟩, rfl⟩⟩
  rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
  exact ⟨abs_le.1 h1, h2, h3⟩

/-- A compact set of the upper half-plane lies in a closed rectangle. -/
theorem exists_box {K : Set ℍ} (hK : IsCompact K) :
    ∃ M y₀ y₁ : ℝ, 0 < y₀ ∧ y₀ ≤ y₁ ∧ ∀ w ∈ K, |w.re| ≤ M ∧ y₀ ≤ w.im ∧ w.im ≤ y₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 1, 1, one_pos, le_rfl, fun w hw => hw.elim⟩
  · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne continuous_im.continuousOn
    obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne continuous_im.continuousOn
    obtain ⟨M, hM⟩ := (hK.image continuous_re).isBounded.subset_closedBall 0
    exact ⟨M, a.im, b.im, a.im_pos, hmax ha, fun w hw =>
      ⟨by simpa using hM ⟨w, hw, rfl⟩, hmin hw, hmax hw⟩⟩

/-- A band is covered by the translates of a rectangle by the multiples of `t`. -/
theorem band_subset_translates {t : ℝ} (ht : t ≠ 0) (y₀ y₁ : ℝ) (w : ℍ) (h₀ : y₀ ≤ w.im)
    (h₁ : w.im ≤ y₁) :
    ∃ n : ℤ, ∃ u : ℍ, (|u.re| ≤ |t| ∧ y₀ ≤ u.im ∧ u.im ≤ y₁) ∧ w = trans (n * t) • u := by
  refine ⟨⌊w.re / t⌋, trans (-(⌊w.re / t⌋ * t)) • w, ⟨?_, ?_, ?_⟩,
    by rw [← mul_smul, ← trans_add, add_neg_cancel, trans_zero, one_smul]⟩
  · have e : (trans (-(⌊w.re / t⌋ * t)) • w).re = t * Int.fract (w.re / t) := by
      rw [trans_smul_re, Int.fract, mul_sub, mul_div_cancel₀ _ ht]
      ring
    rw [e, abs_mul, Int.abs_fract]
    exact mul_le_of_le_one_right (abs_nonneg t) (Int.fract_lt_one _).le
  · rwa [trans_smul_im]
  · rwa [trans_smul_im]

/-- A cone is covered by the images of a rectangle under the powers of a dilation. -/
theorem cone_subset_translates {s : ℝ} (hs : s ≠ 0) (κ : ℝ) (w : ℍ) (h : |w.re| ≤ κ * w.im) :
    ∃ n : ℤ, ∃ u : ℍ, (|u.re| ≤ κ * Real.exp (2 * |s|) ∧ Real.exp (-(2 * |s|)) ≤ u.im ∧
      u.im ≤ Real.exp (2 * |s|)) ∧ w = dil (n * s) • u := by
  set n := ⌊Real.log w.im / (2 * s)⌋ with hn
  have hκ : 0 ≤ κ := by
    by_contra h'
    nlinarith [abs_nonneg w.re, w.im_pos, not_le.1 h']
  refine ⟨n, dil (-(n * s)) • w, ?_, by rw [← mul_smul, ← dil_add, add_neg_cancel, dil_zero,
    one_smul]⟩
  set u := dil (-(n * s)) • w
  have him : u.im = Real.exp (2 * -(n * s)) * w.im := dil_smul_im _ _
  have hre : u.re = Real.exp (2 * -(n * s)) * w.re := dil_smul_re _ _
  have him' : u.im = Real.exp (2 * s * Int.fract (Real.log w.im / (2 * s))) := by
    rw [him]
    nth_rewrite 1 [← Real.exp_log w.im_pos]
    rw [← Real.exp_add, Int.fract, mul_sub, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hs), ← hn]
    ring_nf
  have hb : |2 * s * Int.fract (Real.log w.im / (2 * s))| ≤ 2 * |s| := by
    rw [abs_mul, abs_mul, Int.abs_fract, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hupper : u.im ≤ Real.exp (2 * |s|) := him' ▸ Real.exp_le_exp.2 hb2
  refine ⟨?_, him' ▸ Real.exp_le_exp.2 hb1, hupper⟩
  calc |u.re| = Real.exp (2 * -(n * s)) * |w.re| := by
        rw [hre, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (2 * -(n * s)) * (κ * w.im) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = κ * u.im := by rw [him]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hupper hκ

end Teichmuller
