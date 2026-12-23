/-
Orbits in cones and bands of the half-plane.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm
import Canon.Lemmas.Teichmuller.Penner.CuspOrder

/-!
# Orbits in cones and in bands

A Möbius map without fixed points one of whose orbits stays in a cone about the imaginary axis is
a dilation, and one whose orbit stays above a horizontal line is a translation. A homeomorphism of
the half-plane turns the bands into the cones and the translations into the dilations.

* `Teichmuller.exists_dil_of_orbit_cone`: the orbit in a cone.
* `Teichmuller.exists_trans_of_orbit_im`: the orbit in a band.
* `Teichmuller.bandHomeomorph`: bands as cones.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The ratio of the real to the imaginary part of a moved point. -/
theorem re_div_im_smul (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re / (g • z).im =
      ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) / z.im := by
  set D := (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2
  have hre : (g • z).re =
      ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) / D := by
    rw [← UpperHalfPlane.coe_re, sl2_smul_coe, Complex.div_re, ← add_div, Complex.normSq_apply]
    simp only [D, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  have hD : D ≠ 0 := by
    intro h
    have := (g • z).im_pos
    rw [sl2_smul_im] at this
    simp [D] at h
    simp [h] at this
  rw [hre, sl2_smul_im, show (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 = D from rfl,
    div_div_div_cancel_right₀ hD]

/-- A quantity linear and quadratic along the integers that stays bounded is constant. -/
theorem eq_zero_of_quadratic_bounded {A B C K : ℝ}
    (h : ∀ n : ℤ, |A * (n : ℝ) ^ 2 + B * n + C| ≤ K) : A = 0 ∧ B = 0 := by
  have hK : |C| ≤ K := by simpa using h 0
  have hB : B = 0 := by
    by_contra hB
    obtain ⟨n, hn⟩ := exists_nat_gt (K / |B|)
    rw [div_lt_iff₀ (abs_pos.2 hB)] at hn
    have h1 := h n
    have h2 := h (-n : ℤ)
    push_cast at h1 h2
    have : |2 * (B * n)| ≤ 2 * K := by
      calc |2 * (B * n)| = |(A * (n : ℝ) ^ 2 + B * n + C) - (A * (-(n : ℝ)) ^ 2 + B * -n + C)| := by
            ring_nf
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_two, Nat.abs_cast] at this
    nlinarith [abs_pos.2 hB]
  refine ⟨?_, hB⟩
  by_contra hA
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K / |A| + 1)
  have h1 := h n
  rw [hB, zero_mul, add_zero] at h1
  push_cast at h1
  have h2 : |A * (n : ℝ) ^ 2| ≤ 2 * K := by
    calc |A * (n : ℝ) ^ 2| = |(A * (n : ℝ) ^ 2 + C) - C| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))] at h2
  have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero n
  have h4 := (div_lt_iff₀ (abs_pos.2 hA)).1 (show 2 * K / |A| < n by linarith)
  nlinarith [abs_pos.2 hA]

/-- A quantity bounded along a geometric sequence in both directions has no growing part. -/
theorem eq_zero_of_exp_bounded {A B C K s : ℝ} (hs : s ≠ 0)
    (h : ∀ n : ℤ, |A * Real.exp (2 * (n * s)) + B + C * Real.exp (-(2 * (n * s)))| ≤ K) :
    A = 0 ∧ C = 0 := by
  have key : ∀ {A' C' s' : ℝ}, 0 < s' →
      (∀ n : ℕ, |A' * Real.exp (2 * (n * s')) + B + C' * Real.exp (-(2 * (n * s')))| ≤ K) →
      A' = 0 := by
    intro A' C' s' hs' h'
    by_contra hA
    obtain ⟨n, hn⟩ := exists_nat_gt ((K + |B| + |C'|) / |A'| / (2 * s'))
    have h1 := h' n
    have he : 2 * (n * s') + 1 ≤ Real.exp (2 * (n * s')) := Real.add_one_le_exp _
    have he' : Real.exp (-(2 * (n * s'))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (n : ℝ) * s' := by positivity
      linarith)
    have h2 : |A' * Real.exp (2 * (n * s'))| ≤ K + |B| + |C'| := by
      calc |A' * Real.exp (2 * (n * s'))|
          = |(A' * Real.exp (2 * (n * s')) + B + C' * Real.exp (-(2 * (n * s')))) - B -
              C' * Real.exp (-(2 * (n * s')))| := by ring_nf
        _ ≤ _ := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) ?_)
          rw [abs_mul, Real.abs_exp]
          exact mul_le_of_le_one_right (abs_nonneg _) he'
    rw [abs_mul, Real.abs_exp] at h2
    rw [div_div, div_lt_iff₀ (by positivity)] at hn
    nlinarith [abs_pos.2 hA]
  rcases lt_or_gt_of_ne hs with hs | hs
  · refine ⟨key (C' := C) (A' := A) (s' := -s) (neg_pos.2 hs) fun n => ?_,
      key (C' := A) (A' := C) (s' := -s) (neg_pos.2 hs) fun n => ?_⟩
    · simpa using h (-n : ℤ)
    · convert h n using 2
      push_cast
      ring_nf
  · refine ⟨key (C' := C) (A' := A) (s' := s) hs fun n => ?_,
      key (C' := A) (A' := C) (s' := s) hs fun n => ?_⟩
    · simpa using h n
    · convert h (-n : ℤ) using 2
      push_cast
      ring_nf

/-- **An orbit in a cone.** A Möbius map without fixed points one of whose orbits stays in a cone
about the imaginary axis is a dilation. -/
theorem exists_dil_of_orbit_cone {g : SL(2, ℝ)} (hg : ∀ w : ℍ, g • w ≠ w) {z : ℍ} {k : ℝ}
    (h : ∀ n : ℤ, |(g ^ n • z).re| ≤ k * (g ^ n • z).im) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ w : ℍ, g • w = dil s • w := by
  have h' : ∀ n : ℤ, |(g ^ n • z).re / (g ^ n • z).im| ≤ k := fun n => by
    rw [abs_div, abs_of_pos (g ^ n • z).im_pos, div_le_iff₀ (g ^ n • z).im_pos]
    exact h n
  obtain ⟨q, ⟨t, ht, hq⟩ | ⟨t, ht, hq⟩⟩ := exists_translation_or_dilation hg
  · exfalso
    obtain ⟨w, rfl⟩ : ∃ w, q • w = z := ⟨q⁻¹ • z, smul_inv_smul _ _⟩
    have hb : ∀ n : ℤ, |q 0 0 * q 1 0 * t ^ 2 * (n : ℝ) ^ 2 +
        (2 * (q 0 0 * q 1 0) * w.re + q 0 0 * q 1 1 + q 0 1 * q 1 0) * t * n +
        ((q 0 0 * w.re + q 0 1) * (q 1 0 * w.re + q 1 1) + q 0 0 * q 1 0 * w.im ^ 2)| ≤
          k * w.im := by
      intro n
      have := h' n
      rw [zpow_smul_of_smul hq, trans_zpow, re_div_im_smul, trans_smul_re, trans_smul_im,
        abs_div, abs_of_pos w.im_pos, div_le_iff₀ w.im_pos] at this
      refine le_of_eq_of_le (congrArg abs ?_) this
      ring
    obtain ⟨h1, h2⟩ := eq_zero_of_quadratic_bounded hb
    have hac : q 0 0 * q 1 0 = 0 := (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 ht)
    have had := (mul_eq_zero.1 h2).resolve_right ht
    rw [hac, mul_zero, zero_mul, zero_add] at had
    have hd := sl2_det q
    rcases mul_eq_zero.1 hac with e | e <;> rw [e] at had hd <;> linarith
  · obtain ⟨w, rfl⟩ : ∃ w, q • w = z := ⟨q⁻¹ • z, smul_inv_smul _ _⟩
    have hb : ∀ n : ℤ, |q 0 0 * q 1 0 * (w.re ^ 2 + w.im ^ 2) / w.im * Real.exp (2 * (n * t)) +
        (q 0 0 * q 1 1 + q 0 1 * q 1 0) * w.re / w.im +
        q 0 1 * q 1 1 / w.im * Real.exp (-(2 * (n * t)))| ≤ k := by
      intro n
      have := h' n
      rw [zpow_smul_of_smul hq, dil_zpow, re_div_im_smul, dil_smul_re, dil_smul_im] at this
      refine le_of_eq_of_le (congrArg abs ?_) this
      rw [Real.exp_neg]
      field_simp [w.im_ne_zero, (Real.exp_pos (2 * ((n : ℝ) * t))).ne']
      ring
    obtain ⟨h1, h2⟩ := eq_zero_of_exp_bounded ht hb
    have hpos : w.re ^ 2 + w.im ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (pow_pos w.im_pos 2)).ne'
    have hac : q 0 0 * q 1 0 = 0 := by
      rw [div_eq_zero_iff, or_iff_left w.im_ne_zero, mul_eq_zero, or_iff_left hpos] at h1
      exact h1
    have hbd : q 0 1 * q 1 1 = 0 := by
      rw [div_eq_zero_iff, or_iff_left w.im_ne_zero] at h2
      exact h2
    have hd := sl2_det q
    rcases mul_eq_zero.1 hac with ha | hc
    · have hd0 : q 1 1 = 0 := (mul_eq_zero.1 hbd).resolve_left fun hb0 => by
        rw [ha, hb0] at hd
        simp at hd
      refine ⟨-t, neg_ne_zero.2 ht, fun u => ?_⟩
      obtain ⟨v, rfl⟩ : ∃ v, q • v = u := ⟨q⁻¹ • u, smul_inv_smul _ _⟩
      rw [hq]
      apply UpperHalfPlane.ext
      have hc0 : ((q 1 0 : ℝ) : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.2 fun e => ?_
        rw [ha, e] at hd
        simp at hd
      simp only [sl2_smul_coe q, dil_smul_coe, ha, hd0, mul_neg, Real.exp_neg]
      push_cast
      field_simp [v.ne_zero, Complex.exp_ne_zero]
      ring
    · have hb0 : q 0 1 = 0 := (mul_eq_zero.1 hbd).resolve_right fun hd0 => by
        rw [hc, hd0] at hd
        simp at hd
      refine ⟨t, ht, fun u => ?_⟩
      obtain ⟨v, rfl⟩ : ∃ v, q • v = u := ⟨q⁻¹ • u, smul_inv_smul _ _⟩
      rw [hq]
      apply UpperHalfPlane.ext
      simp only [sl2_smul_coe q, dil_smul_coe, hc, hb0]
      push_cast
      ring

/-- **An orbit above a line.** A Möbius map without fixed points one of whose orbits stays above
a horizontal line is a translation. -/
theorem exists_trans_of_orbit_im {g : SL(2, ℝ)} (hg : ∀ w : ℍ, g • w ≠ w) {z : ℍ} {m : ℝ}
    (hm : 0 < m) (h : ∀ n : ℤ, m ≤ (g ^ n • z).im) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ w : ℍ, g • w = trans t • w := by
  obtain ⟨q, ⟨t, ht, hq⟩ | ⟨t, ht, hq⟩⟩ := exists_translation_or_dilation hg
  · obtain ⟨w, rfl⟩ : ∃ w, q • w = z := ⟨q⁻¹ • z, smul_inv_smul _ _⟩
    have hb : ∀ n : ℤ, |(q 1 0 * t) ^ 2 * (n : ℝ) ^ 2 +
        2 * (q 1 0 * t) * (q 1 0 * w.re + q 1 1) * n +
        ((q 1 0 * w.re + q 1 1) ^ 2 + (q 1 0 * w.im) ^ 2)| ≤ w.im / m := by
      intro n
      have := h n
      rw [zpow_smul_of_smul hq, trans_zpow, sl2_smul_im, trans_smul_re, trans_smul_im] at this
      set D := (q 1 0 * (w.re + n * t) + q 1 1) ^ 2 + (q 1 0 * w.im) ^ 2 with hD
      have hD0 : 0 < D := lt_of_le_of_ne (by positivity) fun e => by
        rw [← e, div_zero] at this
        linarith
      rw [show (q 1 0 * t) ^ 2 * (n : ℝ) ^ 2 + 2 * (q 1 0 * t) * (q 1 0 * w.re + q 1 1) * n +
        ((q 1 0 * w.re + q 1 1) ^ 2 + (q 1 0 * w.im) ^ 2) = D by rw [hD]; ring,
        abs_of_pos hD0, le_div_iff₀ hm, mul_comm]
      exact (le_div_iff₀ hD0).1 this
    have hc : q 1 0 = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (eq_zero_of_quadratic_bounded hb).1)).resolve_right ht
    refine ⟨q 0 0 ^ 2 * t, mul_ne_zero (pow_ne_zero 2 fun e => ?_) ht, fun u => ?_⟩
    · have hd := sl2_det q
      rw [e, hc] at hd
      simp at hd
    obtain ⟨v, rfl⟩ : ∃ v, q • v = u := ⟨q⁻¹ • u, smul_inv_smul _ _⟩
    rw [hq]
    apply UpperHalfPlane.ext
    simp only [sl2_smul_coe q, trans_smul_coe, hc]
    have hd := sl2_det q
    rw [hc, mul_zero, sub_zero] at hd
    have hd11 : ((q 1 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun e => by simp [e] at hd
    have hd' : ((q 0 0 : ℝ) : ℂ) * ((q 1 1 : ℝ) : ℂ) = 1 := by exact_mod_cast hd
    push_cast
    rw [eq_inv_of_mul_eq_one_left hd']
    generalize ((q 1 1 : ℝ) : ℂ) = d at hd11 ⊢
    simp only [zero_mul, zero_add]
    field_simp
    ring
  · exfalso
    obtain ⟨w, rfl⟩ : ∃ w, q • w = z := ⟨q⁻¹ • z, smul_inv_smul _ _⟩
    have hb : ∀ n : ℤ, |q 1 0 ^ 2 * (w.re ^ 2 + w.im ^ 2) * Real.exp (2 * (n * t)) +
        2 * (q 1 0 * q 1 1) * w.re + q 1 1 ^ 2 * Real.exp (-(2 * (n * t)))| ≤ w.im / m := by
      intro n
      have := h n
      rw [zpow_smul_of_smul hq, dil_zpow, sl2_smul_im, dil_smul_re, dil_smul_im] at this
      set μ := Real.exp (2 * ((n : ℝ) * t))
      have hμ : 0 < μ := Real.exp_pos _
      set D := (q 1 0 * (μ * w.re) + q 1 1) ^ 2 + (q 1 0 * (μ * w.im)) ^ 2 with hD
      have hD0 : 0 < D := lt_of_le_of_ne (by positivity) fun e => by
        rw [← e, div_zero] at this
        linarith
      rw [Real.exp_neg, show q 1 0 ^ 2 * (w.re ^ 2 + w.im ^ 2) * μ +
        2 * (q 1 0 * q 1 1) * w.re + q 1 1 ^ 2 * μ⁻¹ = D / μ by rw [hD]; field_simp; ring,
        abs_of_pos (div_pos hD0 hμ), div_le_div_iff₀ hμ hm]
      have := (le_div_iff₀ hD0).1 this
      linarith
    obtain ⟨h1, h2⟩ := eq_zero_of_exp_bounded ht hb
    have hd := sl2_det q
    rw [mul_eq_zero, or_iff_left (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (pow_pos w.im_pos 2)).ne'] at h1
    rw [pow_eq_zero_iff two_ne_zero] at h1 h2
    rw [h1, h2] at hd
    simp at hd

/-- The homeomorphism that turns horizontal bands into cones and translations into dilations. -/
def bandHomeomorph : ℍ ≃ₜ ℍ where
  toFun z := ⟨⟨Real.exp z.re * Real.log z.im, Real.exp z.re⟩, Real.exp_pos _⟩
  invFun w := ⟨⟨Real.log w.im, Real.exp (w.re / w.im)⟩, Real.exp_pos _⟩
  left_inv z := UpperHalfPlane.ext (Complex.ext (Real.log_exp _) (by
    show Real.exp (Real.exp z.re * Real.log z.im / Real.exp z.re) = z.im
    rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne', Real.exp_log z.im_pos]))
  right_inv w := UpperHalfPlane.ext (Complex.ext (by
    show Real.exp (Real.log w.im) * Real.log (Real.exp (w.re / w.im)) = w.re
    rw [Real.exp_log w.im_pos, Real.log_exp, mul_div_cancel₀ _ w.im_ne_zero])
    (Real.exp_log w.im_pos))
  continuous_toFun := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have e : ∀ z : ℍ, (⟨Real.exp z.re * Real.log z.im, Real.exp z.re⟩ : ℂ) =
        ((Real.exp z.re * Real.log z.im : ℝ) : ℂ) + (Real.exp z.re : ℝ) * Complex.I := fun z =>
      Complex.ext (by simp [-Complex.ofReal_exp, -Complex.ofReal_mul])
        (by simp [-Complex.ofReal_exp, -Complex.ofReal_mul])
    simp only [Function.comp_def, e]
    have h1 : Continuous fun z : ℍ => Real.log z.im :=
      UpperHalfPlane.continuous_im.log fun z => z.im_pos.ne'
    have h2 : Continuous fun z : ℍ => Real.exp z.re :=
      Real.continuous_exp.comp UpperHalfPlane.continuous_re
    fun_prop
  continuous_invFun := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have e : ∀ w : ℍ, (⟨Real.log w.im, Real.exp (w.re / w.im)⟩ : ℂ) =
        ((Real.log w.im : ℝ) : ℂ) + (Real.exp (w.re / w.im) : ℝ) * Complex.I := fun z =>
      Complex.ext (by simp [-Complex.ofReal_exp, -Complex.ofReal_div])
        (by simp [-Complex.ofReal_exp, -Complex.ofReal_div])
    simp only [Function.comp_def, e]
    have h1 : Continuous fun z : ℍ => Real.log z.im :=
      UpperHalfPlane.continuous_im.log fun z => z.im_pos.ne'
    have h2 : Continuous fun z : ℍ => Real.exp (z.re / z.im) :=
      Real.continuous_exp.comp (UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im
        fun z => z.im_pos.ne')
    fun_prop

/-- The ratio in the band coordinate is the logarithm of the height. -/
theorem bandHomeomorph_re (z : ℍ) :
    (bandHomeomorph z).re = (bandHomeomorph z).im * Real.log z.im := rfl

/-- The height in the band coordinate is the exponential of the real part. -/
theorem bandHomeomorph_im (z : ℍ) : (bandHomeomorph z).im = Real.exp z.re := rfl

/-- In the band coordinate a translation is a dilation. -/
theorem bandHomeomorph_trans (t : ℝ) (z : ℍ) :
    bandHomeomorph (trans t • z) = dil (t / 2) • bandHomeomorph z := by
  have e : 2 * (t / 2) = t := by ring
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show Real.exp (trans t • z).re * Real.log (trans t • z).im = (dil (t / 2) • bandHomeomorph z).re
    rw [dil_smul_re, trans_smul_re, trans_smul_im, Real.exp_add, e, bandHomeomorph_re,
      bandHomeomorph_im]
    ring
  · show Real.exp (trans t • z).re = (dil (t / 2) • bandHomeomorph z).im
    rw [dil_smul_im, trans_smul_re, Real.exp_add, e, bandHomeomorph_im]
    ring

end Teichmuller
