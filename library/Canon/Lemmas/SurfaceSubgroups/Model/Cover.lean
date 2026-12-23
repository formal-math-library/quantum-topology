import Canon.Lemmas.SurfaceSubgroups.Model.PingPong
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The plane model covers the plane

For `R ≥ 20` every point of the half-plane is within distance one of a translate of a half cuff
under the group of the three moves.  The height of a point over a line is the hyperbolic sine of
its signed distance.  A point at height more than `sinh 1` over the axis, at a position between two
neighbouring seams, is lower, by a fixed amount, over one of the two lines across these seams; so
finitely many moves bring it to height at most `sinh 1`.

## Main results

* `SurfaceSubgroups.exists_seam_height_le`: the descent step.
* `SurfaceSubgroups.exists_moves_eq`: the covering.
-/

open scoped MatrixGroups
open Matrix Real UpperHalfPlane

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (realTranslation)

variable {R : ℝ}

/-- The translations along the axis scale the half-plane. -/
theorem coe_realTranslation_smul (u : ℝ) (z : ℍ) :
    ((realTranslation u • z : ℍ) : ℂ) = (exp u : ℂ) * z := by
  have h : exp u = exp (u / 2) * exp (u / 2) := by rw [← exp_add]; ring_nf
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, h]
  simp [-Complex.ofReal_exp, exp_neg]
  field_simp

/-- The height of the image of a point over the axis: the real part over the imaginary part. -/
theorem re_div_im_smul (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re / (g • z).im =
      (g 0 0 * g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * z.re +
        g 0 1 * g 1 1) / z.im := by
  have hw : ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
  have hden : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [z.im_ne_zero] at him
    have hre := congrArg Complex.re h
    simp [him] at hre
    have := g.2
    rw [det_fin_two, him, hre] at this
    simp at this
  have hn : Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) ≠ 0 := (Complex.normSq_pos.2 hden).ne'
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, hw]
  simp [Complex.div_re, Complex.div_im]
  rw [← add_div, ← sub_div, div_div_div_cancel_right₀ hn]
  congr 1
  · ring
  · linear_combination z.im * hdet

/-- **The descent step.**  In coordinates `P = |z|² / im z`, `Q = re z / im z`, `W = 1 / im z` a
point high over the axis and between two seams is lower over one of the two lines across them. -/
theorem seam_descent {s c E P Q W : ℝ} (hs : 0 < s) (hs2 : s ^ 2 ≤ 1 / 100) (hc : 0 < c)
    (hc2 : c ^ 2 = 1 + s ^ 2) (hE : 1 ≤ E) (hsE : s ^ 2 * E ≤ 1 + 2 * s ^ 2)
    (hP : 0 < P) (hPW : P * W = Q ^ 2 + 1) (h1 : P ≤ W) (h2 : W / E ≤ E * P)
    (hQ : 23 / 20 < Q) :
    |s * c * (P + W) - (1 + 2 * s ^ 2) * Q| ≤ Q - 2 * s ^ 2 ∨
      |s * c * (E * P + W / E) - (1 + 2 * s ^ 2) * Q| ≤ Q - 2 * s ^ 2 := by
  have hW : 0 < W := lt_of_lt_of_le hP h1
  have hsc : s * c ≤ 1 / 5 := by nlinarith
  have hA : 0 < s * c := mul_pos hs hc
  -- the height over the new line is never far below minus the old one
  have low : ∀ p w : ℝ, 0 < p → 0 < w → p * w = Q ^ 2 + 1 →
      -(Q - 2 * s ^ 2) ≤ s * c * (p + w) - (1 + 2 * s ^ 2) * Q := by
    intro p w hp hw hpw
    suffices 2 * s ^ 2 * (Q + 1) ≤ s * c * (p + w) by linarith
    refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans' (le_abs_self _)
    calc (2 * s ^ 2 * (Q + 1)) ^ 2 = 4 * s ^ 2 * (s ^ 2 * (Q + 1) ^ 2) := by ring
      _ ≤ 4 * s ^ 2 * (c ^ 2 * (p * w)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hpw, hc2]
          nlinarith [sq_nonneg (Q - 1)]
      _ ≤ (s * c * (p + w)) ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg (s * c)) (sq_nonneg (p - w))]
  by_contra! hcon
  obtain ⟨n1, n2⟩ := hcon
  -- so both new heights are above the old one
  have k1 : (2 + 2 * s ^ 2) * Q - 2 * s ^ 2 < s * c * (P + W) := by
    rcases lt_abs.1 n1 with h | h
    · linarith
    · linarith [low P W hP hW hPW]
  have k2 : (2 + 2 * s ^ 2) * Q - 2 * s ^ 2 < s * c * (E * P + W / E) := by
    rcases lt_abs.1 n2 with h | h
    · linarith
    · linarith [low (E * P) (W / E) (by positivity) (by positivity)
        (by field_simp; linarith)]
  have hbig : 2 * Q - 2 * s ^ 2 ≤ (2 + 2 * s ^ 2) * Q - 2 * s ^ 2 := by nlinarith
  have far : ∀ p w : ℝ, 0 < p → p * w = Q ^ 2 + 1 → p ≤ w → w ≤ 4 * p →
      ¬ (2 + 2 * s ^ 2) * Q - 2 * s ^ 2 < s * c * (p + w) := by
    intro p w hp hpw hle hle' hlt
    have hsum : p + w ≤ 5 * Q := by
      refine (abs_le_of_sq_le_sq ?_ (by linarith)).trans' (le_abs_self _)
      nlinarith
    nlinarith
  have hq1 : P ≤ W / 4 := by
    by_contra! h
    exact far P W hP hPW h1 (by linarith) k1
  have hq2 : W / E ≤ E * P / 4 := by
    by_contra! h
    exact far (W / E) (E * P) (by positivity) (by field_simp; linarith) h2 (by linarith)
      (by linarith)
  have b1 : 2 * Q - 2 * s ^ 2 ≤ 5 / 4 * (s * c * W) := by nlinarith
  have b2 : 2 * Q - 2 * s ^ 2 ≤ 5 / 4 * (s * c * (E * P)) := by nlinarith
  have hnn : 0 ≤ 2 * Q - 2 * s ^ 2 := by linarith
  have hprod := mul_le_mul b1 b2 hnn (by positivity)
  have e : 5 / 4 * (s * c * W) * (5 / 4 * (s * c * (E * P))) =
      25 / 16 * (c ^ 2 * (s ^ 2 * E)) * (Q ^ 2 + 1) := by rw [← hPW]; ring
  rw [e] at hprod
  have hcE : c ^ 2 * (s ^ 2 * E) ≤ 21 / 20 := by
    rw [hc2]; nlinarith [mul_nonneg hs.le hs.le]
  nlinarith [mul_le_mul_of_nonneg_right hcE (by positivity : 0 ≤ Q ^ 2 + 1)]

/-- The defining identity of the seam in exponentials. -/
theorem sq_sinh_halfSeam_mul (hR : 0 < R) :
    sinh (halfSeam R) ^ 2 * (exp R + exp (-R) - 2) = 1 := by
  have hS : 0 < sinh (R / 2) := sinh_pos_iff.2 (half_pos hR)
  have he : exp R + exp (-R) - 2 = 4 * sinh (R / 2) ^ 2 := by
    have e1 : exp R = exp (R / 2) * exp (R / 2) := by rw [← exp_add]; ring_nf
    have e2 : exp (-R) = exp (-(R / 2)) * exp (-(R / 2)) := by rw [← exp_add]; ring_nf
    have e3 : exp (R / 2) * exp (-(R / 2)) = 1 := by rw [← exp_add]; simp
    rw [e1, e2, sinh_eq]
    linear_combination 2 * e3
  rw [he, sinh_halfSeam]
  field_simp
  norm_num

/-- A point at a position in `[-R, 0]` and high over the axis is lower over one of the lines across
the two seams at the ends of this interval. -/
theorem exists_seam_height_le (hR : 20 ≤ R) {z : ℍ} (h1 : z.re ^ 2 + z.im ^ 2 ≤ 1)
    (h2 : exp (-(2 * R)) ≤ z.re ^ 2 + z.im ^ 2) (hQ : 23 / 20 < z.re / z.im) :
    |(seamMove R • z).re / (seamMove R • z).im| ≤
        z.re / z.im - 2 * sinh (halfSeam R) ^ 2 ∨
      |((seamMove R * realTranslation R) • z).re /
          ((seamMove R * realTranslation R) • z).im| ≤
        z.re / z.im - 2 * sinh (halfSeam R) ^ 2 := by
  have hs := sinh_halfSeam_pos (by linarith : 0 < R)
  have hid := sq_sinh_halfSeam_mul (by linarith : 0 < R)
  have hhalf := hundred_le_exp_half hR
  have hE : 10000 ≤ exp R := by
    have : exp R = exp (R / 2) * exp (R / 2) := by rw [← exp_add]; ring_nf
    rw [this]; nlinarith
  have hexp : exp (-R) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hs2 : sinh (halfSeam R) ^ 2 ≤ 1 / 100 := by nlinarith [exp_pos (-R)]
  have hc2 : cosh (halfSeam R) ^ 2 = 1 + sinh (halfSeam R) ^ 2 := by
    linarith [cosh_sq_sub_sinh_sq (halfSeam R)]
  have hy := z.im_pos
  have hn : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  have e1 : (seamMove R • z).re / (seamMove R • z).im =
      sinh (halfSeam R) * cosh (halfSeam R) * ((z.re ^ 2 + z.im ^ 2) / z.im + 1 / z.im) -
        (1 + 2 * sinh (halfSeam R) ^ 2) * (z.re / z.im) := by
    rw [re_div_im_smul]
    simp [coe_seamMove]
    field_simp
    linear_combination -z.re * hc2
  have e2 : ((seamMove R * realTranslation R) • z).re /
      ((seamMove R * realTranslation R) • z).im =
      sinh (halfSeam R) * cosh (halfSeam R) *
          (exp R * ((z.re ^ 2 + z.im ^ 2) / z.im) + 1 / z.im / exp R) -
        (1 + 2 * sinh (halfSeam R) ^ 2) * (z.re / z.im) := by
    have hre : (realTranslation R • z).re = exp R * z.re := by
      rw [← UpperHalfPlane.coe_re, coe_realTranslation_smul]; simp [-Complex.ofReal_exp]
    have him : (realTranslation R • z).im = exp R * z.im := by
      rw [← UpperHalfPlane.coe_im, coe_realTranslation_smul]; simp [-Complex.ofReal_exp]
    rw [mul_smul, re_div_im_smul, hre, him]
    simp [coe_seamMove]
    field_simp
    linear_combination -(exp R * z.re) * hc2
  rw [e1, e2]
  refine seam_descent hs hs2 (cosh_pos _) hc2 (by linarith) (by nlinarith [exp_pos (-R)])
    (div_pos hn hy) (by field_simp) (by gcongr) ?_ hQ
  rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hy]
  have hEE : 1 ≤ exp R * exp R * (z.re ^ 2 + z.im ^ 2) := by
    have h3 : exp R * exp R * exp (-(2 * R)) = 1 := by
      rw [← exp_add, ← exp_add]; ring_nf; simp
    calc (1 : ℝ) = exp R * exp R * exp (-(2 * R)) := h3.symm
      _ ≤ _ := by gcongr
  nlinarith

/-- A power of the translation by `R` moves every point to a position in `[-R, 0]`. -/
theorem exists_zpow_translation (hR : 0 < R) (z : ℍ) :
    ∃ n : ℤ, (realTranslation (n * R) • z).re / (realTranslation (n * R) • z).im = z.re / z.im ∧
      (realTranslation (n * R) • z).re ^ 2 + (realTranslation (n * R) • z).im ^ 2 ≤ 1 ∧
      exp (-(2 * R)) ≤
        (realTranslation (n * R) • z).re ^ 2 + (realTranslation (n * R) • z).im ^ 2 := by
  set N := z.re ^ 2 + z.im ^ 2 with hN
  have hNpos : 0 < N := by have := z.im_pos; positivity
  refine ⟨-⌈log N / (2 * R)⌉, ?_⟩
  set n : ℤ := -⌈log N / (2 * R)⌉ with hn
  have hre : (realTranslation (n * R) • z).re = exp (n * R) * z.re := by
    rw [← UpperHalfPlane.coe_re, coe_realTranslation_smul]; simp [-Complex.ofReal_exp]
  have him : (realTranslation (n * R) • z).im = exp (n * R) * z.im := by
    rw [← UpperHalfPlane.coe_im, coe_realTranslation_smul]; simp [-Complex.ofReal_exp]
  have hl1 : log N ≤ (⌈log N / (2 * R)⌉ : ℝ) * (2 * R) :=
    (div_le_iff₀ (by linarith)).1 (Int.le_ceil _)
  have hl2 : (⌈log N / (2 * R)⌉ : ℝ) * (2 * R) < log N + 2 * R := by
    have := (Int.ceil_lt_add_one (log N / (2 * R)))
    have h := mul_lt_mul_of_pos_right this (by linarith : 0 < 2 * R)
    rw [add_mul, div_mul_cancel₀ _ (by linarith : 2 * R ≠ 0)] at h
    linarith
  have hval : (exp (n * R) * z.re) ^ 2 + (exp (n * R) * z.im) ^ 2 =
      exp (2 * (n * R) + log N) := by
    rw [exp_add, exp_log hNpos, two_mul, exp_add, hN]; ring
  rw [hre, him, hval, exp_le_one_iff, exp_le_exp, hn]
  push_cast
  refine ⟨mul_div_mul_left _ _ (exp_ne_zero _), ?_, ?_⟩ <;> linarith

/-- Every power of the translation by `R` belongs to a group containing it. -/
theorem realTranslation_intCast_mul_mem {H : Subgroup SL(2, ℝ)} (h : realTranslation R ∈ H)
    (n : ℤ) : realTranslation (n * R) ∈ H := by
  induction n with
  | zero => simp [NearlyFuchsian.realTranslation_zero]
  | succ n ih =>
    push_cast at ih ⊢
    rw [add_mul, one_mul, NearlyFuchsian.realTranslation_add]
    exact H.mul_mem ih h
  | pred n ih =>
    push_cast at ih ⊢
    rw [sub_mul, one_mul, sub_eq_add_neg, NearlyFuchsian.realTranslation_add,
      NearlyFuchsian.realTranslation_neg]
    exact H.mul_mem ih (H.inv_mem h)

/-- A point of height `sinh t` over the axis is the point at some position, moved by `t`. -/
theorem eq_translation_normalMove_smul_I (z : ℍ) :
    z = (realTranslation (log (z.re ^ 2 + z.im ^ 2) / 2) *
      normalMove (arsinh (z.re / z.im))) • UpperHalfPlane.I := by
  have hy := z.im_pos
  set t := arsinh (z.re / z.im) with ht
  have hN : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  have hQ : sinh t = z.re / z.im := sinh_arsinh _
  have hC : cosh t = sqrt (z.re ^ 2 + z.im ^ 2) / z.im := by
    rw [cosh_arsinh, div_pow, show 1 + z.re ^ 2 / z.im ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 by
      field_simp; ring, sqrt_div hN.le, sqrt_sq hy.le]
  have hE : exp (log (z.re ^ 2 + z.im ^ 2) / 2) = sqrt (z.re ^ 2 + z.im ^ 2) := by
    rw [← log_sqrt hN.le, exp_log (sqrt_pos.2 hN)]
  have hS : 0 < sqrt (z.re ^ 2 + z.im ^ 2) := sqrt_pos.2 hN
  have hd : sinh t = 2 * sinh (t / 2) * cosh (t / 2) := by
    rw [← sinh_two_mul, mul_div_cancel₀ t two_ne_zero]
  have hd' : cosh t = cosh (t / 2) ^ 2 + sinh (t / 2) ^ 2 := by
    rw [← cosh_two_mul, mul_div_cancel₀ t two_ne_zero]
  have hdet := cosh_sq_sub_sinh_sq (t / 2)
  have hw : ((normalMove t • UpperHalfPlane.I : ℍ) : ℂ) = ⟨sinh t / cosh t, 1 / cosh t⟩ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, hd, hd']
    apply Complex.ext <;>
      simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh, Complex.div_re, Complex.div_im,
        Complex.normSq] <;> field_simp <;> nlinarith
  apply UpperHalfPlane.ext
  rw [mul_smul, coe_realTranslation_smul, hw, hE]
  apply Complex.ext <;> simp [hQ, hC] <;> field_simp

/-- **The translates of a band about a half cuff cover the plane.**  For `R ≥ 20` every point is
within distance one of a translate of the cuff segment at positions in `[-R, 0]` by the group of
the moves of the plane model. -/
theorem exists_moves_eq (hR : 20 ≤ R) (z : ℍ) :
    ∃ M ∈ Subgroup.closure ({seamMove R, realTranslation R, gluingMove, -1} : Set SL(2, ℝ)),
      ∃ x ∈ Set.Icc (-R) 0, ∃ t : ℝ, |t| ≤ 1 ∧
        z = (M * realTranslation x * normalMove t) • UpperHalfPlane.I := by
  set H := Subgroup.closure ({seamMove R, realTranslation R, gluingMove, -1} : Set SL(2, ℝ))
  have hseam : seamMove R ∈ H := Subgroup.subset_closure (by simp)
  have htr : realTranslation R ∈ H := Subgroup.subset_closure (by simp)
  have hglue : gluingMove ∈ H := Subgroup.subset_closure (by simp)
  set δ := 2 * sinh (halfSeam R) ^ 2
  have hδ : 0 < δ := by have := sinh_halfSeam_pos (by linarith : 0 < R); positivity
  have flip : ∀ w : ℍ, (gluingMove • w).re / (gluingMove • w).im = -(w.re / w.im) := fun w => by
    have h : exp (1 / 2) * exp (-(1 / 2)) = 1 := by rw [← exp_add]; simp
    rw [re_div_im_smul]
    simp [gluingMove]
    field_simp
    linear_combination -w.re * h
  have hdesc : ∀ (k : ℕ) (w : ℍ), |w.re / w.im| ≤ 23 / 20 + k * δ →
      ∃ M ∈ H, |(M • w).re / (M • w).im| ≤ 23 / 20 := by
    intro k
    induction k with
    | zero => exact fun w hw => ⟨1, H.one_mem, by simpa using hw⟩
    | succ k ih =>
      intro w hw
      by_cases hlow : |w.re / w.im| ≤ 23 / 20
      · exact ⟨1, H.one_mem, by simpa using hlow⟩
      obtain ⟨G, hG, hGw⟩ : ∃ G ∈ H, (G • w).re / (G • w).im = |w.re / w.im| := by
        rcases abs_choice (w.re / w.im) with h | h
        · exact ⟨1, H.one_mem, by rw [one_smul, h]⟩
        · exact ⟨gluingMove, hglue, by rw [flip, h]⟩
      obtain ⟨n, hn, hn1, hn2⟩ := exists_zpow_translation (by linarith : 0 < R) (G • w)
      rw [hGw] at hn
      have hTG := H.mul_mem (realTranslation_intCast_mul_mem htr n) hG
      rw [← mul_smul] at hn hn1 hn2
      obtain ⟨N, hN, hNw⟩ : ∃ N ∈ H,
          |((N * (realTranslation (n * R) * G)) • w).re /
            ((N * (realTranslation (n * R) * G)) • w).im| ≤ |w.re / w.im| - δ := by
        rcases exists_seam_height_le hR hn1 hn2 (by rw [hn]; linarith [not_le.1 hlow]) with h | h
        · exact ⟨seamMove R, hseam, by rwa [mul_smul, ← hn]⟩
        · exact ⟨seamMove R * realTranslation R, H.mul_mem hseam htr, by rwa [mul_smul, ← hn]⟩
      obtain ⟨M, hM, hMw⟩ := ih ((N * (realTranslation (n * R) * G)) • w)
        (by push_cast at hw; linarith)
      exact ⟨M * (N * (realTranslation (n * R) * G)), H.mul_mem hM (H.mul_mem hN hTG),
        by rwa [mul_smul]⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((|z.re / z.im| - 23 / 20) / δ)
  obtain ⟨M, hM, hMz⟩ := hdesc k z (by rw [div_le_iff₀ hδ] at hk; linarith)
  obtain ⟨n, hn, hn1, hn2⟩ := exists_zpow_translation (by linarith : 0 < R) (M • z)
  rw [← mul_smul] at hn hn1 hn2
  set M' := realTranslation (n * R) * M with hM'
  set w := M' • z with hw
  have hwN : 0 < w.re ^ 2 + w.im ^ 2 := by have := w.im_pos; positivity
  refine ⟨M'⁻¹, H.inv_mem (H.mul_mem (realTranslation_intCast_mul_mem htr n) hM),
    log (w.re ^ 2 + w.im ^ 2) / 2, ⟨?_, ?_⟩, arsinh (w.re / w.im), ?_, ?_⟩
  · have := log_le_log (exp_pos _) hn2
    rw [log_exp] at this
    linarith
  · linarith [log_nonpos hwN.le hn1]
  · have hsinh : 23 / 20 ≤ sinh 1 := by
      rw [sinh_eq]
      have h1 := Real.exp_one_gt_d9
      have h2 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (-1)]
    rw [← hn] at hMz
    rw [abs_le, ← arsinh_sinh (1 : ℝ), ← arsinh_neg, arsinh_le_arsinh, arsinh_le_arsinh]
    exact abs_le.1 (hMz.trans hsinh)
  · rw [mul_assoc, mul_smul, ← eq_translation_normalMove_smul_I w, hw, inv_smul_smul]

end SurfaceSubgroups
