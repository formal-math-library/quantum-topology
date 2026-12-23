/-
The slope of a thin sheet of zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisForm
import Canon.Lemmas.SeibergWitten.VortexPosition.ThinSheet

/-!
# The slope of a thin sheet

The two-form of the zeros of a thin sheet near the axis is nearly vertical in the mean: this follows
from the energy of its slope.

## Main result

* `SeibergWitten.VortexPosition.exists_slope`: its slope is small.
-/

open Complex EmbeddedContact MeasureTheory Metric Set

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The mixed part of a two-form on arbitrary vectors. -/
private theorem abs_mixed_le {B : LinearMap.BilinForm ℝ (ℂ × ℂ)} {M : ℝ}
    (h1 : |B (1, 0) (0, 1)| ≤ M) (h2 : |B (1, 0) (0, I)| ≤ M) (h3 : |B (I, 0) (0, 1)| ≤ M)
    (h4 : |B (I, 0) (0, I)| ≤ M) (a b : ℂ) : |B (a, 0) (0, b)| ≤ 4 * M * (‖a‖ * ‖b‖) := by
  have e : B (a, 0) (0, b) = a.re * b.re * B (1, 0) (0, 1) + a.re * b.im * B (1, 0) (0, I) +
      a.im * b.re * B (I, 0) (0, 1) + a.im * b.im * B (I, 0) (0, I) := by
    have ha : ((a, 0) : ℂ × ℂ) = a.re • (1, 0) + a.im • (I, 0) := by ext <;> simp
    have hb : ((0, b) : ℂ × ℂ) = b.re • (0, 1) + b.im • (0, I) := by ext <;> simp
    rw [ha, hb]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hM := (abs_nonneg _).trans h1
  have h5 {s t c : ℝ} (hs : |s| ≤ ‖a‖) (ht : |t| ≤ ‖b‖) (hc : |c| ≤ M) :
      |s * t * c| ≤ ‖a‖ * ‖b‖ * M := by
    rw [abs_mul, abs_mul]
    gcongr
  have := h5 (abs_re_le_norm a) (abs_re_le_norm b) h1
  have := h5 (abs_re_le_norm a) (abs_im_le_norm b) h2
  have := h5 (abs_im_le_norm a) (abs_re_le_norm b) h3
  have := h5 (abs_im_le_norm a) (abs_im_le_norm b) h4
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _).trans ?_
  linarith

/-- The part of a nearly positive two-form that is not vertical. -/
theorem _root_.EmbeddedContact.IsNearlyPositive.abs_sub_vertical_le
    {T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {e l : ℝ} (h : IsNearlyPositive T e) (hl : 0 < l)
    (x y : ℂ × ℂ) : |T ![x, y] - T ![(0, x.2), (0, y.2)]| ≤
      (2 * (T ![(1, 0), (I, 0)] + e) + 8 * (l * (T ![(1, 0), (I, 0)] + e) +
        l⁻¹ * (T ![(0, 1), (0, I)] + e)) + 18 * e) * (‖x‖ * ‖y‖) := by
  have h1 := h.abs_mixed_le (.inl rfl) hl
  have h2 := h.abs_mixed_le (.inr rfl) hl
  have h3 := h.abs_sub_le (1, 0) (0, 1)
  have h4 := h.abs_sub_le (1, 0) (0, I)
  have h5 := h.nonneg
  have h6 := h.horizontal_nonneg
  simp at h3 h4
  simp only [← twoForm_apply] at *
  set B := twoForm T
  set P := l * (B (1, 0) (I, 0) + e) + l⁻¹ * (B (0, 1) (0, I) + e) + e with hP
  have h7 : B (I, 0) (0, -1) = -B (I, 0) (0, 1) := by
    rw [← map_neg]
    simp
  rw [h7, ← neg_add', abs_neg] at h4
  have h8 (a b : ℂ) := abs_mixed_le (B := B) (M := P + e) (by linarith)
    (by
      have := abs_sub (B (I, 0) (0, 1) + B (1, 0) (0, I)) (B (I, 0) (0, 1))
      rw [add_sub_cancel_left] at this
      linarith) (by linarith) (by
      have := abs_add_le (B (I, 0) (0, I) - B (1, 0) (0, 1)) (B (1, 0) (0, 1))
      rw [sub_add_cancel] at this
      linarith) a b
  have h9 : B x y - B (0, x.2) (0, y.2) = (x.1.re * y.1.im - x.1.im * y.1.re) * B (1, 0) (I, 0) +
      B (x.1, 0) (0, y.2) - B (y.1, 0) (0, x.2) := by
    have e1 (z : ℂ × ℂ) : z = z.1.re • (1, 0) + z.1.im • (I, 0) + (0, z.2) := by ext <;> simp
    have e2 (c : ℂ) : ((c, 0) : ℂ × ℂ) = c.re • (1, 0) + c.im • (I, 0) := by ext <;> simp
    conv_lhs => rw [e1 x, e1 y]
    rw [e2 x.1, e2 y.1]
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, B, twoForm_self,
      twoForm_swap T (1, 0) (I, 0), twoForm_swap T (1, 0) (0, x.2), twoForm_swap T (I, 0) (0, x.2)]
    ring
  have h10 : |(x.1.re * y.1.im - x.1.im * y.1.re) * B (1, 0) (I, 0)| ≤
      2 * (‖x‖ * ‖y‖) * (B (1, 0) (I, 0) + 2 * e) := by
    rw [abs_mul]
    have h11 {s t : ℝ} (hs : |s| ≤ ‖x.1‖) (ht : |t| ≤ ‖y.1‖) : |s * t| ≤ ‖x‖ * ‖y‖ := by
      rw [abs_mul]
      exact mul_le_mul (hs.trans (norm_fst_le x)) (ht.trans (norm_fst_le y)) (abs_nonneg _)
        (norm_nonneg _)
    refine mul_le_mul ((abs_sub _ _).trans ?_) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by positivity)
    linarith [h11 (abs_re_le_norm x.1) (abs_im_le_norm y.1),
      h11 (abs_im_le_norm x.1) (abs_re_le_norm y.1)]
  have hM : 0 ≤ P + e := by linarith [(abs_nonneg _).trans h1]
  have h11 : 4 * (P + e) * (‖x.1‖ * ‖y.2‖) ≤ 4 * (P + e) * (‖x‖ * ‖y‖) := by
    gcongr
    exacts [norm_fst_le x, norm_snd_le y]
  have h12 : 4 * (P + e) * (‖y.1‖ * ‖x.2‖) ≤ 4 * (P + e) * (‖y‖ * ‖x‖) := by
    gcongr
    exacts [norm_fst_le y, norm_snd_le x]
  rw [h9]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [hP] at *
  linarith [h8 x.1 y.2, h8 y.1 x.2]

/-- The two-form of the zeros of a thin sheet is nearly positive. -/
private theorem exists_error (K : ℝ) : ∃ C, 0 < C ∧ ∀ {J r σ w A}, IsThinSheet J K r σ w A →
    C * σ ≤ 1 → let T := (ball 0 2).indicator (windingForm w A)
      IsStripForm T 2 (σ ^ 4) ∧ Integrable T ∧ ∫ p, ‖T p‖ ≤ C ∧ ∃ e : ℂ × ℂ → ℝ,
        IntegrableOn e (ball 0 (4 / 3) ×ˢ univ) ∧ ∫ p in ball 0 (4 / 3) ×ˢ univ, e p ≤ C * σ ^ 4 ∧
          (∀ p, IsNearlyPositive (T p) (e p)) ∧ ∀ p, σ ^ 4 < ‖p.2‖ → e p = 0 := by
  obtain ⟨C, hC, h⟩ := exists_isNearlyPositive K
  refine ⟨C * (1 + |K| + K ^ 2), by positivity, fun {J r σ w A} hσ hCσ => ?_⟩
  have hK := hσ.K_pos
  rw [abs_of_pos hK] at *
  have hσ0 := hσ.pos
  have hσ1 : σ ≤ 1 := by linarith [hσ.lt_one]
  have hr := hσ.r_pos
  have h1 : C * K ^ 2 * σ ^ 8 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one hσ0.le hσ1 (n := 8) (by norm_num))
      (by positivity)).trans (le_trans ?_ hCσ)
    gcongr
    nlinarith
  have h2 : C ≤ r := by
    have h3 := hσ.one_div_le
    rw [div_le_iff₀ hr] at h3
    calc C ≤ C * (K ^ 2 * σ ^ 8 * r) := le_mul_of_one_le_right hC.le h3
      _ = C * K ^ 2 * σ ^ 8 * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have h3 : σ ^ 4 ≤ 1 / 4 := (pow_le_of_le_one hσ0.le hσ1 (by norm_num)).trans
    (by linarith [hσ.lt_one])
  obtain ⟨hT, hTi, hTn, e, hei, hen, hep⟩ := h h2 (by positivity) h3 hσ.isAlongAxis
    hσ.isNearAxis.isVortexSection hσ.isNearAxis.integral_le hσ.isNearAxis.norm_le
  have h4 : C ≤ C * (1 + K + K ^ 2) := le_mul_of_one_le_right hC.le (by nlinarith)
  refine ⟨hT, hTi, hTn.trans h4, e, hei, hen.trans ?_, hep⟩
  have h5 : 1 / √r ≤ K * σ ^ 4 := (div_le_iff₀ hσ.sqrt_pos).2 hσ.one_le
  calc C * (σ ^ 4 + 1 / √r) ≤ C * (σ ^ 4 + K * σ ^ 4) := by gcongr
    _ = C * (1 + K) * σ ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg K)) hC.le) (by positivity)

/-- **The slope** of a thin sheet is small in the mean. -/
theorem exists_slope (K : ℝ) : ∃ C, 0 < C ∧ ∀ {J r σ w A}, IsThinSheet J K r σ w A →
    C * σ ≤ 1 → let T := (ball 0 2).indicator (windingForm w A)
      IsStripForm T 2 (σ ^ 4) ∧ Integrable T ∧ ∫ p, ‖T p‖ ≤ C ∧ ∃ Q : ℂ × ℂ → ℝ,
        IntegrableOn Q (ball 0 1 ×ˢ univ) ∧ ∫ p in ball 0 1 ×ˢ univ, Q p ≤ C * σ ^ 2 ∧
          ∀ p x y, |T p ![x, y] - T p ![(0, x.2), (0, y.2)]| ≤ Q p * (‖x‖ * ‖y‖) := by
  obtain ⟨C₁, hC₁, hpos⟩ := exists_error K
  obtain ⟨C₂, hC₂, henergy⟩ := IsStripForm.exists_setIntegral_energy_le
  refine ⟨44 * C₁ + 100 * (C₂ * C₁), by positivity, fun {J r σ w A} h hCσ => ?_⟩
  intro T
  have hσ := h.pos
  have hσ1 : σ ≤ 1 := by linarith [h.lt_one]
  have h0 : 0 ≤ C₂ * C₁ := by positivity
  obtain ⟨hT, hTi, hTn, e, hei, hen, hep, he0⟩ := hpos h (by nlinarith)
  refine ⟨hT, hTi, hTn.trans (by linarith), ?_⟩
  change IsStripForm T 2 (σ ^ 4) at hT
  change Integrable T at hTi
  change ∫ p, ‖T p‖ ≤ C₁ at hTn
  change ∀ p, IsNearlyPositive (T p) (e p) at hep
  clear_value T
  set D := ball (0 : ℂ) (4 / 3) ×ˢ (univ : Set ℂ) with hD
  have hσ4 : σ ^ 4 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hi (x y : ℂ × ℂ) : IntegrableOn (fun p => T p ![x, y] + e p) D :=
    (hT.integrableOn_apply (by norm_num) x y).add hei
  have hTD (x y : ℂ × ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ∫ p in D, (T p ![x, y] + e p) ≤ 2 * C₁ := by
    rw [integral_add (hT.integrableOn_apply (by norm_num) x y) hei]
    have h1 : ∫ p in D, T p ![x, y] ≤ ∫ p in D, ‖T p‖ :=
      setIntegral_mono (hT.integrableOn_apply (by norm_num) x y) hTi.norm.integrableOn fun p => by
        simpa [hx, hy] using (le_abs_self _).trans (abs_twoForm_le (T p) x y)
    have h2 : ∫ p in D, ‖T p‖ ≤ C₁ :=
      (setIntegral_le_integral hTi.norm (.of_forall fun _ => norm_nonneg _)).trans hTn
    have h3 : C₁ * σ ^ 4 ≤ C₁ := mul_le_of_le_one_right hC₁.le hσ4
    linarith
  have h1 := henergy (t := 2 / 3) (A := σ ^ 4) (l := 1) (c := 0) hT (by norm_num) (by norm_num)
    one_pos (by norm_num; exact hei) (fun p _ => hep p) fun p _ hp => by
      rw [sub_zero] at hp
      exact ⟨hT.eq_zero hp, he0 p hp⟩
  norm_num at h1
  rw [← hD] at h1
  have h2 : ∫ p in D, ‖p.2‖ * (T p ![(0, 1), (0, I)] + e p) ≤ σ ^ 4 * (2 * C₁) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hTD (0, 1) (0, I) (by simp) (by simp))
      (by positivity))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (norm_nonneg _)
      (hep p).vertical_nonneg) ((hi _ _).const_mul _) (.of_forall fun p => ?_)
    rcases lt_or_ge (σ ^ 4) ‖p.2‖ with h2 | h2
    · simp [hT.eq_zero h2, he0 p h2]
    · exact mul_le_mul_of_nonneg_right h2 (hep p).vertical_nonneg
  have h3 := hTD (1, 0) (I, 0) (by simp) (by simp)
  have h4 : ∫ p in ball 0 1 ×ˢ univ, (T p ![(1, 0), (I, 0)] + e p) ≤
      (10 * (C₂ * C₁) + C₁) * σ ^ 4 := by
    refine h1.trans ?_
    have h5 : σ ^ 4 * ∫ p in D, e p ≤ σ ^ 4 * C₁ := by
      gcongr
      exact hen.trans (mul_le_of_le_one_right hC₁.le hσ4)
    have h6 : σ ^ 4 * ∫ p in D, (T p ![(1, 0), (I, 0)] + e p) ≤ σ ^ 4 * (2 * C₁) := by gcongr
    calc _ ≤ C₂ / (2 / 3) * (σ ^ 4 * (2 * C₁) + σ ^ 4 * (2 * C₁) + σ ^ 4 * C₁) + C₁ * σ ^ 4 := by
          gcongr
      _ = (15 / 2 * (C₂ * C₁) + C₁) * σ ^ 4 := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  have hsub : ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ) ⊆ D :=
    prod_mono_left (ball_subset_ball (by norm_num))
  have hia := (hi (1, 0) (I, 0)).mono_set hsub
  have hib := (hi (0, 1) (0, I)).mono_set hsub
  have hie := hei.mono_set hsub
  have h5 : ∫ p in ball 0 1 ×ˢ univ, (T p ![(0, 1), (0, I)] + e p) ≤ 2 * C₁ :=
    (setIntegral_mono_set (hi _ _) (.of_forall fun p => (hep p).vertical_nonneg)
      hsub.eventuallyLE).trans (hTD _ _ (by simp) (by simp))
  have h6 : ∫ p in ball 0 1 ×ˢ univ, e p ≤ C₁ * σ ^ 4 :=
    (setIntegral_mono_set hei (.of_forall fun p => (hep p).nonneg) hsub.eventuallyLE).trans hen
  refine ⟨fun p => 2 * (T p ![(1, 0), (I, 0)] + e p) + 8 * ((σ ^ 2)⁻¹ *
    (T p ![(1, 0), (I, 0)] + e p) + (σ ^ 2)⁻¹⁻¹ * (T p ![(0, 1), (0, I)] + e p)) + 18 * e p,
    ((hia.const_mul _).add (((hia.const_mul _).add (hib.const_mul _)).const_mul _)).add
      (hie.const_mul _), ?_, fun p x y => (hep p).abs_sub_vertical_le (by positivity) x y⟩
  have h7 := (integral_add ((hia.const_mul 2).add (((hia.const_mul (σ ^ 2)⁻¹).add
    (hib.const_mul (σ ^ 2)⁻¹⁻¹)).const_mul 8)) (hie.const_mul 18)).trans (congrArg (· + _)
      ((integral_add (hia.const_mul 2) (((hia.const_mul (σ ^ 2)⁻¹).add
        (hib.const_mul (σ ^ 2)⁻¹⁻¹)).const_mul 8)).trans (congrArg (_ + ·)
          ((integral_const_mul _ _).trans (congrArg (8 * ·) (integral_add (hia.const_mul (σ ^ 2)⁻¹)
            (hib.const_mul (σ ^ 2)⁻¹⁻¹)))))))
  refine h7.trans_le ?_
  simp only [integral_const_mul, inv_inv]
  have h8 : (σ ^ 2)⁻¹ * ∫ p in ball 0 1 ×ˢ univ, (T p ![(1, 0), (I, 0)] + e p) ≤
      (10 * (C₂ * C₁) + C₁) * σ ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h4.trans_eq (by ring)
  have h9 : σ ^ 2 * ∫ p in ball 0 1 ×ˢ univ, (T p ![(0, 1), (0, I)] + e p) ≤ σ ^ 2 * (2 * C₁) := by
    gcongr
  have h10 : σ ^ 4 ≤ σ ^ 2 := pow_le_pow_of_le_one hσ.le hσ1 (by norm_num)
  have h11 := mul_le_mul_of_nonneg_left h10 hC₁.le
  have h12 := mul_le_mul_of_nonneg_left h10 h0
  linarith

end SeibergWitten.VortexPosition
