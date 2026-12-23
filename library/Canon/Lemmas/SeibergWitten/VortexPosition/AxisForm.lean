/-
The two-form of zeros near the axis.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.ZeroMoment

/-!
# Zeros near the axis

The zeros of a vortex section lie near the axis.  Their two-form is nearly positive for the standard
complex structure, and the error is small.  So the zeros wind round the axis, or there are none.

## Main results

* `SeibergWitten.VortexPosition.exists_isNearlyPositive`: the two-form is nearly positive.
* `SeibergWitten.VortexPosition.exists_le_norm_sq`: **no zeros**, if they do not wind round the
  axis.
-/

open Complex EmbeddedContact MeasureTheory Metric Set

noncomputable section

namespace SeibergWitten.VortexPosition

theorem _root_.EmbeddedContact.IsNearlyPositive.of_le {T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {e e' : ℝ}
    (h : IsNearlyPositive T e) (he : e ≤ e') : IsNearlyPositive T e' where
  abs_sub_le x y := (h.abs_sub_le x y).trans (by gcongr)
  neg_le x := (neg_le_neg (by gcongr)).trans (h.neg_le x)

/-- **The two-form of zeros near the axis** is nearly positive. -/
theorem exists_isNearlyPositive (K : ℝ) : ∃ C, 0 < C ∧ ∀ {J r δ w A}, C ≤ r → 0 ≤ δ → δ ≤ 1 / 4 →
    IsAlongAxis J K → IsVortexSection J K r (ball 0 2) w A →
    ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K → (∀ p ∈ ball 0 2, ‖w p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ δ) →
    let T := (ball 0 2).indicator (windingForm w A)
    IsStripForm T 2 δ ∧ Integrable T ∧ ∫ p, ‖T p‖ ≤ C ∧ ∃ e : ℂ × ℂ → ℝ,
      IntegrableOn e (ball 0 (4 / 3) ×ˢ univ) ∧
      ∫ p in ball 0 (4 / 3) ×ˢ univ, e p ≤ C * (δ + 1 / √r) ∧
      (∀ p, IsNearlyPositive (T p) (e p)) ∧ ∀ p, δ < ‖p.2‖ → e p = 0 := by
  obtain ⟨C₁, hC₁, hKC₁, hthick⟩ := exists_isThickCurve K
  obtain ⟨C₂, hvol⟩ := exists_volume_le C₁
  refine ⟨C₁ + 16 * C₂ ^ 2 + C₁ ^ 2 * |C₂| + 3 * C₁ ^ 2, by positivity,
    fun {J r δ w A} hr hδ hδ1 hJ hw hwK hwδ => ?_⟩
  intro T
  have h0 : 0 ≤ C₁ ^ 2 * |C₂| := by positivity
  have h0' : 0 ≤ 3 * C₁ ^ 2 := by positivity
  have h0'' : 0 ≤ 16 * C₂ ^ 2 := by positivity
  have hr0 : 0 < r := by linarith
  have hs : 0 < √r := Real.sqrt_pos.2 hr0
  have hε : 0 < 1 / √r := by positivity
  have hτ := hthick J r w A (by linarith) hJ hw
  set S : Set (ℂ × ℂ) := {p | ‖w p‖ ^ 2 < 3 / 4} ∩ ball 0 2 with hS
  have hZ : ∀ p ∈ S, ‖p.2‖ ≤ δ := fun p hp => hwδ p hp.2 hp.1
  have hT := hτ.isStripForm hZ (by linarith)
  have hTi : Integrable T :=
    IntegrableOn.integrable_indicator (f := windingForm w A) hτ.integrableOn measurableSet_ball
  have hTn : ∫ p, ‖T p‖ ≤ C₁ := by
    simp only [T, norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_ball]
    exact hwK.trans hKC₁
  refine ⟨hT, hTi, hTn.trans (by linarith), ?_⟩
  have hSm : MeasurableSet S := by
    have h1 := hw.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball
      (isOpen_lt (continuous_norm.pow 2) continuous_const : IsOpen {z : ℂ | ‖z‖ ^ 2 < 3 / 4})
    rw [hS, inter_comm]
    exact h1.measurableSet
  have hT0 {p : ℂ × ℂ} (hp : p ∉ S) : T p = 0 := hτ.indicator_eq_zero hp
  have hi1 : Integrable (S.indicator fun _ => C₁ / (1 / √r)) :=
    (integrable_indicator_iff hSm).2 (integrableOn_const ((measure_mono inter_subset_right).trans_lt
      measure_ball_lt_top).ne)
  have hi2 : Integrable fun p => 3 * C₁ * δ * ‖T p‖ := hTi.norm.const_mul _
  refine ⟨fun p => S.indicator (fun _ => C₁ / (1 / √r)) p + 3 * C₁ * δ * ‖T p‖,
    (hi1.add hi2).integrableOn, ?_, fun p => ?_, fun p hp => ?_⟩
  · rw [integral_add hi1.integrableOn hi2.integrableOn, setIntegral_indicator hSm,
      setIntegral_const, integral_const_mul, smul_eq_mul]
    have h1 : C₂ * (1 / √r) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ hs]
      have h2 : 4 * |C₂| ≤ √r := Real.le_sqrt_of_sq_le (by
        rw [mul_pow, sq_abs]
        linarith)
      linarith [le_abs_self C₂]
    have h2 := hvol J (1 / √r) _ _ _ hε hτ 0 (3 / 2) (by norm_num)
      (closedBall_subset_ball (by linarith))
    have h3 : volume.real (ball 0 (4 / 3) ×ˢ univ ∩ S) ≤ |C₂| * (1 / √r) ^ 2 * C₁ := by
      have h4 : ball 0 (4 / 3) ×ˢ univ ∩ S ⊆ {p | ‖w p‖ ^ 2 < 3 / 4} ∩ ball 0 (3 / 2) :=
        fun p hp => ⟨hp.2.1, mem_ball_zero_iff.2 (max_lt
          ((mem_ball_zero_iff.1 hp.1.1).trans (by norm_num)) (by linarith [hZ p hp.2]))⟩
      have h5 : ∫ q in ball 0 (3 / 2 + C₂ * (1 / √r)), ‖windingForm w A q‖ ≤ C₁ :=
        (setIntegral_mono_set hτ.integrableOn.norm (.of_forall fun _ => norm_nonneg _)
          (ball_subset_ball (by linarith)).eventuallyLE).trans (hwK.trans hKC₁)
      have h6 : 0 ≤ ∫ q in ball 0 (3 / 2 + C₂ * (1 / √r)), ‖windingForm w A q‖ :=
        integral_nonneg fun _ => norm_nonneg _
      refine (measureReal_mono h4 ((measure_mono inter_subset_right).trans_lt
        measure_ball_lt_top).ne).trans (h2.trans ?_)
      gcongr
      exact le_abs_self C₂
    have h4 : ∫ p in ball 0 (4 / 3) ×ˢ univ, ‖T p‖ ≤ C₁ :=
      (setIntegral_le_integral hTi.norm (.of_forall fun _ => norm_nonneg _)).trans hTn
    calc _ ≤ |C₂| * (1 / √r) ^ 2 * C₁ * (C₁ / (1 / √r)) + 3 * C₁ * δ * C₁ := by gcongr
      _ = C₁ ^ 2 * |C₂| * (1 / √r) + 3 * C₁ ^ 2 * δ := by
        field_simp
      _ ≤ _ := by
        rw [mul_add, add_comm]
        gcongr <;> linarith
  · by_cases hp : p ∈ S
    · have h1 := hτ.isNearlyPositive (hJ.isNearlyStandard.of_le hKC₁) (q := (p.1, 0))
        (mem_ball_zero_iff.2 (by
          simpa using (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp.2)))
        (hJ.apply_eq p.1 ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp.2))) hp.2
      have h2 : T p = windingForm w A p := indicator_of_mem hp.2 _
      have h3 : ‖p - (p.1, 0)‖ ≤ δ := by
        have : p - (p.1, 0) = (0, p.2) := by ext <;> simp
        rw [this]
        simpa using hZ p hp
      beta_reduce
      rw [h2, indicator_of_mem hp]
      exact h1.of_le (by gcongr)
    · rw [hT0 hp]
      exact IsNearlyPositive.of_le (e := 0) ⟨by simp, by simp⟩
        (add_nonneg (indicator_nonneg (fun _ _ => by positivity) p) (by positivity))
  · have h1 : p ∉ S := fun h => hp.not_ge (hZ p h)
    simp only [indicator_of_notMem h1, hT0 h1, norm_zero, mul_zero, add_zero]

/-- **The mass of zeros near the axis** is small if they do not wind round it. -/
private theorem exists_integral_le (K : ℝ) : ∃ C, 0 < C ∧ ∀ {J r δ w A}, C ≤ r → 0 ≤ δ →
    δ ≤ 1 / 4 → IsAlongAxis J K → IsVortexSection J K r (ball 0 2) w A →
    ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K → (∀ p ∈ ball 0 2, ‖w p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ δ) →
    ∫ z in ball 0 1, windingForm w A (0, z) ![(0, 1), (0, I)] = 0 →
      ∫ p in ball 0 1, ‖windingForm w A p‖ ≤ C * (δ + 1 / √r) := by
  obtain ⟨C₁, hC₁, hpos⟩ := exists_isNearlyPositive K
  obtain ⟨C₂, hC₂, henergy⟩ := IsStripForm.exists_setIntegral_energy_le
  refine ⟨1 + 60 * C₁ + 60 * (C₂ * C₁), by positivity,
    fun {J r δ w A} hr hδ hδ1 hJ hw hwK hwδ hw0 => ?_⟩
  have h0 : 0 ≤ C₂ * C₁ := by positivity
  have hr1 : 1 ≤ √r := Real.one_le_sqrt.2 (by linarith)
  have hr' : 1 / √r ≤ 1 := by rwa [div_le_one (by linarith)]
  obtain ⟨hT, hTi, hTn, e, hei, hen, hep, he0⟩ := hpos (by linarith) hδ hδ1 hJ hw hwK hwδ
  set T := (ball 0 2).indicator (windingForm w A) with hTw
  set E := δ + 1 / √r with hE
  have hE0 : 0 ≤ E := by positivity
  have hδE : δ ≤ E := le_add_of_nonneg_right (by positivity)
  have hE2 : E ≤ 2 := by linarith
  set D := ball (0 : ℂ) (4 / 3) ×ˢ (univ : Set ℂ) with hD
  -- the vertical part
  have h1 : ∫ z, T (0, z) ![(0, 1), (0, I)] = 0 := by
    rw [← hw0, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1) fun z hz => by
      rw [hT.eq_zero (p := (0, z)) (lt_of_lt_of_le (by linarith) (not_lt.1 fun h =>
        hz (mem_ball_zero_iff.2 h)))]
      rfl]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have h2 : ((0 : ℂ), z) ∈ ball 0 2 := mem_ball_zero_iff.2 (max_lt (by simp)
      ((mem_ball_zero_iff.1 hz).trans one_lt_two))
    simp only [hTw, indicator_of_mem h2]
  have h2 {s : ℝ} (hs : s < 2) : ∫ p in ball 0 s ×ˢ univ, T p ![(0, 1), (0, I)] = 0 := by
    rw [(setIntegral_strip (hT.integrableOn_apply hs _ _)).2.2]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
      (hT.integral_fibre_eq (ball_subset_ball hs.le hz)).trans h1
  have hi (x y : ℂ × ℂ) : IntegrableOn (fun p => T p ![x, y] + e p) D :=
    (hT.integrableOn_apply (by norm_num) x y).add hei
  have h3 : ∫ p in D, (T p ![(0, 1), (0, I)] + e p) ≤ C₁ * E := by
    rw [integral_add (hT.integrableOn_apply (by norm_num) _ _) hei, h2 (by norm_num), zero_add]
    exact hen
  -- the horizontal part
  have h4 : ∫ p in D, (T p ![(1, 0), (I, 0)] + e p) ≤ 3 * C₁ := by
    rw [integral_add (hT.integrableOn_apply (by norm_num) _ _) hei]
    have h5 : ∫ p in D, T p ![(1, 0), (I, 0)] ≤ ∫ p in D, ‖T p‖ :=
      setIntegral_mono (hT.integrableOn_apply (by norm_num) _ _) hTi.norm.integrableOn fun p => by
        simpa using (le_abs_self _).trans (abs_twoForm_le (T p) (1, 0) (I, 0))
    have h6 : ∫ p in D, ‖T p‖ ≤ C₁ :=
      (setIntegral_le_integral hTi.norm (.of_forall fun _ => norm_nonneg _)).trans hTn
    nlinarith
  have h5 := henergy (t := 2 / 3) (A := δ) (l := 1) (c := 0) hT (by norm_num) (by norm_num)
    one_pos (by norm_num; exact hei) (fun p _ => hep p) fun p _ hp => by
      rw [sub_zero] at hp
      exact ⟨hT.eq_zero hp, he0 p hp⟩
  norm_num at h5
  rw [← hD] at h5
  have h6 : ∫ p in D, ‖p.2‖ * (T p ![(0, 1), (0, I)] + e p) ≤ δ * (C₁ * E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hδ)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (norm_nonneg _)
      (hep p).vertical_nonneg) ((hi _ _).const_mul _) (.of_forall fun p => ?_)
    rcases lt_or_ge δ ‖p.2‖ with h6 | h6
    · simp [hT.eq_zero h6, he0 p h6]
    · exact mul_le_mul_of_nonneg_right h6 (hep p).vertical_nonneg
  have h7 : ∫ p in ball 0 1 ×ˢ univ, (T p ![(1, 0), (I, 0)] + e p) ≤
      (6 * (C₂ * C₁) + C₁) * E := by
    have h8 : 0 ≤ C₁ * E := by positivity
    have h9 : δ * (∫ p in D, (T p ![(1, 0), (I, 0)] + e p)) ≤ 3 * (C₁ * E) :=
      calc _ ≤ δ * (3 * C₁) := by gcongr
        _ ≤ E * (3 * C₁) := by gcongr
        _ = _ := by ring
    have h10 : δ * (C₁ * E) ≤ 1 / 4 * (C₁ * E) := by gcongr
    have h11 : δ * (∫ p in D, e p) ≤ 1 / 4 * (C₁ * E) := le_trans (by gcongr) h10
    refine h5.trans ?_
    calc _ ≤ C₂ / (2 / 3) * (3 * (C₁ * E) + 1 / 4 * (C₁ * E) + 1 / 4 * (C₁ * E)) + C₁ * E := by
          gcongr
          exact h6.trans h10
      _ = (21 / 4 * (C₂ * C₁) + C₁) * E := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  have hsub : ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ) ⊆ D :=
    prod_mono_left (ball_subset_ball (by norm_num))
  have h8 : ∫ p in ball 0 1 ×ˢ univ, e p ≤ C₁ * E :=
    (setIntegral_mono_set hei (.of_forall fun p => (hep p).nonneg) hsub.eventuallyLE).trans hen
  have hi1 : IntegrableOn (fun p => 10 * (T p ![(1, 0), (I, 0)] + e p)) (ball 0 1 ×ˢ univ) :=
    ((hi _ _).mono_set hsub).const_mul _
  have hi2 : IntegrableOn (fun p => 10 * T p ![(0, 1), (0, I)]) (ball 0 1 ×ˢ univ) :=
    (hT.integrableOn_apply one_lt_two _ _).const_mul _
  have hi3 : IntegrableOn (fun p => 10 * (T p ![(1, 0), (I, 0)] + e p) +
      10 * T p ![(0, 1), (0, I)]) (ball 0 1 ×ˢ univ) := hi1.add hi2
  have hi4 : IntegrableOn (fun p => 50 * e p) (ball 0 1 ×ˢ univ) := (hei.mono_set hsub).const_mul _
  calc ∫ p in ball 0 1, ‖windingForm w A p‖ = ∫ p in ball 0 1, ‖T p‖ :=
        setIntegral_congr_fun measurableSet_ball fun p hp => by
          simp only [hTw, indicator_of_mem (ball_subset_ball one_le_two hp)]
    _ ≤ ∫ p in ball 0 1 ×ˢ univ, ‖T p‖ :=
      setIntegral_mono_set hTi.norm.integrableOn (.of_forall fun _ => norm_nonneg _)
        (LE.le.eventuallyLE fun p hp => ⟨mem_ball_zero_iff.2
          ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp)), mem_univ _⟩)
    _ ≤ ∫ p in ball 0 1 ×ˢ univ, (10 * (T p ![(1, 0), (I, 0)] + e p) +
          10 * T p ![(0, 1), (0, I)] + 50 * e p) :=
      setIntegral_mono hTi.norm.integrableOn (hi3.add hi4) fun p => by
        linarith [(hep p).norm_le]
    _ = 10 * (∫ p in ball 0 1 ×ˢ univ, (T p ![(1, 0), (I, 0)] + e p)) +
          50 * ∫ p in ball 0 1 ×ˢ univ, e p := by
      rw [integral_add hi3 hi4, integral_add hi1 hi2, integral_const_mul,
        integral_const_mul, integral_const_mul, h2 one_lt_two, mul_zero, add_zero]
    _ ≤ 10 * ((6 * (C₂ * C₁) + C₁) * E) + 50 * (C₁ * E) := by gcongr
    _ = (60 * C₁ + 60 * (C₂ * C₁)) * E := by ring
    _ ≤ _ := by
      gcongr
      linarith

/-- **No zeros near the axis**, if they do not wind round it. -/
theorem exists_le_norm_sq (K : ℝ) : ∃ C, 0 < C ∧ ∀ {J r δ w A}, C ≤ r → 0 ≤ δ → C * δ ≤ 1 →
    IsAlongAxis J K → IsVortexSection J K r (ball 0 2) w A →
    ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K → (∀ p ∈ ball 0 2, ‖w p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ δ) →
    ∫ z in ball 0 1, windingForm w A (0, z) ![(0, 1), (0, I)] = 0 →
      ∀ z ∈ ball (0 : ℂ) 2, 3 / 4 ≤ ‖w (0, z)‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hKC₁, hthick⟩ := exists_isThickCurve K
  obtain ⟨C₂, hC₂, hmass⟩ := exists_integral_le K
  obtain ⟨C₃, hC₃, hsq⟩ := exists_sq_le_integral_norm C₁
  set s := min (1 / 2) C₃⁻¹
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  set b := 4 + C₁ + C₂ + C₃ / s + 3 * (C₃ * C₂) / s ^ 2 with hb
  have hb0 : 0 ≤ C₃ / s := by positivity
  have hb1 : 0 ≤ 3 * (C₃ * C₂) / s ^ 2 := by positivity
  have hb4 : 4 ≤ b := by linarith
  have hb0' : 0 < b := by linarith
  refine ⟨b ^ 2, pow_pos hb0' 2, fun {J r δ w A} hr hδ hδb hJ hw hwK hwδ hw0 z hz =>
    not_lt.1 fun hlt => ?_⟩
  have hbb : b ≤ b ^ 2 := by nlinarith
  have hbr : b ≤ √r := Real.le_sqrt_of_sq_le hr
  have hr' : 1 / √r ≤ 1 / b := by gcongr
  have hδ' : δ ≤ 1 / b := by
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact (mul_le_mul_of_nonneg_right hbb hδ).trans hδb
  have hb' : 1 / b ≤ 1 / 4 := by gcongr
  have h1 := hmass (by linarith) hδ (hδ'.trans hb') hJ hw hwK hwδ hw0
  have h2 : ((0 : ℂ), z) ∈ ball 0 2 := mem_ball_zero_iff.2 (max_lt (by simp)
    (mem_ball_zero_iff.1 hz))
  have h3 : ‖((0 : ℂ), z)‖ ≤ 1 / 4 := max_le (by simp) ((hwδ _ h2 hlt).trans (hδ'.trans hb'))
  have h4 : s ≤ 1 / 2 := min_le_left _ _
  have h5 := hsq J (1 / √r) _ _ _ (one_div_pos.2 (hb0'.trans_le hbr))
    (hJ.isNearlyStandard.of_le hKC₁)
    (hthick J r w A (by linarith) hJ hw) (0, z) hlt s ?_ (min_le_right _ _)
    (closedBall_subset_ball' (by rw [dist_zero_right]; linarith))
  · have h6 : ball ((0 : ℂ), z) s ⊆ ball 0 1 :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have h7 : IntegrableOn (fun p => ‖windingForm w A p‖) (ball 0 1) :=
      ((hthick J r w A (by linarith) hJ hw).integrableOn.mono_set
        (ball_subset_ball one_le_two)).norm
    have h8 : s ^ 2 ≤ 2 * (C₃ * C₂) / b :=
      calc s ^ 2 ≤ C₃ * ∫ p in ball ((0 : ℂ), z) s, ‖windingForm w A p‖ := h5
        _ ≤ C₃ * ∫ p in ball 0 1, ‖windingForm w A p‖ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set h7 (.of_forall fun _ => norm_nonneg _)
            h6.eventuallyLE) hC₃.le
        _ ≤ C₃ * (C₂ * (1 / b + 1 / b)) := by
          gcongr
          exact h1.trans (by gcongr)
        _ = _ := by ring
    have h9 : 3 * (C₃ * C₂) / s ^ 2 ≤ b := by linarith
    rw [le_div_iff₀ hb0'] at h8
    rw [div_le_iff₀ (by positivity)] at h9
    linarith [mul_pos hC₃ hC₂]
  · have h6 : C₃ / s ≤ b := by linarith
    calc C₃ * (1 / √r) ≤ C₃ * (1 / b) := by gcongr
      _ ≤ s := by
        rwa [mul_one_div, div_le_comm₀ hb0' hs]

end SeibergWitten.VortexPosition
