/-
The first moment of the two-form of the zeros near a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.Flat
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic

/-!
# The first moment of the zeros

A thick curve with one sheet near a holomorphic disc lies over each point in a disc whose radius is
its width. So its first moment in the fibres is a nearly holomorphic function whose graph is near
the curve. This applies to the zeros of vortex sections.

## Main results

* `EmbeddedContact.exists_norm_fibreMoment_le`: thick curves with one sheet.
* `SeibergWitten.VortexPosition.exists_norm_zeroMoment_le`: the zeros of sections.
-/

open Complex MeasureTheory Metric Set
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff Real

noncomputable section

namespace EmbeddedContact

/-- **The first moment** of a thick curve with one sheet near the axis. -/
theorem exists_norm_fibreMoment_le (K : ℝ) : ∃ C, 0 < C ∧ ∀ J ε δ Z τ, 0 < ε → C * ε ≤ 1 →
    C * δ ≤ 1 → IsNearlyStandard J K (ball 0 2) → (∀ x, ‖x‖ < 2 → ∀ y, J (x, 0) y = I • y) →
    IsThickCurve J K ε (ball 0 2) Z τ → ∫ p in ball 0 2, ‖τ p‖ ≤ K →
    ∫ z in ball 0 1, τ (0, z) ![(0, 1), (0, I)] = 1 → (∀ p ∈ Z ∩ ball 0 2, ‖p.2‖ ≤ δ) →
      ∀ x ∈ ball (0 : ℂ) 1, ‖fibreMoment ((ball 0 2).indicator τ) x‖ ≤ C * (δ + ε) ∧
        ‖wirtingerBar (fibreMoment ((ball 0 2).indicator τ)) x‖ ≤ C * (δ + ε) ∧
          ∀ z, (x, z) ∈ Z ∩ ball 0 2 →
            ‖z - fibreMoment ((ball 0 2).indicator τ) x‖ ≤ C * ε := by
  rcases lt_or_ge K 0 with hK | hK
  · exact ⟨1, one_pos, fun J ε δ Z τ _ _ _ _ _ _ h =>
      absurd (h.trans_lt hK) (not_lt.2 (integral_nonneg fun _ => norm_nonneg _))⟩
  obtain ⟨δ₁, L, hδ₁, hL, hflat⟩ := exists_flat K one_pos
  set M := L + K * π * L ^ 3 with hM
  have hM0 : 0 < M := by positivity
  set C := 1 + M + π * L ^ 2 * (K + 3 * K ^ 2) + 1 / δ₁ with hC
  have hC1 : 0 ≤ π * L ^ 2 * (K + 3 * K ^ 2) := by positivity
  have hC2 : 0 < 1 / δ₁ := by positivity
  refine ⟨C, by positivity, fun J ε δ Z τ hε hCε hCδ hJ hJ0 hτ hmass hone hZ x hx => ?_⟩
  have hle {t : ℝ} (ht : C * t ≤ 1) : t ≤ δ₁ := by
    rcases le_or_gt t 0 with h | h
    · exact h.trans hδ₁.le
    · have h1 : 1 / δ₁ * t ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) h.le).trans ht
      rwa [one_div_mul_eq_div, div_le_one hδ₁] at h1
  have hδ1 : δ < 1 := by
    by_contra! h
    nlinarith
  set T := (ball 0 2).indicator τ
  have hT : IsStripForm T 2 δ := hτ.isStripForm hZ (by linarith)
  have hx2 : x ∈ ball (0 : ℂ) 2 := ball_subset_ball one_le_two hx
  obtain ⟨c, hc⟩ := hflat J ε Z τ hε (hle hCε) hJ hJ0 hτ hmass hone
    (fun p hp => (hZ p hp).trans (hle hCδ)) x (mem_ball_zero_iff.1 hx).le (L * ε) le_rfl
  replace hc (z : ℂ) (hz : (x, z) ∈ Z ∩ ball 0 2) : ‖z - c‖ ≤ L * ε := by
    simpa using hc (x, z) hz (by simp; positivity) (mem_ball_zero_iff.1 hx).le
  -- the support in the fibre
  have hT0 (z : ℂ) (hz : z ∉ closedBall c (L * ε)) : T (x, z) = 0 :=
    hτ.indicator_eq_zero fun h => hz (mem_closedBall_iff_norm.2 (hc z h))
  have hTn (p : ℂ × ℂ) : ‖T p‖ ≤ K / ε ^ 2 := by
    by_cases hp : p ∈ ball 0 2
    · exact (congrArg norm (indicator_of_mem hp τ)).trans_le (hτ.norm_le p hp)
    · exact (congrArg norm (indicator_of_notMem hp τ)).trans_le (by rw [norm_zero]; positivity)
  have hvol : volume.real (closedBall c (L * ε)) = π * (L * ε) ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall]
    simp [hε.le, hL.le, mul_comm]
  have hμ : Integrable fun z => T (x, z) ![(0, 1), (0, I)] := hT.integrable_apply hx2 _ _
  have h1 : ∫ z, T (x, z) ![(0, 1), (0, I)] = 1 := by
    rw [hT.integral_fibre_eq hx2, ← hone, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ball 0 1) fun z hz => by
        rw [hT.eq_zero (hδ1.trans_le (by simpa using hz))]
        rfl]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have h2 : ((0 : ℂ), z) ∈ ball 0 2 :=
      mem_ball_zero_iff.2 (max_lt (by simp) ((mem_ball_zero_iff.1 hz).trans one_lt_two))
    simp only [T, indicator_of_mem h2]
  have h2 : ‖fibreMoment T x - c‖ ≤ K * π * L ^ 3 * ε := by
    have e : fibreMoment T x - c = ∫ z in closedBall c (L * ε),
        (T (x, z) ![(0, 1), (0, I)] : ℂ) * (z - c) := by
      have hi (g : ℂ → ℂ) (hg : Continuous g) : IntegrableOn
          (fun z => (T (x, z) ![(0, 1), (0, I)] : ℂ) * g z) (closedBall c (L * ε)) :=
        hμ.ofReal.integrableOn.mul_continuousOn hg.continuousOn (isCompact_closedBall _ _)
      have h2 : ∫ z in closedBall c (L * ε), (T (x, z) ![(0, 1), (0, I)] : ℂ) * c = c := by
        rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero
          fun z hz => by simp [hT0 z hz], integral_complex_ofReal, h1, ofReal_one, one_mul]
      simp only [mul_sub]
      rw [integral_sub (hi (fun z => z) continuous_id) (hi (fun _ => c) continuous_const), h2,
        fibreMoment, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hT0 z hz]]
    rw [e]
    refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
      (C := K / ε ^ 2 * (L * ε)) fun z hz => ?_).trans_eq ?_
    · rw [norm_mul, norm_real]
      refine mul_le_mul ((abs_twoForm_le _ _ _).trans ?_) (mem_closedBall_iff_norm.1 hz)
        (norm_nonneg _) (by positivity)
      simpa using hTn (x, z)
    · rw [hvol]
      field_simp
  have h3 (z : ℂ) (hz : (x, z) ∈ Z ∩ ball 0 2) : ‖z - fibreMoment T x‖ ≤ M * ε := by
    have h4 := norm_sub_le_norm_sub_add_norm_sub z c (fibreMoment T x)
    rw [norm_sub_rev c] at h4
    exact h4.trans ((add_le_add (hc z hz) h2).trans_eq (by rw [hM]; ring))
  obtain ⟨z, hz⟩ : ∃ z, (x, z) ∈ Z ∩ ball 0 2 := by
    by_contra! h
    simp [fun z => hτ.indicator_eq_zero (h z), T] at h1
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hZ _ hz)
  refine ⟨?_, ?_, fun z hz => (h3 z hz).trans (by gcongr; linarith)⟩
  · have h4 := norm_sub_norm_le (fibreMoment T x) z
    rw [norm_sub_rev] at h4
    have h5 := h3 z hz
    have h6 := hZ _ hz
    nlinarith
  · refine (hT.norm_wirtingerBar_fibreMoment_le hx2 (e := (closedBall c (L * ε)).indicator
      fun _ => K / ε + 3 * K * δ * (K / ε ^ 2))
        ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const measure_closedBall_lt_top.ne)) fun z a b => ?_).trans ?_
    · rcases em ((x, z) ∈ Z ∩ ball 0 2) with h | h
      · have h4 := hτ.isNearlyPositive (q := (x, 0)) hJ (mem_ball_zero_iff.2 (by simpa using hx2))
          (hJ0 x (mem_ball_zero_iff.1 hx2)) h.2
        have h5 := h4.abs_sub_le a b
        rw [indicator_of_mem (mem_closedBall_iff_norm.2 (hc z h))]
        simp only [T, indicator_of_mem h.2]
        refine h5.trans ?_
        have h6 : ‖(x, z) - (x, 0)‖ ≤ δ := by simpa using hZ _ h
        gcongr
        exact hτ.norm_le _ h.2
      · have h4 : T (x, z) = 0 := hτ.indicator_eq_zero h
        rw [h4]
        have h5 : 0 ≤ (closedBall c (L * ε)).indicator
            (fun _ => K / ε + 3 * K * δ * (K / ε ^ 2)) z :=
          indicator_nonneg (fun _ _ => by positivity) z
        simp
        positivity
    · rw [integral_indicator measurableSet_closedBall, setIntegral_const, hvol, smul_eq_mul]
      have h4 : π * (L * ε) ^ 2 * (K / ε + 3 * K * δ * (K / ε ^ 2)) =
          π * L ^ 2 * (K * ε + 3 * K ^ 2 * δ) := by
        field_simp
      rw [h4]
      have h5 : π * L ^ 2 * (K * ε + 3 * K ^ 2 * δ) ≤ π * L ^ 2 * (K + 3 * K ^ 2) * (δ + ε) := by
        rw [mul_assoc _ _ (δ + ε)]
        gcongr
        nlinarith [mul_nonneg hK hδ0, mul_nonneg (sq_nonneg K) hε.le]
      refine h5.trans ?_
      gcongr
      linarith

end EmbeddedContact

namespace SeibergWitten.VortexPosition

open EmbeddedContact

/-- The two-form of the zeros of a vortex section is a thick curve. -/
theorem exists_isThickCurve (K : ℝ) : ∃ C, 0 < C ∧ K ≤ C ∧ ∀ J r w A, C ≤ r → IsAlongAxis J K →
    IsVortexSection J K r (ball 0 2) w A →
      IsThickCurve J C (1 / √r) (ball 0 2) {p | ‖w p‖ ^ 2 < 3 / 4} (windingForm w A) := by
  obtain ⟨K', h⟩ := exists_isThickCurve_of_isVortexSection K
  refine ⟨1 + |K| + |K'|, by positivity, by linarith [le_abs_self K, abs_nonneg K'],
    fun J r w A hr hJ hw => ?_⟩
  have h1 := le_abs_self K'
  have h2 := abs_nonneg K
  have hr0 : 0 < r := by linarith [abs_nonneg K']
  exact (h J r _ w A (by linarith) isOpen_ball hJ.isNearlyStandard hw).of_le (by positivity)
    (by linarith)

/-- The first moment is that of the two-form extended by zero. -/
theorem zeroMoment_eq {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {δ : ℝ} (hδ : δ < 1)
    (h : IsStripForm ((ball 0 2).indicator (windingForm w A)) 2 δ) {x : ℂ} (hx : x ∈ ball 0 2) :
    zeroMoment w A x = fibreMoment ((ball 0 2).indicator (windingForm w A)) x := by
  rw [fibreMoment, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1) fun z hz => by
    rw [h.eq_zero (hδ.trans_le (by simpa using hz))]
    simp]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have h2 : (x, z) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_zero_iff.2
    (max_lt (mem_ball_zero_iff.1 hx) ((mem_ball_zero_iff.1 hz).trans one_lt_two))
  simp only [indicator_of_mem h2]

/-- **The first moment** is near the zeros and nearly holomorphic. -/
theorem exists_norm_zeroMoment_le (K : ℝ) : ∃ C, 0 < C ∧ ∀ J r δ w A, C ≤ r → C * δ ≤ 1 →
    1 ≤ K * δ * √r → IsAlongAxis J K → IsNearAxis J K r δ w A →
      ContDiffOn ℝ 1 (zeroMoment w A) (ball 0 1) ∧ ∀ ζ ∈ ball (0 : ℂ) 1,
        ‖zeroMoment w A ζ‖ ≤ C * δ ∧ ‖wirtingerBar (zeroMoment w A) ζ‖ ≤ C * δ ∧
          ∀ z ∈ ball (0 : ℂ) 1, ‖w (ζ, z)‖ ^ 2 < 3 / 4 → ‖z - zeroMoment w A ζ‖ ≤ C / √r := by
  obtain ⟨C₁, hC₁, hKC₁, hthick⟩ := exists_isThickCurve K
  obtain ⟨C₂, hC₂, hmom⟩ := exists_norm_fibreMoment_le C₁
  refine ⟨1 + C₁ + C₂ ^ 2 + C₂ * (1 + |K|), by positivity, fun J r δ w A hr hδ hKδ hJ hw => ?_⟩
  have h0 : 0 ≤ C₂ * |K| := by positivity
  have hr1 : 0 < r := by nlinarith
  have hr2 : 0 < √r := Real.sqrt_pos.2 hr1
  have hK : 0 ≤ K := hw.isVortexSection.nonneg hr1 (mem_ball_self two_pos)
  rw [abs_of_nonneg hK] at *
  have hδ0 : 0 < δ := by
    by_contra! h
    have h1 : K * δ * √r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hK h) hr2.le
    linarith
  have hε : 1 / √r ≤ K * δ := (div_le_iff₀ hr2).2 hKδ
  have hτ := hthick J r w A (by nlinarith) hJ hw.isVortexSection
  have hZ : ∀ p ∈ {p | ‖w p‖ ^ 2 < 3 / 4} ∩ ball 0 2, ‖p.2‖ ≤ δ :=
    fun p hp => hw.norm_le p hp.2 hp.1
  have hδ1 : δ < 1 := by nlinarith
  have hT := hτ.isStripForm hZ (by linarith)
  have heq {x : ℂ} (hx : x ∈ ball 0 1) := zeroMoment_eq hδ1 hT (ball_subset_ball one_le_two hx)
  refine ⟨(hT.contDiffOn_fibreMoment.mono (ball_subset_ball one_le_two)).congr fun x hx => heq hx,
    fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hmom J (1 / √r) δ _ _ (by positivity) (by
      rw [mul_one_div, div_le_one hr2]
      exact Real.le_sqrt_of_sq_le (by linarith)) (by nlinarith) (hJ.isNearlyStandard.of_le hKC₁)
    hJ.apply_eq hτ (hw.integral_le.trans hKC₁) hw.integral_eq hZ x hx
  have h4 : C₂ * (δ + 1 / √r) ≤ (1 + C₁ + C₂ ^ 2 + C₂ * (1 + K)) * δ := by
    have h5 : 0 ≤ (1 + C₁ + C₂ ^ 2) * δ := by positivity
    have h6 := mul_le_mul_of_nonneg_left hε hC₂.le
    linarith
  have h5 : wirtingerBar (zeroMoment w A) x =
      wirtingerBar (fibreMoment ((ball 0 2).indicator (windingForm w A))) x := by
    have h6 := (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy => heq hy).fderiv_eq
      (𝕜 := ℝ)
    rw [wirtingerBar, h6, wirtingerBar]
  rw [h5, heq hx]
  refine ⟨h1.trans h4, h2.trans h4, fun z hz hwz => ?_⟩
  rw [div_eq_mul_one_div]
  refine (h3 z ⟨hwz, mem_ball_zero_iff.2 (max_lt ((mem_ball_zero_iff.1 hx).trans one_lt_two)
    ((mem_ball_zero_iff.1 hz).trans one_lt_two))⟩).trans ?_
  gcongr
  nlinarith

end SeibergWitten.VortexPosition
