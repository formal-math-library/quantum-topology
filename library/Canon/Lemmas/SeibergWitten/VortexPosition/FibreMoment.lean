/-
The moments of the zeros of a section in the fibres, in other coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionChange
import Canon.Lemmas.SeibergWitten.VortexPosition.ZeroMoment
import Mathlib.Analysis.Complex.Isometry

/-!
# The moments of the zeros in the fibres

The zeros of a section near a simple sheet lie in small discs in the fibres. The two-form of the
zeros has the integral one over these discs, and its first moment is the centre. If a complex line
in other coordinates is a fibre, then the moments on the line are those in the fibre, up to
factors.

## Main results

* `SeibergWitten.VortexPosition.setIntegral_windingForm_line`: other coordinates.
* `SeibergWitten.VortexPosition.exists_setIntegral_windingForm_eq`: the integrals over discs.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- Integrals over discs in complex linear coordinates. -/
theorem setIntegral_ball_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E)
    {c : ℂ} (hc : c ≠ 0) (a : ℂ) (B : ℝ) :
    ∫ z in ball a (‖c‖ * B), g z = ‖c‖ ^ 2 • ∫ t in ball 0 B, g (a + c * t) := by
  have h1 : ∫ z in ball a (‖c‖ * B), g z = ∫ z in ball 0 (‖c‖ * B), g (a + z) := by
    rw [← (measurePreserving_add_left volume a).setIntegral_preimage_emb
      (measurableEmbedding_addLeft a), preimage_add_ball, sub_self]
  have hc' : ‖c / ‖c‖‖ = 1 := by simp [hc]
  rw [h1, setIntegral_ball_comp_smul _ (norm_pos_iff.2 hc)]
  congr 1
  let u : Circle := ⟨c / ‖c‖, mem_sphere_zero_iff_norm.2 hc'⟩
  have h3 := (rotation u).measurePreserving.setIntegral_preimage_emb
    (rotation u).toHomeomorph.measurableEmbedding (fun t => g (a + ‖c‖ • t)) (ball 0 B)
  have h4 : rotation u ⁻¹' ball 0 B = ball 0 B := by
    rw [LinearIsometryEquiv.preimage_ball, map_zero]
  rw [h4] at h3
  rw [← h3]
  refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
  have : (‖c‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  simp only [rotation_apply]
  congr 2
  simp [u]
  field_simp

/-- **Moments on complex lines** are moments in the fibre. -/
theorem setIntegral_windingForm_line {U : Set (ℂ × ℂ)} (hU : IsOpen U) {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U) {p : ℂ × ℂ}
    {N : ℂ × ℂ →L[ℝ] ℂ × ℂ} {l c : ℂ} (hc : c ≠ 0) (hN : ∀ t, N (l * t, t) = (0, c * t)) {B : ℝ}
    (hB : ∀ z ∈ ball p.2 (‖c‖ * B), (p.1, z) ∈ U) (k : ℕ) :
    ∫ t in ball 0 B, (windingForm (fun q => w (p + N q)) (fun q => (A (p + N q)).comp N) (l * t, t)
      ![(l, 1), (l * I, I)] : ℂ) * t ^ k = ∫ z in ball p.2 (‖c‖ * B),
        (windingForm w A (p.1, z) ![(0, 1), (0, I)] : ℂ) * ((z - p.2) / c) ^ k := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [setIntegral_ball_add_mul _ hc, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
  have h1 (q : ℂ × ℂ) : fderiv ℝ (fun q => p + N q) q = N := by
    rw [fderiv_const_add]
    exact N.fderiv
  have h2 : p + N (l * t, t) = (p.1, p.2 + c * t) := by
    rw [hN]
    ext <;> simp
  have h3 : (p.1, p.2 + c * t) ∈ U := hB _ (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 ht) hc0)
  have h4 := windingForm_comp (p := (l * t, t)) (Ψ := fun q => p + N q) hU hw hA
    (contDiff_const.add N.contDiff).contDiffAt (h2 ▸ h3)
  simp only [h1, h2] at h4
  have h5 : N (l, 1) = c.re • (0, 1) + c.im • (0, I) := by
    have := hN 1
    rw [mul_one, mul_one] at this
    rw [this]
    ext <;> simp
  have h6 : N (l * I, I) = c.re • (0, I) - c.im • (0, 1) := by
    rw [hN]
    refine Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  have h7 : (windingForm w A (p.1, p.2 + c * t)).compContinuousLinearMap N ![(l, 1), (l * I, I)] =
      ‖c‖ ^ 2 * windingForm w A (p.1, p.2 + c * t) ![(0, 1), (0, I)] := by
    set T := windingForm w A (p.1, p.2 + c * t)
    have h8 : T.compContinuousLinearMap N ![(l, 1), (l * I, I)] =
        twoForm T (N (l, 1)) (N (l * I, I)) := by
      rw [twoForm_apply]
      exact congrArg T (by ext i : 1; fin_cases i <;> rfl)
    have h9 (x : ℂ × ℂ) : twoForm T x x = 0 := T.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)
    have h10 : twoForm T (0, I) (0, 1) = -twoForm T (0, 1) (0, I) := by
      have h11 := h9 ((0, 1) + (0, I))
      simp only [map_add, LinearMap.add_apply, h9] at h11
      linarith
    rw [h8, h5, h6, ← twoForm_apply, ← normSq_eq_norm_sq, normSq_apply]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h9, h10]
    ring
  rw [h4, h7, add_sub_cancel_left, mul_div_cancel_left₀ _ hc]
  rw [real_smul]
  push_cast
  ring

/-- **The zeros in the fibres** lie in a small disc around the first moment. Over larger discs the
integral of the two-form of the zeros is one. -/
theorem exists_setIntegral_windingForm_eq (K : ℝ) : ∃ C, 0 < C ∧ ∀ J r δ w A, C ≤ r → C * δ ≤ 1 →
    IsAlongAxis J K → IsNearAxis J K r δ w A → ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖zeroMoment w A ζ‖ ≤ 1 / 4 ∧
      (∀ z, ‖z‖ < 2 → ‖w (ζ, z)‖ ^ 2 < 3 / 4 → ‖z - zeroMoment w A ζ‖ ≤ C / √r) ∧
      ∀ s, C / √r < s → s ≤ 1 → let μ := fun z => (windingForm w A (ζ, z) ![(0, 1), (0, I)] : ℂ)
        ∫ z in ball (zeroMoment w A ζ) s, μ z = 1 ∧
          ∫ z in ball (zeroMoment w A ζ) s, μ z * (z - zeroMoment w A ζ) = 0 := by
  obtain ⟨C₁, hC₁, hKC₁, hthick⟩ := exists_isThickCurve K
  obtain ⟨C₂, hC₂, hmom⟩ := exists_norm_fibreMoment_le C₁
  refine ⟨2 + C₁ + 8 * C₂ + 64 * C₂ ^ 2, by positivity, fun J r δ w A hr hδ hJ hw x hx => ?_⟩
  have hr1 : 0 < r := by nlinarith
  have hr2 : 0 < √r := Real.sqrt_pos.2 hr1
  have hCr : 8 * C₂ * (1 / √r) ≤ 1 := by
    rw [mul_one_div, div_le_one hr2]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hτ := hthick J r w A (by nlinarith) hJ hw.isVortexSection
  have hZ : ∀ p ∈ {p | ‖w p‖ ^ 2 < 3 / 4} ∩ ball 0 2, ‖p.2‖ ≤ δ :=
    fun p hp => hw.norm_le p hp.2 hp.1
  have hδC : 8 * C₂ * δ ≤ 1 ∧ δ ≤ 1 / 2 := by
    rcases le_or_gt δ 0 with h | h
    · exact ⟨by nlinarith, by linarith⟩
    · exact ⟨by nlinarith [mul_pos hC₁ h, mul_nonneg (sq_nonneg C₂) h.le], by
        nlinarith [mul_pos hC₁ h, mul_pos hC₂ h, mul_nonneg (sq_nonneg C₂) h.le]⟩
  have hT := hτ.isStripForm hZ (by linarith)
  have hx2 : x ∈ ball (0 : ℂ) 2 := ball_subset_ball one_le_two hx
  rw [zeroMoment_eq (by linarith) hT hx2]
  have hε : 0 < 1 / √r := by positivity
  obtain ⟨h1, -, h3⟩ := hmom J (1 / √r) δ _ _ hε (by nlinarith [mul_pos hC₂ hε]) (by
      rcases le_or_gt δ 0 with h | h <;> nlinarith [hδC.1]) (hJ.isNearlyStandard.of_le hKC₁)
    hJ.apply_eq hτ (hw.integral_le.trans hKC₁) hw.integral_eq hZ x hx
  set T := (ball (0 : ℂ × ℂ) 2).indicator (windingForm w A)
  have hc : ‖fibreMoment T x‖ ≤ 1 / 4 := by linarith [hδC.1]
  have hCε : C₂ * (1 / √r) ≤ (2 + C₁ + 8 * C₂ + 64 * C₂ ^ 2) / √r := by
    rw [mul_one_div]
    gcongr
    nlinarith
  have hfar (z : ℂ) (hz : ‖z‖ < 2) (hwz : ‖w (x, z)‖ ^ 2 < 3 / 4) :
      ‖z - fibreMoment T x‖ ≤ (2 + C₁ + 8 * C₂ + 64 * C₂ ^ 2) / √r :=
    (h3 z ⟨hwz, mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hx2) hz)⟩).trans hCε
  refine ⟨hc, hfar, fun s hs hs1 => ?_⟩
  have e1 (g : ℂ → ℂ) : ∫ z in ball (fibreMoment T x) s,
      (windingForm w A (x, z) ![(0, 1), (0, I)] : ℂ) * g z =
        ∫ z, (T (x, z) ![(0, 1), (0, I)] : ℂ) * g z := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ball (fibreMoment T x) s) fun z hz => by
        have h2 : T (x, z) = 0 := hτ.indicator_eq_zero fun h => hz (mem_ball_iff_norm.2 ((hfar z
          ((_root_.norm_snd_le (x, z)).trans_lt (mem_ball_zero_iff.1 h.2)) h.1).trans_lt hs))
        simp [h2])
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have h2 : (x, z) ∈ ball (0 : ℂ × ℂ) 2 := by
      refine mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hx2) ?_)
      linarith [norm_sub_norm_le z (fibreMoment T x), mem_ball_iff_norm.1 hz]
    simp only [T, indicator_of_mem h2]
  have e2 : ∫ z, T (x, z) ![(0, 1), (0, I)] = 1 := by
    rw [hT.integral_fibre_eq hx2, ← hw.integral_eq,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1) fun z hz => by
        rw [hT.eq_zero (hδC.2.trans_lt ((by norm_num : (1 / 2 : ℝ) < 1).trans_le
          (by simpa using hz)))]
        rfl]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have h2 : ((0 : ℂ), z) ∈ ball (0 : ℂ × ℂ) 2 :=
      mem_ball_zero_iff.2 (max_lt (by simp) ((mem_ball_zero_iff.1 hz).trans one_lt_two))
    simp only [T, indicator_of_mem h2]
  have e3 : Integrable fun z => (T (x, z) ![(0, 1), (0, I)] : ℂ) :=
    (hT.integrable_apply hx2 _ _).ofReal
  have e4 : Integrable fun z => (T (x, z) ![(0, 1), (0, I)] : ℂ) * z := by
    refine Continuous.integrable_of_hasCompactSupport (.mul (continuous_ofReal.comp ?_)
      continuous_id) (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ) fun z hz => by
        rw [hT.eq_zero (by simpa using hz)]
        simp)
    exact (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp
      (hT.contDiffOn.continuousOn.comp_continuous (by fun_prop) fun z => ⟨hx2, mem_univ z⟩)
  have e5 : ∫ z, (T (x, z) ![(0, 1), (0, I)] : ℂ) = 1 :=
    integral_complex_ofReal.trans (by rw [e2, ofReal_one])
  refine ⟨by simpa only [mul_one, e5] using e1 fun _ => 1, (e1 _).trans ?_⟩
  simp only [mul_sub]
  rw [integral_sub e4 (e3.mul_const _), integral_mul_const, e5, one_mul]
  exact sub_self _

end SeibergWitten.VortexPosition
