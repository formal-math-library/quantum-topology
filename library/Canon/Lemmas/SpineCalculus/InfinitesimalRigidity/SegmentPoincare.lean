/-
A segment inequality of Poincaré type on convex compact sets.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Periodize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The mean oscillation on a convex compact set

The double integral of the oscillation of a map over a convex compact set is at most a multiple of
the integral of the norm of its differential, and so of the norm of its framed differential.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_integral_dist_le`
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace SpineCalculus.InfinitesimalRigidity

variable {C : Set (ℂ × ℝ)} {φ : ℂ × ℝ → ℝ}

/-- The integral over the endpoints of the value at a point of the segment is at most eight times
the volume times the integral. -/
theorem setIntegral_segment_le (hC : IsCompact C) (hconv : Convex ℝ C) (hφ : ContinuousOn φ C)
    (h0 : ∀ y, 0 ≤ φ y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ w in C ×ˢ C, φ ((1 - s) • w.1 + s • w.2) ≤
      8 * (∫ _ in C, (1 : ℝ)) * ∫ y in C, φ y := by
  have hfin : Module.finrank ℝ (ℂ × ℝ) = 3 := by simp
  have := isAddHaarMeasure_volume
  set G : ℂ × ℝ → ℝ := C.indicator φ
  have hG0 : ∀ x, 0 ≤ G x := indicator_nonneg fun x _ => h0 x
  have hGi : Integrable G :=
    (integrable_indicator_iff hC.measurableSet).2 (hφ.integrableOn_compact hC)
  -- for a fixed endpoint the substitution has Jacobian at most eight
  have key : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ e ∈ C,
      ∫ y in C, φ ((1 - r) • e + r • y) ≤ 8 * ∫ y in C, φ y := by
    intro r hr e he
    have hr0 : 0 < r := by linarith [hr.1]
    have hcomp : Integrable fun y => G ((1 - r) • e + r • y) :=
      (hGi.comp_add_left _).comp_smul hr0.ne'
    calc ∫ y in C, φ ((1 - r) • e + r • y) = ∫ y in C, G ((1 - r) • e + r • y) := by
          refine setIntegral_congr_fun hC.measurableSet fun y hy => ?_
          exact (indicator_of_mem (hconv he hy (by linarith [hr.2]) hr0.le (by ring)) φ).symm
      _ ≤ ∫ y, G ((1 - r) • e + r • y) :=
          setIntegral_le_integral hcomp (Eventually.of_forall fun y => hG0 _)
      _ = |(r ^ 3)⁻¹| * ∫ y in C, φ y := by
          rw [Measure.integral_comp_smul volume (fun y => G ((1 - r) • e + y)) r, hfin,
            integral_add_left_eq_self G, integral_indicator hC.measurableSet, smul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => h0 x)
          rw [abs_inv, abs_of_pos (pow_pos hr0 3), inv_le_comm₀ (pow_pos hr0 3) (by norm_num)]
          calc (8 : ℝ)⁻¹ = (1 / 2) ^ 3 := by norm_num
            _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr.1 3
  have hcont : ContinuousOn (fun w : (ℂ × ℝ) × (ℂ × ℝ) => φ ((1 - s) • w.1 + s • w.2)) (C ×ˢ C) :=
    hφ.comp (by fun_prop) fun w hw => hconv hw.1 hw.2 (by linarith [hs.2]) hs.1 (by ring)
  have hi := hcont.integrableOn_compact (hC.prod hC) (μ := volume)
  have hi' : Integrable (Function.uncurry fun a b : ℂ × ℝ => φ ((1 - s) • a + s • b))
      ((volume.restrict C).prod (volume.restrict C)) := by
    rw [Measure.prod_restrict]
    exact hi
  have hbound : ∀ g : ℂ × ℝ → ℝ, IntegrableOn g C → (∀ e ∈ C, g e ≤ 8 * ∫ y in C, φ y) →
      ∫ e in C, g e ≤ 8 * (∫ _ in C, (1 : ℝ)) * ∫ y in C, φ y := by
    intro g hg hle
    refine (setIntegral_mono_on hg (continuousOn_const.integrableOn_compact hC) hC.measurableSet
      hle).trans_eq ?_
    simp
    ring
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  rcases le_total (1 / 2) s with h | h
  · exact hbound _ hi'.integral_prod_left fun e he => key s ⟨h, hs.2⟩ e he
  · rw [integral_integral_swap hi']
    refine hbound _ hi'.integral_prod_right fun e he => ?_
    have := key (1 - s) ⟨by linarith, by linarith [hs.1]⟩ e he
    simpa [add_comm] using this

/-- **The segment inequality**: the mean oscillation is bounded by the integral of the
differential. -/
theorem integral_dist_le_integral_fderiv (hC : IsCompact C) (hconv : Convex ℝ C)
    (hCU : C ⊆ {y | 0 < y.2}) {f : ℂ × ℝ → Fin 3 → ℂ} (hf : ContDiffOn ℝ 1 f {y | 0 < y.2}) :
    ∫ w in C ×ˢ C, ‖f w.2 - f w.1‖ ≤
      8 * (∫ _ in C, (1 : ℝ)) * Metric.diam C * ∫ y in C, ‖fderiv ℝ f y‖ := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hd : ContinuousOn (fderiv ℝ f) C := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hCU
  set φ : ℂ × ℝ → ℝ := fun y => ‖fderiv ℝ f y‖
  have hΨ : ContinuousOn (fun u : ((ℂ × ℝ) × (ℂ × ℝ)) × ℝ =>
      φ ((1 - u.2) • u.1.1 + u.2 • u.1.2)) ((C ×ˢ C) ×ˢ Icc (0 : ℝ) 1) :=
    hd.norm.comp (by fun_prop) fun u hu =>
      hconv hu.1.1 hu.1.2 (by linarith [hu.2.2]) hu.2.1 (by ring)
  have hΨi : Integrable (Function.uncurry fun (w : (ℂ × ℝ) × (ℂ × ℝ)) (s : ℝ) =>
      φ ((1 - s) • w.1 + s • w.2))
      ((volume.restrict (C ×ˢ C)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hΨ.integrableOn_compact ((hC.prod hC).prod isCompact_Icc)
  have hpt : ∀ w ∈ C ×ˢ C,
      ‖f w.2 - f w.1‖ ≤ Metric.diam C * ∫ s in Icc (0 : ℝ) 1, φ ((1 - s) • w.1 + s • w.2) := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f ((1 - s) • y + s • z))
        (fderiv ℝ f ((1 - s) • y + s • z) (z - y)) s := by
      intro s hs
      have hl : HasDerivAt (fun s : ℝ => (1 - s) • y + s • z) (z - y) s := by
        refine ((((hasDerivAt_id s).const_sub 1).smul_const y).add
          ((hasDerivAt_id s).smul_const z)).congr_deriv ?_
        simp [sub_eq_neg_add]
      exact ((hf.contDiffAt (hU.mem_nhds (hCU (hconv hy hz (by linarith [hs.2]) hs.1
        (by ring))))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hl
    have hc : ContinuousOn (fun s : ℝ => fderiv ℝ f ((1 - s) • y + s • z) (z - y))
        (Icc (0 : ℝ) 1) :=
      (hd.comp (by fun_prop) fun s hs => hconv hy hz (by linarith [hs.2]) hs.1
        (by ring)).clm_apply continuousOn_const
    have hfun := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun s hs => hder s (by rwa [uIcc_of_le zero_le_one] at hs))
      (hc.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hfun
    simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hfun
    show ‖f z - f y‖ ≤ _
    rw [← hfun, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((ContinuousOn.integrableOn_compact isCompact_Icc
      (hd.norm.comp (by fun_prop) fun s hs => hconv hy hz (by linarith [hs.2]) hs.1
        (by ring))).const_mul _) (Eventually.of_forall fun s => ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC.isBounded hz hy
  have hL : IntegrableOn (fun w : (ℂ × ℝ) × (ℂ × ℝ) => ‖f w.2 - f w.1‖) (C ×ˢ C) :=
    ((hf.continuousOn.mono hCU).comp continuous_snd.continuousOn (fun w hw => hw.2) |>.sub
      ((hf.continuousOn.mono hCU).comp continuous_fst.continuousOn fun w hw => hw.1)
        ).norm.integrableOn_compact (hC.prod hC)
  refine (setIntegral_mono_on hL (hΨi.integral_prod_left.const_mul _)
    (hC.prod hC).measurableSet hpt).trans ?_
  simp only [Function.uncurry_apply_pair]
  rw [integral_const_mul, integral_integral_swap hΨi, mul_right_comm _ (Metric.diam C),
    mul_comm (Metric.diam C)]
  refine mul_le_mul_of_nonneg_right ?_ Metric.diam_nonneg
  refine (setIntegral_mono_on hΨi.integral_prod_right
    (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc fun s hs =>
      setIntegral_segment_le hC hconv hd.norm (fun y => norm_nonneg _) hs).trans_eq ?_
  simp [φ]

/-- On a compact set the norm of the differential is bounded by that of the framed
differential. -/
theorem exists_norm_fderiv_le (hC : IsCompact C) (hCU : C ⊆ {y | 0 < y.2}) :
    ∃ K, 0 ≤ K ∧ ∀ f, ∀ y ∈ C, ‖fderiv ℝ f y‖ ≤ K * ‖frameField f y‖ := by
  obtain ⟨T, hT⟩ := hC.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => y.2⁻¹)
    (continuousOn_snd.inv₀ fun y hy => ne_of_gt (show (0 : ℝ) < y.2 from hCU hy))
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => y)
    continuousOn_id
  set B : ℝ := 1 + |R| + |R| ^ 2 + |T| + |R| * |T| + |R| ^ 2 * |T|
  refine ⟨3 * |T| * (4 * B), by positivity, fun f y hy => ?_⟩
  have hy0 : (0 : ℝ) < y.2 := hCU hy
  have hyR : ‖y.1‖ ≤ |R| ∧ |y.2| ≤ |R| := by
    have h := (hR y hy).trans (le_abs_self R)
    exact ⟨(norm_fst_le y).trans h, (norm_snd_le y).trans h⟩
  have hyT : (y.2)⁻¹ ≤ |T| := (le_abs_self _).trans ((hT y hy).trans (le_abs_self _))
  have hinv : ∀ w, ‖frameAdInv y w‖ ≤ 4 * B * ‖w‖ := by
    intro w
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    have h0 := norm_le_pi_norm w 0
    have h1 := norm_le_pi_norm w 1
    have h2 := norm_le_pi_norm w 2
    have hdiv : ∀ x : ℂ, ‖x / (y.2 : ℂ)‖ ≤ ‖x‖ * |T| := fun x => by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hyT (norm_nonneg _)
    have hB : 1 ≤ B ∧ |R| ≤ B ∧ |R| * |T| ≤ B ∧ |R| ^ 2 * |T| ≤ B ∧ |T| ≤ B := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [B] <;> nlinarith [abs_nonneg R, abs_nonneg T, sq_nonneg R,
          mul_nonneg (abs_nonneg R) (abs_nonneg T),
          mul_nonneg (sq_nonneg |R|) (abs_nonneg T)]
    obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := hB
    have hw := norm_nonneg w
    fin_cases l
    · show ‖(y.2 : ℂ) * w 0 - 2 * y.1 * w 1 - y.1 ^ 2 * w 2 / y.2‖ ≤ _
      have a0 : ‖(y.2 : ℂ) * w 0‖ ≤ |R| * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hyR.2 h0 (norm_nonneg _) (abs_nonneg _)
      have a1 : ‖2 * y.1 * w 1‖ ≤ 2 * |R| * ‖w‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hyR.1 (by norm_num)) h1 (norm_nonneg _)
          (by positivity)
      have a2 : ‖y.1 ^ 2 * w 2 / (y.2 : ℂ)‖ ≤ |R| ^ 2 * ‖w‖ * |T| := by
        refine (hdiv _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hyR.1 2) h2 (norm_nonneg _)
          (by positivity)
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      nlinarith
    · show ‖w 1 + y.1 * w 2 / y.2‖ ≤ _
      have a2 : ‖y.1 * w 2 / (y.2 : ℂ)‖ ≤ |R| * ‖w‖ * |T| := by
        refine (hdiv _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [norm_mul]
        exact mul_le_mul hyR.1 h2 (norm_nonneg _) (abs_nonneg _)
      refine (norm_add_le _ _).trans ?_
      nlinarith
    · show ‖w 2 / (y.2 : ℂ)‖ ≤ _
      refine (hdiv _).trans ?_
      nlinarith [abs_nonneg T]
  have hbasis : ∀ i, ‖fderiv ℝ f y (tangentBasis i)‖ ≤ |T| * (4 * B) * ‖frameField f y‖ := by
    intro i
    have : frameAdInv y (frameField f y i) = y.2 • fderiv ℝ f y (tangentBasis i) := by
      show frameAdInv y (frameAd y (fderiv ℝ f y (y.2 • tangentBasis i))) = _
      rw [frameAdInv_frameAd hy0.ne', map_smul]
    rw [show fderiv ℝ f y (tangentBasis i) = y.2⁻¹ • frameAdInv y (frameField f y i) by
        rw [this, inv_smul_smul₀ hy0.ne'], norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hy0, mul_assoc]
    exact mul_le_mul hyT ((hinv _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i)
      (by positivity))) (norm_nonneg _) (abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  conv_lhs => rw [← sum_tangentCoord_smul v, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (|T| * (4 * B) * ‖frameField f y‖ * ‖v‖) fun i _ => ?_).trans_eq (by simp; ring))
  have hc : |tangentCoord v i| ≤ ‖v‖ := by
    fin_cases i
    · exact (Complex.abs_re_le_norm v.1).trans (norm_fst_le v)
    · exact (Complex.abs_im_le_norm v.1).trans (norm_fst_le v)
    · exact norm_snd_le v
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (hbasis i) hc (abs_nonneg _) (by positivity)

/-- The mean oscillation on a convex compact set is bounded by the integral of the norm of the
framed differential. -/
theorem exists_integral_dist_le (hC : IsCompact C) (hconv : Convex ℝ C)
    (hCU : C ⊆ {y | 0 < y.2}) :
    ∃ K, 0 ≤ K ∧ ∀ f : ℂ × ℝ → Fin 3 → ℂ, ContDiffOn ℝ 2 f {y | 0 < y.2} →
      ∫ w in C ×ˢ C, ‖f w.2 - f w.1‖ ≤ K * ∫ y in C, ‖frameField f y‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_le hC hCU
  refine ⟨8 * (∫ _ in C, (1 : ℝ)) * Metric.diam C * K, ?_, fun f hf => ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (integral_nonneg fun _ => zero_le_one)) Metric.diam_nonneg) hK0
  refine (integral_dist_le_integral_fderiv hC hconv hCU (hf.of_le one_le_two)).trans ?_
  rw [mul_assoc _ K]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => zero_le_one)) Metric.diam_nonneg)
  rw [← integral_const_mul]
  exact setIntegral_mono_on (((hf.continuousOn_fderiv_of_isOpen
    (isOpen_lt continuous_const continuous_snd) one_le_two).mono hCU).norm.integrableOn_compact hC)
    ((((contDiffOn_frameField hf).continuousOn.mono hCU).norm.integrableOn_compact hC).const_mul K)
    hC.measurableSet fun y hy => hK f y hy

end SpineCalculus.InfinitesimalRigidity

end
