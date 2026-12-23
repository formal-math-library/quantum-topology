/-
Carrying convergence of derivatives from one chart of the sphere to the other.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.InversionJet
import Canon.Lemmas.Riemannian.Surgery.Width.SphereChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Convergence of derivatives in the chart at infinity

Tools for gluing sequences of smooth maps given in the two charts of the sphere.

* `Riemannian.Width.ae_eq_of_tendsto_fderiv`: limits in `L¹` of derivatives are determined by the
  limit of the maps.
* `Riemannian.Width.eLpNorm_comp_inv_le`: inversion does not increase integral norms from the
  annulus `(2 r)⁻¹ < |z| < r⁻¹`, `1 ≤ r`.
* `Riemannian.Width.norm_fderiv_smul_le`, `norm_fderiv_fderiv_smul_le`: derivatives of cut-offs.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {α X Y Z : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedAddCommGroup Z] {p q : ℝ≥0∞}

/-- Convergence in a norm follows from a bound by two converging sequences. -/
theorem tendsto_eLpNorm_of_norm_le (hp : 1 ≤ p) {f : ℕ → α → X} {g : ℕ → α → Y} {h : ℕ → α → Z}
    {C : ℝ} (hgm : ∀ n, AEStronglyMeasurable (g n) μ) (hhm : ∀ n, AEStronglyMeasurable (h n) μ)
    (hle : ∀ n, ∀ᵐ a ∂μ, ‖f n a‖ ≤ C * (‖g n a‖ + ‖h n a‖))
    (hg : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0))
    (hh : Tendsto (fun n => eLpNorm (h n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ENNReal.ofReal C * (eLpNorm (g n) p μ + eLpNorm (h n) p μ)) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hg.add hh) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hle n).mono fun a ha => ?_) p).trans
      (mul_le_mul' le_rfl ((eLpNorm_add_le (hgm n).norm (hhm n).norm hp).trans_eq
        (by rw [eLpNorm_norm, eLpNorm_norm])))
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact ha

/-- On a set of finite measure convergence in a higher norm gives it in a lower one. -/
theorem tendsto_eLpNorm_of_exponent_le [IsFiniteMeasure μ] (hq : q ≠ 0) (hqp : q ≤ p) {f : ℕ → α → X}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) q μ) atTop (𝓝 0) := by
  rcases eq_or_ne q p with rfl | hne
  · exact h
  have hqt : q ≠ ⊤ := (lt_of_le_of_ne hqp hne).ne_top
  have hc : μ univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 ?_) (measure_ne_top μ univ)
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · exact one_div_le_one_div_of_le (ENNReal.toReal_pos hq hqt)
        ((ENNReal.toReal_le_toReal hqt hpt).2 hqp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.mul_const h (Or.inr hc)) (fun _ => zero_le)
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (hf n)

/-- Bounded maps that tend almost everywhere tend in every finite norm of a finite measure. -/
theorem tendsto_eLpNorm_of_bounded [IsFiniteMeasure μ] (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {B : ℝ}
    {f : ℕ → α → X} {g : α → X} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n, ∀ᵐ a ∂μ, ‖f n a‖ ≤ B) (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a))) :
    Tendsto (fun n => eLpNorm (fun a => f n a - g a) p μ) atTop (𝓝 0) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hgB : ∀ᵐ a ∂μ, ‖g a‖ ≤ B := by
    filter_upwards [hlim, ae_all_iff.2 hb] with a ha ha'
    exact le_of_tendsto' ha.norm ha'
  have h : Tendsto (fun n => ∫⁻ a, ‖f n a - g a‖ₑ ^ p.toReal ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun _ => ENNReal.ofReal (B + B) ^ p.toReal)
      (fun n => ((hf n).sub hg).enorm.pow_const _) (fun n => ?_) ?_ ?_
    · filter_upwards [hb n, hgB] with a ha hga
      refine ENNReal.rpow_le_rpow ?_ hp.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add ha hga))
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        (measure_ne_top μ univ)
    · filter_upwards [hlim] with a ha
      have h1 : Tendsto (fun n => ‖f n a - g a‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_enorm.tendsto _).comp (ha.sub_const (g a))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp] using
        ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp h1
  simp only [lintegral_zero] at h
  simpa [Function.comp_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    ENNReal.zero_rpow_of_pos (inv_pos.2 hp)] using
    ((ENNReal.continuous_rpow_const (y := p.toReal⁻¹)).tendsto 0).comp h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Limits of derivatives are unique.**  If two sequences of smooth maps have the same limit in
`L¹` of a bounded open set, so have their derivatives. -/
theorem ae_eq_of_tendsto_fderiv [CompleteSpace F] {S : Set ℂ} (hS : IsOpen S)
    (hSb : Bornology.IsBounded S) {a b : ℕ → ℂ → F} {f : ℂ → F} {P Q : ℂ → ℂ →L[ℝ] F}
    (ha : ∀ n, ContDiff ℝ 1 (a n)) (hb : ∀ n, ContDiff ℝ 1 (b n))
    (hf : AEStronglyMeasurable f (volume.restrict S))
    (haf : Tendsto (fun n => eLpNorm (fun z => a n z - f z) 1 (volume.restrict S)) atTop (𝓝 0))
    (hbf : Tendsto (fun n => eLpNorm (fun z => b n z - f z) 1 (volume.restrict S)) atTop (𝓝 0))
    (hP : MemLp P 1 (volume.restrict S)) (hQ : MemLp Q 1 (volume.restrict S))
    (haP : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (a n) z - P z) 1 (volume.restrict S))
      atTop (𝓝 0))
    (hbQ : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (b n) z - Q z) 1 (volume.restrict S))
      atTop (𝓝 0)) : P =ᵐ[volume.restrict S] Q := by
  have hSfin : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin
  set d : ℕ → ℂ → F := fun n z => a n z - b n z
  have hd : ∀ n, ContDiff ℝ 1 (d n) := fun n => (ha n).sub (hb n)
  have hdm : ∀ n, AEStronglyMeasurable (fun z => a n z - f z) (volume.restrict S) := fun n =>
    (ha n).continuous.aestronglyMeasurable.sub hf
  have hem : ∀ n, AEStronglyMeasurable (fun z => b n z - f z) (volume.restrict S) := fun n =>
    (hb n).continuous.aestronglyMeasurable.sub hf
  have hd0 : Tendsto (fun n => eLpNorm (d n) 1 (volume.restrict S)) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_norm_le le_rfl (C := 1) hdm hem (fun n => ae_of_all _ fun z => by
      rw [one_mul]
      calc ‖d n z‖ = ‖(a n z - f z) - (b n z - f z)‖ := by simp [d]
        _ ≤ _ := norm_sub_le _ _) haf hbf
  have hd1 : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (d n) z - (P z - Q z)) 1
      (volume.restrict S)) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_norm_le le_rfl (C := 1)
      (fun n => ((ha n).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub
        hP.aestronglyMeasurable)
      (fun n => ((hb n).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub
        hQ.aestronglyMeasurable)
      (fun n => ae_of_all _ fun z => by
        rw [one_mul, fderiv_fun_sub ((ha n).differentiable one_ne_zero z)
          ((hb n).differentiable one_ne_zero z), sub_sub_sub_comm]
        exact norm_sub_le _ _) haP hbQ
  have hw : ∀ w : ℂ, ∀ᵐ z, z ∈ S → (P z - Q z) w = 0 := by
    intro w
    have hi : Integrable (fun z => (P z - Q z) w) (volume.restrict S) :=
      (ContinuousLinearMap.apply ℝ F w).integrable_comp ((hP.sub hQ).integrable le_rfl)
    refine hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (f := fun z => (P z - Q z) w) hi) fun φ hφ hφc hφS => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hdφc : Continuous fun z => fderiv ℝ φ z w :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨M, hM⟩ := hφ1.continuous.bounded_above_of_compact_support hφc
    obtain ⟨M', hM'⟩ := hdφc.bounded_above_of_compact_support (hφc.fderiv_apply ℝ w)
    have hout : ∀ {g : ℂ → F}, ∫ z, φ z • g z = ∫ z in S, φ z • g z := fun {g} =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hφS h), zero_smul]).symm
    have hparts : ∀ n, ∫ z in S, φ z • fderiv ℝ (d n) z w =
        -∫ z in S, fderiv ℝ φ z w • d n z := fun n => by
      rw [← hout, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
          ((hdφc.smul (hd n).continuous).integrable_of_hasCompactSupport
            (hφc.fderiv_apply ℝ w).smul_right)
          ((hφ1.continuous.smul (((hd n).continuous_fderiv one_ne_zero).clm_apply
            continuous_const)).integrable_of_hasCompactSupport hφc.smul_right)
          ((hφ1.continuous.smul (hd n).continuous).integrable_of_hasCompactSupport
            hφc.smul_right)
          (fun z _ => hφ1.differentiable one_ne_zero z)
          (fun z _ => (hd n).differentiable one_ne_zero z),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
          (f := fun z => fderiv ℝ φ z w • d n z) fun z hz => by
            rw [fderiv_of_notMem_tsupport ℝ fun h => hz (hφS h)]
            simp]
    have hl1 : Tendsto (fun n => ∫ z in S, φ z • fderiv ℝ (d n) z w) atTop
        (𝓝 (∫ z in S, φ z • (P z - Q z) w)) := by
      refine tendsto_integral_of_L1' _ (hi.bdd_smul M
        hφ1.continuous.aestronglyMeasurable (ae_of_all _ hM)).aestronglyMeasurable
        (Eventually.of_forall fun n => ((hφ1.continuous.smul
          (((hd n).continuous_fderiv one_ne_zero).clm_apply
            continuous_const)).integrable_of_hasCompactSupport hφc.smul_right).integrableOn) ?_
      refine tendsto_eLpNorm_of_norm_le le_rfl (C := M * ‖w‖)
        (fun n => ((hd n).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub
          (hP.sub hQ).aestronglyMeasurable)
        (h := fun _ _ => (0 : F)) (fun n => aestronglyMeasurable_const)
        (fun n => ae_of_all _ fun z => ?_) hd1 (by simp [eLpNorm_zero'])
      rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply', ← smul_sub, ← sub_apply, norm_smul,
        norm_zero, add_zero,
        mul_assoc, mul_comm ‖w‖]
      exact mul_le_mul (hM z) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hM z))
    have hl2 : Tendsto (fun n => ∫ z in S, fderiv ℝ φ z w • d n z) atTop
        (𝓝 (∫ z in S, (0 : F))) := by
      refine tendsto_integral_of_L1' _ aestronglyMeasurable_const
        (Eventually.of_forall fun n => ((hdφc.smul (hd n).continuous).integrable_of_hasCompactSupport
          (hφc.fderiv_apply ℝ w).smul_right).integrableOn) ?_
      refine tendsto_eLpNorm_of_norm_le le_rfl (C := M')
        (fun n => (hd n).continuous.aestronglyMeasurable)
        (h := fun _ _ => (0 : F)) (fun n => aestronglyMeasurable_const)
        (fun n => ae_of_all _ fun z => ?_) hd0 (by simp [eLpNorm_zero'])
      simp only [Pi.sub_apply, sub_zero, norm_smul, norm_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (hM' z) (norm_nonneg _)
    rw [integral_zero] at hl2
    rw [hout]
    exact tendsto_nhds_unique hl1 (by simpa only [hparts, neg_zero] using hl2.neg)
  rw [EventuallyEq, ae_restrict_iff' hS.measurableSet]
  filter_upwards [hw 1, hw I] with z h1 hI hz
  refine ContinuousLinearMap.ext fun v => sub_eq_zero.1 ?_
  rw [← sub_apply, show v = v.re • (1 : ℂ) + v.im • I by simp, map_add, map_smul, map_smul, h1 hz,
    hI hz, smul_zero, smul_zero, add_zero]

/-- The annulus `(2 r)⁻¹ < |z| < r⁻¹`. -/
def innerAnnulus (r : ℝ) : Set ℂ :=
  ball 0 r⁻¹ \ closedBall 0 (2 * r)⁻¹

/-- The annulus is open. -/
theorem isOpen_innerAnnulus (r : ℝ) : IsOpen (innerAnnulus r) :=
  isOpen_ball.sdiff isClosed_closedBall

/-- The annulus avoids zero and inversion maps it into the disc of radius `2 r`. -/
theorem inv_mem_ball_of_mem_innerAnnulus {r : ℝ} (hr : 1 ≤ r) {z : ℂ} (hz : z ∈ innerAnnulus r) :
    z ≠ 0 ∧ z⁻¹ ∈ ball (0 : ℂ) (2 * r) ∧ ‖z‖ < 1 := by
  have h1 := mem_ball_zero_iff.1 hz.1
  have h2 : (2 * r)⁻¹ < ‖z‖ := not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)
  have h0 : 0 < (2 * r)⁻¹ := by positivity
  refine ⟨norm_pos_iff.1 (h0.trans h2), ?_, h1.trans_le (inv_le_one_of_one_le₀ hr)⟩
  rw [mem_ball_zero_iff, norm_inv]
  calc ‖z‖⁻¹ < ((2 * r)⁻¹)⁻¹ := inv_strictAnti₀ h0 h2
    _ = 2 * r := inv_inv _

/-- **Inversion does not increase integral norms from the annulus.** -/
theorem eLpNorm_comp_inv_le {r : ℝ} (hr : 1 ≤ r) (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (f : ℂ → X) :
    eLpNorm (fun z => f z⁻¹) p (volume.restrict (innerAnnulus r)) ≤
      eLpNorm f p (volume.restrict (ball (0 : ℂ) (2 * r))) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_innerAnnulus r).measurableSet
    (fun z hz => (hasFDerivAt_inv_real
      (inv_mem_ball_of_mem_innerAnnulus hr hz).1).hasFDerivWithinAt)
    inv_injective.injOn (fun z => ‖f z‖ₑ ^ p.toReal)
  calc ∫⁻ z in innerAnnulus r, ‖f z⁻¹‖ₑ ^ p.toReal
      ≤ ∫⁻ z in (fun z : ℂ => z⁻¹) '' innerAnnulus r, ‖f z‖ₑ ^ p.toReal := by
        rw [h]
        refine setLIntegral_mono' (isOpen_innerAnnulus r).measurableSet fun z hz => ?_
        obtain ⟨h0, -, h1⟩ := inv_mem_ball_of_mem_innerAnnulus hr hz
        refine le_mul_of_one_le_left zero_le ?_
        rw [ContinuousLinearMap.det, show
          (((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
            ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (-(z ^ 2)⁻¹) from LinearMap.ext fun v => mul_comm v _,
          ← Algebra.norm_apply, Algebra.norm_complex_apply, ENNReal.one_le_ofReal,
          abs_of_nonneg (normSq_nonneg _), normSq_neg, map_inv₀, map_pow]
        exact one_le_inv₀ (pow_pos (normSq_pos.2 h0) 2) |>.2 (pow_le_one₀ (normSq_nonneg _)
          (by rw [normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) h1.le))
    _ ≤ _ := lintegral_mono_set (by
        rintro _ ⟨z, hz, rfl⟩
        exact (inv_mem_ball_of_mem_innerAnnulus hr hz).2.1)

/-- The derivative of a cut-off map. -/
theorem norm_fderiv_smul_le {φ : ℂ → ℝ} {g : ℂ → F} (hφ : ContDiff ℝ 2 φ) (hg : ContDiff ℝ 2 g)
    (z : ℂ) : ‖fderiv ℝ (fun y => φ y • g y) z‖ ≤
      (|φ z| + ‖fderiv ℝ φ z‖) * (‖fderiv ℝ g z‖ + ‖g z‖) := by
  have h := norm_iteratedFDeriv_smul_le hφ hg z (n := 1) one_le_two
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero,
    norm_iteratedFDeriv_one, Real.norm_eq_abs] at h
  rw [show (1 : ℕ) - 1 = 0 from rfl, norm_iteratedFDeriv_zero] at h
  nlinarith [abs_nonneg (φ z), norm_nonneg (fderiv ℝ φ z), norm_nonneg (fderiv ℝ g z),
    norm_nonneg (g z)]

/-- The second derivative of a cut-off map. -/
theorem norm_fderiv_fderiv_smul_le {φ : ℂ → ℝ} {g : ℂ → F} (hφ : ContDiff ℝ 2 φ)
    (hg : ContDiff ℝ 2 g) (z : ℂ) : ‖fderiv ℝ (fderiv ℝ (fun y => φ y • g y)) z‖ ≤
      2 * (|φ z| + ‖fderiv ℝ φ z‖ + ‖fderiv ℝ (fderiv ℝ φ) z‖) *
        (‖fderiv ℝ (fderiv ℝ g) z‖ + (‖fderiv ℝ g z‖ + ‖g z‖)) := by
  have h := norm_iteratedFDeriv_smul_le hφ hg z (n := 2) le_rfl
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero,
    norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs] at h
  rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, norm_iteratedFDeriv_one,
    norm_iteratedFDeriv_zero] at h
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
  have ha := abs_nonneg (φ z)
  have hb := norm_nonneg (fderiv ℝ φ z)
  have hc := norm_nonneg (fderiv ℝ (fderiv ℝ φ) z)
  have hd := norm_nonneg (g z)
  have he := norm_nonneg (fderiv ℝ g z)
  have hf := norm_nonneg (fderiv ℝ (fderiv ℝ g) z)
  nlinarith [mul_nonneg ha he, mul_nonneg ha hd, mul_nonneg hb hf, mul_nonneg hb hd,
    mul_nonneg hc hf, mul_nonneg hc he, mul_nonneg ha hf, mul_nonneg hb he, mul_nonneg hc hd]

/-- A cut-off of a smooth map read in the chart at infinity is smooth. -/
theorem contDiff_smul_comp_inv {θ : ℂ → ℝ} {a : ℂ → F} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : θ =ᶠ[𝓝 0] 0) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ fun z => θ z • a z⁻¹ := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      (hθ0.mono fun w hw => by simp [hw])
  · exact hθ.contDiffAt.smul (ha.contDiffAt.comp z (contDiffAt_inv ℝ hz))

end Riemannian.Width

end
