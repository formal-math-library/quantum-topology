/-
Derivatives of uniform limits of smooth maps of plane domains in integral norms.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Derivatives by smooth approximation

A minimising or critical sequence of maps of the plane has a uniform limit whose derivative is
the limit of the derivatives in an integral norm.  Such pairs are closed under the operations of
the calculus, so that tests built from the limit itself may be used in its Euler equation.

## Main definitions

* `Riemannian.Width.HasApproxDeriv p U f f'`: `f` is a uniform limit on `U` of smooth maps whose
  derivatives tend to `f'` in the norm of exponent `p` on `U`.

## Main results

* `Riemannian.Width.HasApproxDeriv.continuousOn`, `exists_norm_le`.
* `Riemannian.Width.HasApproxDeriv.sub`, `bilinear`, `comp_add_right`.
* `Riemannian.Width.HasApproxDeriv.eLpNorm_sub_translate_le`: translates differ by at most the
  shift times the derivative.
-/

open Filter MeasureTheory Set Bornology
open scoped ContDiff Topology ENNReal

noncomputable section

namespace Riemannian.Width

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {p : ℝ≥0∞} {U V : Set ℂ}

/-- The map `f` is a uniform limit on `U` of smooth maps whose derivatives tend to `f'` in the
norm of exponent `p` on `U`. -/
structure HasApproxDeriv (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → E) (f' : ℂ → ℂ →L[ℝ] E) : Prop where
  /-- The approximating sequence. -/
  exists_seq : ∃ g : ℕ → ℂ → E, (∀ n, ContDiff ℝ ∞ (g n)) ∧ TendstoUniformlyOn g f atTop U ∧
    Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (g n) z - f' z) p (volume.restrict U)) atTop (𝓝 0)
  /-- The derivative has finite norm. -/
  memLp : MemLp f' p (volume.restrict U)

variable {f g : ℂ → E} {f' g' : ℂ → ℂ →L[ℝ] E}

omit [NormedSpace ℝ E] in
/-- A multiple of the length has that multiple of the norm. -/
theorem eLpNorm_const_mul_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ}
    (hc : 0 ≤ c) (φ : α → E) :
    eLpNorm (fun a => c * ‖φ a‖) p μ = ENNReal.ofReal c * eLpNorm φ p μ := by
  rw [show (fun a => c * ‖φ a‖) = c • fun a => ‖φ a‖ from rfl, eLpNorm_const_smul, eLpNorm_norm,
    Real.enorm_of_nonneg hc]

namespace HasApproxDeriv

/-- A limit of this kind is continuous. -/
theorem continuousOn (h : HasApproxDeriv p U f f') : ContinuousOn f U := by
  obtain ⟨g, hg, hu, -⟩ := h.exists_seq
  exact hu.continuousOn (Eventually.of_forall fun n => (hg n).continuous.continuousOn).frequently

/-- On a bounded set a limit of this kind is bounded. -/
theorem exists_norm_le (h : HasApproxDeriv p U f f') (hU : IsBounded U) :
    ∃ M, ∀ z ∈ U, ‖f z‖ ≤ M := by
  obtain ⟨g, hg, hu, -⟩ := h.exists_seq
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos).exists
  obtain ⟨M, hM⟩ := hU.isCompact_closure.exists_bound_of_continuousOn (hg n).continuous.continuousOn
  refine ⟨M + 1, fun z hz => ?_⟩
  have h1 := norm_sub_norm_le (f z) (g n z)
  have h2 := hn z hz
  rw [dist_eq_norm] at h2
  linarith [hM z (subset_closure hz)]

/-- A limit of this kind on a set is one on every subset. -/
theorem mono (h : HasApproxDeriv p U f f') (hVU : V ⊆ U) : HasApproxDeriv p V f f' := by
  obtain ⟨g, hg, hu, hd⟩ := h.exists_seq
  refine ⟨⟨g, hg, hu.mono hVU, ?_⟩, h.memLp.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ => zero_le)
    fun n => eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)

/-- A smooth map is a limit of this kind on a bounded set. -/
theorem of_contDiff (hf : ContDiff ℝ ∞ f) (hU : IsBounded U)
    (hUm : MeasurableSet U) :
    HasApproxDeriv p U f (fderiv ℝ f) := by
  refine ⟨⟨fun _ => f, fun _ => hf, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_, ?_⟩, ?_⟩
  · exact Eventually.of_forall fun _ z _ => by simpa using hε
  · simp only [sub_self]
    have h0 : eLpNorm (fun _ : ℂ => (0 : ℂ →L[ℝ] E)) p (volume.restrict U) = 0 :=
      eLpNorm_zero (ε := ℂ →L[ℝ] E)
    rw [h0]
    exact tendsto_const_nhds
  · have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
    obtain ⟨M, hM⟩ := hU.isCompact_closure.exists_bound_of_continuousOn
      (hf.continuous_fderiv (by simp)).continuousOn
    refine MemLp.of_bound (hf.continuous_fderiv (by simp)).aestronglyMeasurable M ?_
    exact (ae_restrict_mem hUm).mono fun z hz => hM z (subset_closure hz)

/-- Differences of limits of this kind. -/
theorem sub (hp : 1 ≤ p) (hf : HasApproxDeriv p U f f') (hg : HasApproxDeriv p U g g') :
    HasApproxDeriv p U (f - g) (f' - g') := by
  obtain ⟨u, hu, huu, hud⟩ := hf.exists_seq
  obtain ⟨v, hv, hvu, hvd⟩ := hg.exists_seq
  refine ⟨⟨fun n => u n - v n, fun n => (hu n).sub (hv n), huu.sub hvu, ?_⟩,
    hf.memLp.sub hg.memLp⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hud.add hvd) (fun _ => zero_le) fun n => ?_
  have e : (fun z => fderiv ℝ (u n - v n) z - (f' - g') z) =
      (fun z => fderiv ℝ (u n) z - f' z) - fun z => fderiv ℝ (v n) z - g' z := by
    ext z : 1
    rw [Pi.sub_apply, Pi.sub_apply, fderiv_sub ((hu n).differentiable (by simp) z)
      ((hv n).differentiable (by simp) z)]
    abel
  rw [e]
  exact eLpNorm_sub_le
    (((hu n).continuous_fderiv (by simp)).aestronglyMeasurable.sub hf.memLp.aestronglyMeasurable)
    (((hv n).continuous_fderiv (by simp)).aestronglyMeasurable.sub hg.memLp.aestronglyMeasurable)
    hp

/-- The derivative of a product. -/
def productDeriv (L : E →L[ℝ] F →L[ℝ] H) (f : ℂ → E) (f' : ℂ → ℂ →L[ℝ] E) (g : ℂ → F)
    (g' : ℂ → ℂ →L[ℝ] F) (z : ℂ) : ℂ →L[ℝ] H :=
  (L (f z)).comp (g' z) + (L.flip (g z)).comp (f' z)

/-- The derivative of a product at a vector. -/
theorem productDeriv_apply (L : E →L[ℝ] F →L[ℝ] H) (f : ℂ → E) (f' : ℂ → ℂ →L[ℝ] E) (g : ℂ → F)
    (g' : ℂ → ℂ →L[ℝ] F) (z v : ℂ) :
    productDeriv L f f' g g' z v = L (f z) (g' z v) + L (f' z v) (g z) :=
  rfl

/-- The size of the derivative of a product. -/
theorem norm_productDeriv_le (L : E →L[ℝ] F →L[ℝ] H) (f : ℂ → E) (f' : ℂ → ℂ →L[ℝ] E)
    (g : ℂ → F) (g' : ℂ → ℂ →L[ℝ] F) (z : ℂ) :
    ‖productDeriv L f f' g g' z‖ ≤ ‖L‖ * (‖f z‖ * ‖g' z‖ + ‖f' z‖ * ‖g z‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [show ‖L‖ * (‖f' z‖ * ‖g z‖) = ‖L‖ * ‖g z‖ * ‖f' z‖ by ring]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using L.flip.le_opNorm (g z)

/-- Products of limits of this kind on a bounded set. -/
theorem bilinear (hp : 1 ≤ p) (hU : IsBounded U) (hUm : MeasurableSet U)
    (L : E →L[ℝ] F →L[ℝ] H) (hf : HasApproxDeriv p U f f') {g : ℂ → F} {g' : ℂ → ℂ →L[ℝ] F}
    (hg : HasApproxDeriv p U g g') :
    HasApproxDeriv p U (fun z => L (f z) (g z)) (productDeriv L f f' g g') := by
  obtain ⟨A, hA⟩ := hf.exists_norm_le hU
  obtain ⟨B, hB⟩ := hg.exists_norm_le hU
  obtain ⟨u, hu, huu, hud⟩ := hf.exists_seq
  obtain ⟨v, hv, hvu, hvd⟩ := hg.exists_seq
  set C : ℝ := ‖L‖ * (|A| + |B| + 1)
  have hC : 0 ≤ C := by positivity
  have hAe : ∀ z ∈ U, ‖f z‖ ≤ |A| := fun z hz => (hA z hz).trans (le_abs_self A)
  have hBe : ∀ z ∈ U, ‖g z‖ ≤ |B| := fun z hz => (hB z hz).trans (le_abs_self B)
  have hmem : ∀ᵐ z ∂volume.restrict U, z ∈ U := ae_restrict_mem hUm
  have hL : Continuous fun q : E × F => L q.1 q.2 := L.continuous₂
  have hcd : ∀ n, ContDiff ℝ ∞ fun z => L (u n z) (v n z) := fun n =>
    (L.contDiff.comp (hu n)).clm_apply (hv n)
  have hder : ∀ n z, fderiv ℝ (fun z => L (u n z) (v n z)) z =
      productDeriv L (u n) (fderiv ℝ (u n)) (v n) (fderiv ℝ (v n)) z := fun n z => by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [L.fderiv_of_bilinear ((hu n).differentiable (by simp) z)
      ((hv n).differentiable (by simp) z)]
    rfl
  refine ⟨⟨fun n z => L (u n z) (v n z), hcd, ?_, ?_⟩, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨s, hs, hsε⟩ : ∃ s, 0 < s ∧ (s ≤ 1 ∧ 2 * C * s < ε) := by
      refine ⟨min 1 (ε / (4 * (C + 1))), by positivity, min_le_left _ _, ?_⟩
      have h1 : 2 * C * min 1 (ε / (4 * (C + 1))) ≤ 2 * (C + 1) * (ε / (4 * (C + 1))) := by
        gcongr
        · linarith
        · exact min_le_right _ _
      have h2 : 2 * (C + 1) * (ε / (4 * (C + 1))) = ε / 2 := by field_simp; ring
      linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 huu s hs,
      Metric.tendstoUniformlyOn_iff.1 hvu s hs] with n hn hn' z hz
    have ha : ‖u n z - f z‖ ≤ s := by rw [← dist_eq_norm, dist_comm]; exact (hn z hz).le
    have hb : ‖v n z - g z‖ ≤ s := by rw [← dist_eq_norm, dist_comm]; exact (hn' z hz).le
    have hua : ‖u n z‖ ≤ |A| + |B| + 1 := by
      linarith [norm_le_norm_add_norm_sub' (u n z) (f z), hAe z hz, abs_nonneg B]
    have hgb : ‖g z‖ ≤ |A| + |B| + 1 := by linarith [hBe z hz, abs_nonneg A]
    rw [dist_comm, dist_eq_norm]
    calc ‖L (u n z) (v n z) - L (f z) (g z)‖
        = ‖L (u n z) (v n z - g z) + L (u n z - f z) (g z)‖ := by simp
      _ ≤ ‖L‖ * ‖u n z‖ * ‖v n z - g z‖ + ‖L‖ * ‖u n z - f z‖ * ‖g z‖ :=
          (norm_add_le _ _).trans (add_le_add (L.le_opNorm₂ _ _) (L.le_opNorm₂ _ _))
      _ ≤ ‖L‖ * (|A| + |B| + 1) * s + ‖L‖ * s * (|A| + |B| + 1) := by gcongr
      _ < ε := by rw [show ‖L‖ * s * (|A| + |B| + 1) = C * s by ring]; linarith
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    set K : ℝ≥0∞ := eLpNorm f' p (volume.restrict U) + eLpNorm g' p (volume.restrict U)
    have hK : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hf.memLp.eLpNorm_ne_top, hg.memLp.eLpNorm_ne_top⟩
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨s, hsK, hs⟩ : ∃ s, ENNReal.ofReal (C * s) * K ≤ ε / 2 ∧ 0 < s ∧ s ≤ 1 := by
      have h : Tendsto (fun s : ℝ => ENNReal.ofReal (C * s) * K) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (C * s) * K) (𝓝[>] 0) (𝓝 (0 * K)) :=
          ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds
            ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto' 0 0
              (by simp))) (Or.inr hK)
        simpa using h1
      exact ((ENNReal.tendsto_nhds_zero.1 h _ hε2).and
        (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have hlim : Tendsto (fun n => ENNReal.ofReal C *
        (eLpNorm (fun z => fderiv ℝ (u n) z - f' z) p (volume.restrict U) +
          eLpNorm (fun z => fderiv ℝ (v n) z - g' z) p (volume.restrict U))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hud.add hvd) (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim _ hε2,
      Metric.tendstoUniformlyOn_iff.1 huu s hs.1,
      Metric.tendstoUniformlyOn_iff.1 hvu s hs.1] with n hn hn1 hn2
    have mu := ((hu n).continuous_fderiv (by simp)).aestronglyMeasurable (μ := volume.restrict U)
    have mv := ((hv n).continuous_fderiv (by simp)).aestronglyMeasurable (μ := volume.restrict U)
    have mf := hf.memLp.aestronglyMeasurable
    have mg := hg.memLp.aestronglyMeasurable
    set X₁ := fun z => C * ‖fderiv ℝ (u n) z - f' z‖
    set X₂ := fun z => C * ‖fderiv ℝ (v n) z - g' z‖
    set X₃ := fun z => C * s * ‖f' z‖
    set X₄ := fun z => C * s * ‖g' z‖
    calc eLpNorm _ p (volume.restrict U)
        ≤ eLpNorm ((X₁ + X₂) + (X₃ + X₄)) p (volume.restrict U) := by
          refine eLpNorm_mono_ae_real ?_
          filter_upwards [hmem] with z hz
          have hb : ‖v n z - g z‖ ≤ s := by rw [← dist_eq_norm, dist_comm]; exact (hn2 z hz).le
          have ha : ‖u n z - f z‖ ≤ s := by rw [← dist_eq_norm, dist_comm]; exact (hn1 z hz).le
          have hua : ‖u n z‖ ≤ |A| + |B| + 1 := by
            linarith [norm_le_norm_add_norm_sub' (u n z) (f z), hAe z hz, abs_nonneg B, hs.2]
          have hvb : ‖v n z‖ ≤ |A| + |B| + 1 := by
            linarith [norm_le_norm_add_norm_sub' (v n z) (g z), hBe z hz, abs_nonneg A, hs.2]
          rw [hder n z, show productDeriv L (u n) (fderiv ℝ (u n)) (v n) (fderiv ℝ (v n)) z -
              productDeriv L f f' g g' z =
              productDeriv L (u n) (fun w => fderiv ℝ (u n) w - f' w) (v n)
                  (fun w => fderiv ℝ (v n) w - g' w) z +
                productDeriv L (u n - f) f' (v n - g) g' z by
            ext x
            simp [productDeriv_apply]
            abel]
          refine (norm_add_le _ _).trans ((add_le_add (norm_productDeriv_le ..)
            (norm_productDeriv_le ..)).trans ?_)
          simp only [X₁, X₂, X₃, X₄, Pi.add_apply, Pi.sub_apply, C]
          calc _ ≤ ‖L‖ * ((|A| + |B| + 1) * ‖fderiv ℝ (v n) z - g' z‖ +
                  ‖fderiv ℝ (u n) z - f' z‖ * (|A| + |B| + 1)) +
                ‖L‖ * (s * ‖g' z‖ + ‖f' z‖ * s) := by gcongr
            _ ≤ _ := by
              have h1 : ‖L‖ * (s * ‖g' z‖ + ‖f' z‖ * s) ≤
                  ‖L‖ * (|A| + |B| + 1) * (s * ‖g' z‖ + ‖f' z‖ * s) :=
                mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg L)
                  (by linarith [abs_nonneg A, abs_nonneg B])) (by have := hs.1; positivity)
              linarith
      _ ≤ (eLpNorm X₁ p _ + eLpNorm X₂ p _) + (eLpNorm X₃ p _ + eLpNorm X₄ p _) := by
          have m₁ : AEStronglyMeasurable X₁ (volume.restrict U) := (mu.sub mf).norm.const_mul _
          have m₂ : AEStronglyMeasurable X₂ (volume.restrict U) := (mv.sub mg).norm.const_mul _
          have m₃ : AEStronglyMeasurable X₃ (volume.restrict U) := mf.norm.const_mul _
          have m₄ : AEStronglyMeasurable X₄ (volume.restrict U) := mg.norm.const_mul _
          exact (eLpNorm_add_le (m₁.add m₂) (m₃.add m₄) hp).trans
            (add_le_add (eLpNorm_add_le m₁ m₂ hp) (eLpNorm_add_le m₃ m₄ hp))
      _ ≤ ε / 2 + ε / 2 := by
          simp only [X₁, X₂, X₃, X₄, eLpNorm_const_mul_norm hC,
            eLpNorm_const_mul_norm (mul_nonneg hC hs.1.le), ← mul_add]
          exact add_le_add hn hsK
      _ = ε := ENNReal.add_halves ε
  · have h1 : MemLp (fun z => C * ‖f' z‖ + C * ‖g' z‖) p (volume.restrict U) :=
      (hf.memLp.norm.const_mul _).add (hg.memLp.norm.const_mul _)
    have hcf : AEStronglyMeasurable f (volume.restrict U) :=
      hf.continuousOn.aestronglyMeasurable hUm
    have hcg : AEStronglyMeasurable g (volume.restrict U) :=
      hg.continuousOn.aestronglyMeasurable hUm
    refine h1.mono' ?_ ?_
    · exact (((ContinuousLinearMap.compL ℝ ℂ F H).aestronglyMeasurable_comp₂
        (L.continuous.comp_aestronglyMeasurable hcf) hg.memLp.aestronglyMeasurable).add
        ((ContinuousLinearMap.compL ℝ ℂ E H).aestronglyMeasurable_comp₂
          (L.flip.continuous.comp_aestronglyMeasurable hcg) hf.memLp.aestronglyMeasurable))
    · filter_upwards [hmem] with z hz
      refine (norm_productDeriv_le ..).trans ?_
      have h2 : ‖f z‖ ≤ |A| + |B| + 1 := by linarith [hAe z hz, abs_nonneg B]
      have h3 : ‖g z‖ ≤ |A| + |B| + 1 := by linarith [hBe z hz, abs_nonneg A]
      calc _ ≤ ‖L‖ * ((|A| + |B| + 1) * ‖g' z‖ + ‖f' z‖ * (|A| + |B| + 1)) := by gcongr
        _ = _ := by simp only [C]; ring

/-- Translates of limits of this kind. -/
theorem comp_add_right (h : HasApproxDeriv p U f f') (hUm : MeasurableSet U) (c : ℂ) :
    HasApproxDeriv p ((fun z => z + c) ⁻¹' U) (fun z => f (z + c)) fun z => f' (z + c) := by
  obtain ⟨g, hg, hu, hd⟩ := h.exists_seq
  have hmp := (measurePreserving_add_right volume c).restrict_preimage hUm
  refine ⟨⟨fun n z => g n (z + c), fun n => (hg n).comp (contDiff_id.add contDiff_const),
    hu.comp (fun z => z + c), ?_⟩, h.memLp.comp_measurePreserving hmp⟩
  convert hd using 2 with n
  rw [← eLpNorm_comp_measurePreserving (f := fun z => z + c) (g := fun z => fderiv ℝ (g n) z - f' z)
    (((hg n).continuous_fderiv (by simp)).aestronglyMeasurable.sub h.memLp.aestronglyMeasurable)
    hmp]
  congr 1
  ext z : 1
  simp [fderiv_comp_add_right]

/-- The translation bound for one smooth map, in the integral of a power. -/
theorem lintegral_sub_translate_le [CompleteSpace E] {q : ℝ} (hq : 1 ≤ q) {g : ℂ → E}
    (hg : ContDiff ℝ ∞ g) (hUm : MeasurableSet U) {h : ℂ}
    (hseg : ∀ z ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, z + t • h ∈ U) :
    ∫⁻ z in V, ‖g (z + h) - g z‖ₑ ^ q ≤ ‖h‖ₑ ^ q * ∫⁻ z in U, ‖fderiv ℝ g z‖ₑ ^ q := by
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hc : Continuous fun w : ℂ × ℝ => ‖fderiv ℝ g (w.1 + w.2 • h)‖ₑ ^ q :=
    ENNReal.continuous_rpow_const.comp (continuous_enorm.comp (hd.comp (by fun_prop)))
  have hpt : ∀ z, ‖g (z + h) - g z‖ₑ ^ q ≤
      ‖h‖ₑ ^ q * ∫⁻ t, ‖fderiv ℝ g (z + t • h)‖ₑ ^ q ∂μ := fun z => by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => g (z + t • h)) (fderiv ℝ g (z + t • h) h) t := fun t _ =>
      (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (HasDerivAt.smul_const (hasDerivAt_id' t) h).const_add z)
    have hci : Continuous fun t : ℝ => fderiv ℝ g (z + t • h) h :=
      (hd.comp (by fun_prop)).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hci.intervalIntegrable _ _)
    simp only [one_smul, zero_smul, add_zero] at hftc
    rw [intervalIntegral.integral_of_le zero_le_one] at hftc
    have h1 : ‖g (z + h) - g z‖ₑ ≤ ‖h‖ₑ * ∫⁻ t, ‖fderiv ℝ g (z + t • h)‖ₑ ∂μ := by
      rw [← hftc, ← lintegral_const_mul' _ _ enorm_ne_top]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
      rw [mul_comm]
      exact ContinuousLinearMap.le_opENorm _ _
    have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hq μ
      (f := fun t : ℝ => fderiv ℝ g (z + t • h)) (hd.comp (by fun_prop)).aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_enorm, ENNReal.rpow_one, div_one] at h2
    calc _ ≤ (‖h‖ₑ * (∫⁻ t, ‖fderiv ℝ g (z + t • h)‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q :=
          ENNReal.rpow_le_rpow (h1.trans (mul_le_mul_right h2 _)) (by linarith)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
            one_div_mul_cancel (by linarith : q ≠ 0), ENNReal.rpow_one]
  have hfin : ‖h‖ₑ ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) enorm_ne_top
  refine (lintegral_mono fun z => hpt z).trans ?_
  rw [lintegral_const_mul' _ _ hfin]
  refine mul_le_mul_right ?_ _
  rw [lintegral_lintegral_swap hc.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => ∫⁻ z in U, ‖fderiv ℝ g z‖ₑ ^ q) ?_).trans_eq
    (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  calc ∫⁻ z in V, ‖fderiv ℝ g (z + t • h)‖ₑ ^ q
      ≤ ∫⁻ z in (fun z => z + t • h) ⁻¹' U, ‖fderiv ℝ g (z + t • h)‖ₑ ^ q :=
        lintegral_mono_set fun z hz => hseg z hz t (Ioc_subset_Icc_self ht)
    _ = ∫⁻ z in U, ‖fderiv ℝ g z‖ₑ ^ q :=
        (measurePreserving_add_right volume (t • h)).setLIntegral_comp_preimage hUm
          (ENNReal.continuous_rpow_const.comp (continuous_enorm.comp hd)).measurable

/-- The translation bound for one smooth map, compared with a given derivative. -/
theorem eLpNorm_smooth_sub_translate_le [CompleteSpace E] (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {g : ℂ → E} (hg : ContDiff ℝ ∞ g) {f' : ℂ → ℂ →L[ℝ] E}
    (hf : MemLp f' p (volume.restrict U)) (hUm : MeasurableSet U) {h : ℂ}
    (hseg : ∀ z ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, z + t • h ∈ U) :
    eLpNorm (fun z => g (z + h) - g z) p (volume.restrict V) ≤
      ‖h‖ₑ * (eLpNorm f' p (volume.restrict U) +
        eLpNorm (fun z => fderiv ℝ g z - f' z) p (volume.restrict U)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have h1 : eLpNorm (fun z => g (z + h) - g z) p (volume.restrict V) ≤
      ‖h‖ₑ * eLpNorm (fderiv ℝ g) p (volume.restrict U) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp',
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp']
    refine (ENNReal.rpow_le_rpow (lintegral_sub_translate_le hq hg hUm hseg)
      (by positivity : 0 ≤ 1 / p.toReal)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal), ← ENNReal.rpow_mul,
      mul_one_div_cancel (by linarith : p.toReal ≠ 0), ENNReal.rpow_one]
  refine h1.trans (mul_le_mul_right ?_ _)
  have m₁ : AEStronglyMeasurable (fderiv ℝ g) (volume.restrict U) :=
    (hg.continuous_fderiv (by simp)).aestronglyMeasurable
  have h2 := eLpNorm_add_le (μ := volume.restrict U) hf.aestronglyMeasurable
    (m₁.sub hf.aestronglyMeasurable) hp
  rwa [add_sub_cancel f' (fderiv ℝ g)] at h2

/-- **Translates of a limit of this kind differ by at most the shift times the derivative.** -/
theorem eLpNorm_sub_translate_le [CompleteSpace E] (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : HasApproxDeriv p U f f') (hVm : MeasurableSet V) (hUm : MeasurableSet U) {h : ℂ}
    (hseg : ∀ z ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, z + t • h ∈ U) :
    eLpNorm (fun z => f (z + h) - f z) p (volume.restrict V) ≤
      ‖h‖ₑ * eLpNorm f' p (volume.restrict U) := by
  obtain ⟨g, hg, hu, hd⟩ := hf.exists_seq
  have hn : ∀ n, eLpNorm (fun z => g n (z + h) - g n z) p (volume.restrict V) ≤
      ‖h‖ₑ * (eLpNorm f' p (volume.restrict U) +
        eLpNorm (fun z => fderiv ℝ (g n) z - f' z) p (volume.restrict U)) := fun n =>
    eLpNorm_smooth_sub_translate_le hp hp' (hg n) hf.memLp hUm hseg
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n z => g n (z + h) - g n z)
    (fun n => ((hg n).continuous.comp (by fun_prop) |>.sub
      (hg n).continuous).aestronglyMeasurable) _ ?_).trans ?_
  · filter_upwards [ae_restrict_mem hVm] with z hz
    have h0 := hu.tendsto_at (hseg z hz 1 ⟨zero_le_one, le_rfl⟩)
    have h1 := hu.tendsto_at (hseg z hz 0 ⟨le_rfl, zero_le_one⟩)
    simp only [one_smul, zero_smul, add_zero] at h0 h1
    exact h0.sub h1
  · have hlim : Tendsto (fun n => ‖h‖ₑ * (eLpNorm f' p (volume.restrict U) +
        eLpNorm (fun z => fderiv ℝ (g n) z - f' z) p (volume.restrict U))) atTop
        (𝓝 (‖h‖ₑ * eLpNorm f' p (volume.restrict U))) := by
      simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hd) (Or.inr enorm_ne_top)
    exact (liminf_le_liminf (Eventually.of_forall hn)).trans_eq hlim.liminf_eq

end HasApproxDeriv

end Riemannian.Width
