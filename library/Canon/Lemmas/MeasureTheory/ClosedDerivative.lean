/-
The derivative is a closed operator on square integrable functions.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The derivative is closed in `L²`

If differentiable functions on an open set tend to zero in `L²` and their derivatives tend to a
limit in `L²`, then this limit is zero.  So the norm with one derivative is closed: functions that
form a Cauchy sequence in it and tend to zero almost everywhere tend to zero in it.

## Main results

* `MeasureTheory.ae_eq_zero_of_tendsto_fderiv`: the derivative is closed.
* `MeasureTheory.tendsto_eLpNorm_fderiv_of_ae_tendsto`: the norm is closed.
-/

open scoped ContDiff Topology ENNReal
open Set Filter

namespace MeasureTheory

variable {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem MemLp.integrable_smul {_ : MeasurableSpace α} {μ : Measure α} {w : α → ℝ}
    (hw : MemLp w 2 μ) {f : α → F} (hf : MemLp f 2 μ) : Integrable (fun x => w x • f x) μ :=
  memLp_one_iff_integrable.1 (hf.smul (r := 1) hw)

/-- Integrals against a square integrable function are continuous in `L²`. -/
private theorem tendsto_integral_smul {_ : MeasurableSpace α} {μ : Measure α} {w : α → ℝ}
    (hw : MemLp w 2 μ) {f : ℕ → α → F} {g : α → F} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x • f n x ∂μ) atTop (𝓝 (∫ x, w x • g x ∂μ)) := by
  refine tendsto_integral_of_L1' _ (hw.integrable_smul hg).aestronglyMeasurable
    (.of_forall fun n => hw.integrable_smul (hf n)) ?_
  have hb (n : ℕ) : eLpNorm ((fun x => w x • f n x) - fun x => w x • g x) 1 μ ≤
      eLpNorm w 2 μ * eLpNorm (f n - g) 2 μ := by
    refine le_of_eq_of_le (congrArg (eLpNorm · 1 _) ?_)
      (eLpNorm_smul_le_mul_eLpNorm ((hf n).sub hg).1 hw.1)
    ext x
    simp [smul_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
  simpa using ENNReal.Tendsto.const_mul h (.inr hw.eLpNorm_ne_top)

/-- A Cauchy sequence in `L²` has a limit. -/
private theorem exists_tendsto_sub {_ : MeasurableSpace α} {μ : Measure α} {F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F] {f : ℕ → α → F} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n : ℕ × ℕ => eLpNorm (f n.1 - f n.2) 2 μ) atTop (𝓝 0)) :
    ∃ g, MemLp g 2 μ ∧ Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0) := by
  have h1 : CauchySeq fun n => (hf n).toLp (f n) :=
    (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm _).2 <| h.congr fun n => eLpNorm_congr_ae
      ((hf n.1).coeFn_toLp.symm.sub (hf n.2).coeFn_toLp.symm)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨g, Lp.memLp g, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg).congr fun n => ?_⟩
  exact eLpNorm_congr_ae ((hf n).coeFn_toLp.sub .rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [CompleteSpace F]

/-- **The derivative is closed** in `L²`: if differentiable functions tend to zero on an open set
and their derivatives tend to `g`, then `g` is zero. -/
theorem ae_eq_zero_of_tendsto_fderiv {U : Set E} (hU : IsOpen U) {f : ℕ → E → F}
    (hf : ∀ n, DifferentiableOn ℝ (f n) U) {g : E → E →L[ℝ] F}
    (hf' : ∀ n, MemLp (f n) 2 (μ.restrict U))
    (hf'' : ∀ n, MemLp (fderiv ℝ (f n)) 2 (μ.restrict U)) (hg : MemLp g 2 (μ.restrict U))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 (μ.restrict U)) atTop (𝓝 0))
    (h1 : Tendsto (fun n => eLpNorm (fderiv ℝ (f n) - g) 2 (μ.restrict U)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, x ∈ U → g x = 0 := by
  have hgl : LocallyIntegrableOn g U μ := (locallyIntegrableOn_iff hU.isLocallyClosed).2
    fun C hCU hC => by
      have := isFiniteMeasure_restrict.2 (hC.measure_ne_top (μ := μ))
      have h := (hg.mono_measure (Measure.restrict_mono hCU le_rfl)).mono_exponent one_le_two
      exact memLp_one_iff_integrable.1 h
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hgl fun ψ hψ hψc hψU => ?_
  have hψ2 : MemLp ψ 2 (μ.restrict U) := (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict U
  refine ContinuousLinearMap.ext fun v => ?_
  have hd : Continuous fun x => fderiv ℝ ψ x v := (hψ.continuous_fderiv (by simp)).clm_apply
    continuous_const
  have hψv : MemLp (fun x => fderiv ℝ ψ x v) 2 (μ.restrict U) :=
    (hd.memLp_of_hasCompactSupport (hψc.fderiv_apply (𝕜 := ℝ) v)).restrict U
  have h2 := ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto _).comp
    (tendsto_integral_smul hψ2 hf'' hg h1)
  have h3 := (tendsto_integral_smul hψv hf' (MemLp.zero (ε := F)) (by simpa using h0)).neg
  have hsU (x) (hx : x ∉ U) : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hψU h)
  have hsU' (x) (hx : x ∉ U) : fderiv ℝ ψ x v = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψU (tsupport_fderiv_subset ℝ h)),
      zero_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
    rw [hsU x hx, zero_smul]]
  have hfv (n : ℕ) : MemLp (fun x => fderiv ℝ (f n) x v) 2 (μ.restrict U) :=
    (ContinuousLinearMap.apply ℝ F v).comp_memLp' (hf'' n)
  have h4 (n : ℕ) : ∫ x in U, ψ x • fderiv ℝ (f n) x v ∂μ =
      -∫ x in U, fderiv ℝ ψ x v • f n x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hsU x hx, zero_smul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hsU' x hx, zero_smul]]
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (v := v) ?_ ?_ ?_ (fun x _ => ?_) fun x hx => ?_
    · exact IntegrableOn.integrable_of_forall_notMem_eq_zero (hψv.integrable_smul (hf' n))
        fun x hx => smul_eq_zero_of_left (hsU' x hx) _
    · exact IntegrableOn.integrable_of_forall_notMem_eq_zero (hψ2.integrable_smul (hfv n))
        fun x hx => smul_eq_zero_of_left (hsU x hx) _
    · exact IntegrableOn.integrable_of_forall_notMem_eq_zero (hψ2.integrable_smul (hf' n))
        fun x hx => smul_eq_zero_of_left (hsU x hx) _
    · exact ((hψ.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v
    · exact ((hf n).differentiableAt (hU.mem_nhds (hψU hx))).hasFDerivAt.hasLineDerivAt v
  refine tendsto_nhds_unique h2 ?_
  simp only [smul_zero, integral_zero, neg_zero, Pi.zero_apply] at h3
  refine h3.congr fun n => ?_
  rw [← h4 n]
  exact ((ContinuousLinearMap.apply ℝ F v).integral_comp_comm (hψ2.integrable_smul (hf'' n)))

/-- **The norm of order one is closed**: if differentiable functions form a Cauchy sequence in it
and tend to zero almost everywhere, then their norms tend to zero. -/
theorem tendsto_eLpNorm_fderiv_of_ae_tendsto {U : Set E} (hU : IsOpen U) {f : ℕ → E → F}
    (hf : ∀ n, DifferentiableOn ℝ (f n) U) (hf' : ∀ n, MemLp (f n) 2 (μ.restrict U))
    (hf'' : ∀ n, MemLp (fderiv ℝ (f n)) 2 (μ.restrict U))
    (h0 : Tendsto (fun n : ℕ × ℕ => eLpNorm (f n.1 - f n.2) 2 (μ.restrict U)) atTop (𝓝 0))
    (h1 : Tendsto (fun n : ℕ × ℕ => eLpNorm (fderiv ℝ (f n.1) - fderiv ℝ (f n.2)) 2
      (μ.restrict U)) atTop (𝓝 0))
    (ha : ∀ᵐ x ∂μ.restrict U, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (μ.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fderiv ℝ (f n)) 2 (μ.restrict U)) atTop (𝓝 0) := by
  obtain ⟨g₀, hg₀, h2⟩ := exists_tendsto_sub hf' h0
  obtain ⟨g₁, hg₁, h3⟩ := exists_tendsto_sub hf'' h1
  have h4 : g₀ =ᵐ[μ.restrict U] 0 := by
    obtain ⟨ns, hns, h5⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hf' n).1)
      hg₀.1 h2).exists_seq_tendsto_ae
    filter_upwards [ha, h5] with x h6 h7
    exact tendsto_nhds_unique h7 (h6.comp hns.tendsto_atTop)
  have h5 : Tendsto (fun n => eLpNorm (f n) 2 (μ.restrict U)) atTop (𝓝 0) :=
    h2.congr fun n => eLpNorm_congr_ae (by filter_upwards [h4] with x hx; simp [hx])
  have h6 : g₁ =ᵐ[μ.restrict U] 0 := (ae_restrict_iff' hU.measurableSet).2
    (ae_eq_zero_of_tendsto_fderiv hU hf hf' hf'' hg₁ h5 h3)
  exact ⟨h5, h3.congr fun n => eLpNorm_congr_ae (by filter_upwards [h6] with x hx; simp [hx])⟩

end MeasureTheory
