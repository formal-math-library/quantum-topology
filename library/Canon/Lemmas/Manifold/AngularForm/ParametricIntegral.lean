/-
Integrals over a vector space of families with locally bounded support.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrals of families with locally bounded support

For a smooth family `f p x` whose support in `x` lies in the ball of radius `R p`, with `R`
continuous, the integral over `x` is smooth in `p` and is differentiated under the integral sign.

## Main results

* `AngularForm.contDiffOn_integral`: smoothness.
* `AngularForm.fderiv_integral_apply`: the derivative.
* `AngularForm.integral_fderiv_apply_eq_zero`: the integral of a derivative vanishes.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology Convolution

noncomputable section

namespace AngularForm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : P → X → F} {U : Set P} {R : P → ℝ}

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedSpace ℝ F] in
/-- Near a point of `U` one ball contains all the supports. -/
theorem exists_nhds_support_subset (hU : IsOpen U) (hR : ContinuousOn R U)
    (hb : ∀ p ∈ U, ∀ x, f p x ≠ 0 → ‖x‖ ≤ R p) {p : P} (hp : p ∈ U) :
    ∃ (W : Set P) (r : ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ∀ q ∈ W, ∀ x, x ∉ closedBall (0 : X) r → f q x = 0 := by
  refine ⟨U ∩ R ⁻¹' Iio (R p + 1), R p + 1, hR.isOpen_inter_preimage hU isOpen_Iio,
    ⟨hp, lt_add_one (R p)⟩, inter_subset_left, fun q hq x hx => by_contra fun h => hx ?_⟩
  rw [mem_closedBall_zero_iff]
  exact (hb q hq.1 x h).trans hq.2.le

/-- **Smoothness of the integral.** -/
theorem contDiffOn_integral (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ ↿f (U ×ˢ univ))
    (hR : ContinuousOn R U) (hb : ∀ p ∈ U, ∀ x, f p x ≠ 0 → ‖x‖ ≤ R p) :
    ContDiffOn ℝ ∞ (fun p => ∫ x, f p x ∂μ) U := by
  intro p hp
  obtain ⟨W, r, hW, hpW, hWU, hsupp⟩ := exists_nhds_support_subset hU hR hb hp
  have h := contDiffOn_convolution_right_with_param (μ := μ) (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.lsmul ℝ ℝ) (f := fun _ : X => (1 : ℝ)) hW (isCompact_closedBall 0 r)
    (fun q x hq hx => hsupp q hq x hx) (locallyIntegrable_const 1)
    (hf.mono (prod_mono hWU subset_rfl))
  have h' : ContDiffOn ℝ ∞ (fun q => ∫ x, f q x ∂μ) W := by
    refine (h.comp (contDiffOn_id.prodMk contDiffOn_const) fun q hq => ⟨hq, mem_univ (0 : X)⟩).congr
      fun q _ => ?_
    simp only [Function.comp_apply, id_eq, convolution_def, ContinuousLinearMap.lsmul_apply,
      one_smul, zero_sub]
    exact (integral_neg_eq_self (f q) μ).symm
  exact (h'.contDiffAt (hW.mem_nhds hpW)).contDiffWithinAt

/-- **Differentiation under the integral sign.** -/
theorem fderiv_integral_apply (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ ↿f (U ×ˢ univ))
    (hR : ContinuousOn R U) (hb : ∀ p ∈ U, ∀ x, f p x ≠ 0 → ‖x‖ ≤ R p) {p : P} (hp : p ∈ U)
    (v : P) :
    fderiv ℝ (fun q => ∫ x, f q x ∂μ) p v = ∫ x, fderiv ℝ (fun q => f q x) p v ∂μ := by
  obtain ⟨W, r, hW, hpW, hWU, hsupp⟩ := exists_nhds_support_subset hU hR hb hp
  have hsec : ∀ x, ∀ q ∈ W, ContDiffAt ℝ ∞ (fun q => f q x) q := fun x q hq =>
    (hf.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun q hq => (⟨hq, mem_univ x⟩ : (q, x) ∈ U ×ˢ univ)).contDiffAt (hU.mem_nhds (hWU hq))
  have hd : ∀ x, ∀ q ∈ W, fderiv ℝ (fun q => f q x) q =
      (fderiv ℝ (↿f) (q, x)).comp (ContinuousLinearMap.inl ℝ P X) := fun x q hq =>
    (((hf.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hWU hq, mem_univ x⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q x)).fderiv
  have hcd : ContinuousOn (fun z : P × X =>
      (fderiv ℝ (↿f) z).comp (ContinuousLinearMap.inl ℝ P X)) (U ×ˢ univ) :=
    ((hf.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_comp continuousOn_const)
  have hz : ∀ x, x ∉ closedBall (0 : X) r → ∀ q ∈ W, fderiv ℝ (fun q => f q x) q = 0 :=
    fun x hx q hq => by
      have h0 : (fun q => f q x) =ᶠ[𝓝 q] fun _ => (0 : F) := by
        filter_upwards [hW.mem_nhds hq] with q' hq' using hsupp q' hq' x hx
      rw [h0.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  -- the bound, uniform near `p`
  have hev : ∀ᶠ q in 𝓝 p, ∀ x ∈ closedBall (0 : X) r,
      ‖(fderiv ℝ (↿f) (q, x)).comp (ContinuousLinearMap.inl ℝ P X)‖ <
        ‖(fderiv ℝ (↿f) (p, x)).comp (ContinuousLinearMap.inl ℝ P X)‖ + 1 := by
    refine (isCompact_closedBall (0 : X) r).eventually_forall_of_forall_eventually fun x _ => ?_
    set G : P × X → ℝ := fun z => ‖(fderiv ℝ (↿f) z).comp (ContinuousLinearMap.inl ℝ P X)‖
    have hG : ContinuousOn G (U ×ˢ univ) := hcd.norm
    have h1 : ContinuousAt G (p, x) :=
      hG.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ x⟩)
    have hGp : Continuous fun x => G (p, x) :=
      hG.comp_continuous (Continuous.prodMk_right p) fun x => ⟨hp, mem_univ x⟩
    have h2 : ContinuousAt (fun z : P × X => G (p, z.2) + 1) (p, x) :=
      ((hGp.comp continuous_snd).add continuous_const).continuousAt
    exact h1.eventually_lt h2 (lt_add_one _)
  obtain ⟨t, ht, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hW.eventually_mem hpW).and hev)
  set bound : X → ℝ := (closedBall (0 : X) r).indicator fun x =>
    ‖(fderiv ℝ (↿f) (p, x)).comp (ContinuousLinearMap.inl ℝ P X)‖ + 1
  have hsecx : ∀ q ∈ W, Continuous (f q) := fun q hq =>
    hf.continuousOn.comp_continuous (Continuous.prodMk_right q) fun x => ⟨hWU hq, mem_univ x⟩
  have hint : Integrable (f p) μ := (hsecx p hpW).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx => hsupp p hpW x hx)
  have hcont : Continuous fun x => (fderiv ℝ (↿f) (p, x)).comp (ContinuousLinearMap.inl ℝ P X) :=
    hcd.comp_continuous (Continuous.prodMk_right p) fun x => ⟨hp, mem_univ x⟩
  have hbound : Integrable bound μ :=
    ((hcont.norm.add continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).integrable_indicator measurableSet_closedBall
  have hcd' : Continuous fun x => fderiv ℝ (fun q => f q x) p := by
    simp only [hd _ p hpW]
    exact hcont
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := f) (F' := fun q x => fderiv ℝ (fun q => f q x) q) (bound := bound)
    (Metric.ball_mem_nhds p ht)
    (by filter_upwards [hW.mem_nhds hpW] with q hq using (hsecx q hq).aestronglyMeasurable)
    hint hcd'.aestronglyMeasurable
    (Eventually.of_forall fun x q hq => by
      by_cases hx : x ∈ closedBall (0 : X) r
      · rw [hd x q (hball q hq).1]
        simp only [bound, indicator_of_mem hx]
        exact ((hball q hq).2 x hx).le
      · rw [hz x hx q (hball q hq).1]
        simp [bound, indicator_of_notMem hx])
    hbound
    (Eventually.of_forall fun x q hq =>
      ((hsec x q (hball q hq).1).differentiableAt (by simp)).hasFDerivAt)
  rw [key.fderiv, ContinuousLinearMap.integral_apply]
  exact hcd'.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx => hz x hx p hpW)

/-- The integral of a directional derivative of a compactly supported function vanishes. -/
theorem integral_fderiv_apply_eq_zero {h : X → F} (hh : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (v : X) : ∫ x, fderiv ℝ h x v ∂μ = 0 := by
  have hi : Integrable (fun x => fderiv ℝ h x v) μ :=
    ((hh.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := fun _ : X => (1 : ℝ)) (g := h) (v := v) (by simp) (by simpa using hi)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) fun x _ => hh.differentiable one_ne_zero x
  simpa using key

end AngularForm
