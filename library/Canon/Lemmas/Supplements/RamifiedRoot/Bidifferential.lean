/-
The Bergman kernel of a Riemann surface as a function of two coordinates.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Canon.Lemmas.FurtherTheory.RamifiedRoot.RegularPart
import Canon.Lemmas.FurtherTheory.RiemannRelations.Coefficient
import Canon.Lemmas.Supplements.SeveralVariables.Hartogs
import Canon.Lemmas.TopologicalRecursion.DoubleSeries

/-!
# The Bergman kernel in two coordinates

The kernel is symmetric and holomorphic in one variable off the diagonal.  By Hartogs' theorem it is
then continuous in both variables, and near the diagonal it differs from its double pole by a
continuous function.

## Main results

* `Supplements.RamifiedRoot.continuousAt_kernelCoeff`: continuity off the diagonal.
* `Supplements.RamifiedRoot.exists_continuousOn_kernelCoeff`: the regular part on the diagonal.
* `Supplements.RamifiedRoot.exists_continuousOn_doublePole`: the same for the bidifferential of a
  coordinate.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion StableMappingClass.Moduli
open FurtherTheory FurtherTheory.RiemannRelations
open scoped Topology Manifold

namespace Supplements.RamifiedRoot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coefficient of the form `K` in two points in the charts `e` and `e'`. -/
def kernelCoeff (K : X → X → ℂ) (e e' : atlas ℂ X) (z w : ℂ) : ℂ :=
  formOf (fun p => formOf (K p) e' w) e z

/-- A constant multiple of a form. -/
theorem formOf_mul_const (η : X → ℂ) (c : ℂ) (e : atlas ℂ X) (z : ℂ) :
    formOf (fun p => η p * c) e z = formOf η e z * c := by
  by_cases hz : z ∈ e.1.target
  · rw [formOf_apply _ e hz, formOf_apply _ e hz, mul_right_comm]
  · rw [formOf, formOf, indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]

/-- The coefficient is that of a form in the first point times a derivative. -/
theorem kernelCoeff_eq {K : X → X → ℂ} (hK : ∀ p q, K p q = K q p) (e e' : atlas ℂ X) {z w : ℂ}
    (hw : w ∈ e'.1.target) : kernelCoeff K e e' z w =
      formOf (K (e'.1.symm w)) e z * deriv (chartAt ℂ (e'.1.symm w) ∘ e'.1.symm) w := by
  rw [kernelCoeff, ← formOf_mul_const]
  refine congrArg (fun η => formOf η e z) (funext fun p => ?_)
  rw [formOf_apply _ e' hw, hK]

/-- The coefficients of a symmetric form are symmetric. -/
theorem kernelCoeff_comm {K : X → X → ℂ} (hK : ∀ p q, K p q = K q p) (e e' : atlas ℂ X) (z w : ℂ) :
    kernelCoeff K e e' z w = kernelCoeff K e' e w z := by
  by_cases hw : w ∈ e'.1.target
  · by_cases hz : z ∈ e.1.target
    · rw [kernelCoeff_eq hK e e' hw, kernelCoeff_eq hK e' e hz, formOf_apply _ e hz,
        formOf_apply _ e' hw, hK]
      ring
    · have h1 : ∀ p, formOf (K p) e z = 0 := fun p => indicator_of_notMem hz _
      have h2 : formOf (fun _ : X => (0 : ℂ)) e' w = 0 := by
        rw [formOf_apply _ e' hw, zero_mul]
      rw [kernelCoeff, kernelCoeff, funext h1, h2]
      exact indicator_of_notMem hz _
  · have h1 : ∀ p, formOf (K p) e' w = 0 := fun p => indicator_of_notMem hw _
    rw [kernelCoeff, kernelCoeff, funext h1]
    refine Eq.trans ?_ (indicator_of_notMem hw _).symm
    by_cases hz : z ∈ e.1.target
    · rw [formOf_apply _ e hz, zero_mul]
    · exact indicator_of_notMem hz _

variable [RiemannSurface X]

/-- If a form is analytic at a point, in its preferred chart, then it is so in every chart. -/
theorem differentiableAt_formOf {η : X → ℂ} (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target)
    (h : AnalyticAt ℂ (chartCoeff η (e.1.symm z)) (extChartAt 𝓘(ℂ) (e.1.symm z) (e.1.symm z))) :
    DifferentiableAt ℂ (formOf η e) z := by
  set q := e.1.symm z with hq
  have hs : z ∈ (e.1.symm.trans (chartMem q).1).source := ⟨hz, mem_chart_source ℂ q⟩
  have h1 : DifferentiableAt ℂ (formOf η (chartMem q)) ((e.1.symm.trans (chartMem q).1) z) :=
    h.differentiableAt.congr_of_eventuallyEq
      (by filter_upwards [(chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with w hw
          exact formOf_eq_chartCoeff η hw)
  have h2 := (h1.comp z (differentiableAt_transition _ e hs)).fun_mul
    (((differentiableOn_transition (chartMem q) e).deriv
      (e.1.symm.trans (chartMem q).1).open_source).differentiableAt
        ((e.1.symm.trans (chartMem q).1).open_source.mem_nhds hs))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(e.1.symm.trans (chartMem q).1).open_source.mem_nhds hs] with w hw
  exact isCovariant_formOf η (chartMem q) e w hw

/-- The regular part at a double pole on the diagonal is continuous. -/
theorem exists_continuousOn_sub {k : ℂ → ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : ∀ w ∈ ball z₀ ρ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ z in 𝓝[≠] w, k z w = 1 / (z - w) ^ 2 + g z)
    (h2 : ∀ w ∈ ball z₀ ρ, ∀ z ∈ closedBall z₀ ρ, z ≠ w → DifferentiableAt ℂ (fun z => k z w) z)
    (h3 : ∀ w ∈ ball z₀ ρ, ∀ z ∈ closedBall z₀ ρ, z ≠ w →
      ContinuousAt (Function.uncurry k) (z, w)) :
    ∃ E : ℂ → ℂ → ℂ, ContinuousOn (Function.uncurry E) (ball z₀ ρ ×ˢ ball z₀ ρ) ∧
      ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, z ≠ w → k z w = 1 / (z - w) ^ 2 + E z w := by
  have hb : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) ρ → z + z₀ ∈ ball z₀ ρ := fun hz => by simpa using hz
  have hb' : ∀ {z : ℂ}, z ∈ ball z₀ ρ → z - z₀ ∈ ball (0 : ℂ) ρ := fun hz => by
    simpa [dist_eq_norm] using hz
  have hc : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) ρ → z + z₀ ∈ closedBall z₀ ρ := fun hz => by
    simpa using hz
  refine (exists_continuousOn_regularPart (k := fun z w => k (z + z₀) (w + z₀)) hρ
    (fun w hw => ?_) (fun w hw z hz hzw => ?_) fun x hx => ?_).elim fun E hE =>
      ⟨fun z w => E (z - z₀) (w - z₀), hE.1.comp (f := fun x : ℂ × ℂ => (x.1 - z₀, x.2 - z₀))
        (by fun_prop) fun x hx => ⟨hb' hx.1, hb' hx.2⟩, fun z hz w hw hzw => by
          simpa using hE.2 _ (hb' hz) _ (hb' hw) fun h => hzw (sub_left_injective h)⟩
  · obtain ⟨g, hg, h4⟩ := h1 _ (hb hw)
    refine ⟨fun z => g (z + z₀), hg.fun_comp (f := fun z => z + z₀) (by fun_prop), ?_⟩
    have h5 : Tendsto (fun z => z + z₀) (𝓝[≠] w) (𝓝[≠] (w + z₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (by fun_prop) _ _ rfl |>.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz h =>
          hz (add_left_injective _ h)⟩
    filter_upwards [h5.eventually h4] with z hz
    rw [hz, add_sub_add_right_eq_sub]
  · exact (h2 _ (hb hw) _ (hc hz) fun h => hzw (add_left_injective _ h)).comp z
      (f := fun z => z + z₀) (by fun_prop)
  · refine (ContinuousAt.comp (g := Function.uncurry k) (f := fun x : ℂ × ℂ => (x.1 + z₀, x.2 + z₀))
      (h3 _ (hb hx.2) _ (hc (sphere_subset_closedBall hx.1)) fun h => ?_)
      (by fun_prop)).continuousWithinAt
    have h5 := mem_ball.1 hx.2
    rw [← add_left_injective _ h] at h5
    exact h5.ne hx.1

/-- The double pole of a coordinate differs from that of another one by a continuous function. -/
theorem exists_continuousOn_doublePole {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (h0 : deriv f z₀ ≠ 0) : ∃ ρ > 0, ∃ E : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry E) (ball z₀ ρ ×ˢ ball z₀ ρ) ∧
      ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, z ≠ w →
        deriv f z * deriv f w / (f z - f w) ^ 2 = 1 / (z - w) ^ 2 + E z w := by
  have hφ := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv h0
  set φ := hφ.toOpenPartialHomeomorph f
  have h1 : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧ z ∈ φ.source :=
    hf.eventually_analyticAt.and ((hf.deriv.continuousAt.eventually_ne h0).and
      (φ.open_source.mem_nhds hφ.mem_toOpenPartialHomeomorph_source))
  obtain ⟨R, hR, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hc : closedBall z₀ (R / 2) ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR)
  have hb : ball z₀ (R / 2) ⊆ ball z₀ R := ball_subset_closedBall.trans hc
  have hinj : InjOn f (ball z₀ R) := fun z hz w hw h => φ.injOn (h2 z hz).2.2 (h2 w hw).2.2 h
  have h3 : ∀ z ∈ ball z₀ R, ∀ w ∈ ball z₀ R, z ≠ w → (f z - f w) ^ 2 ≠ 0 := fun z hz w hw hzw =>
    pow_ne_zero 2 (sub_ne_zero.2 (hinj.ne hz hw hzw))
  obtain ⟨E, hE⟩ := exists_continuousOn_sub
    (k := fun z w => deriv f z * deriv f w / (f z - f w) ^ 2) (half_pos hR) (fun w hw => by
      obtain ⟨G, hG, h4⟩ := exists_differentiableOn_sub_sq isOpen_ball
        (fun z hz => (h2 z hz).1.differentiableAt.differentiableWithinAt) hinj (hb hw)
        (h2 w (hb hw)).2.1
      refine ⟨G, hG.analyticAt (isOpen_ball.mem_nhds (hb hw)), ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hb hw))] with z hz hzb
      rw [h4 z hzb hz, add_sub_cancel])
    (fun w hw z hz hzw => by
      have h4 := h2 z (hc hz)
      exact (h4.1.deriv.differentiableAt.mul_const _).fun_div
        ((h4.1.differentiableAt.sub_const _).fun_pow 2) (h3 z (hc hz) w (hb hw) hzw))
    fun w hw z hz hzw => by
      have h4 := h2 z (hc hz)
      have h5 := h2 w (hb hw)
      have c1 : ∀ {h : ℂ → ℂ}, AnalyticAt ℂ h z → ContinuousAt (fun x : ℂ × ℂ => h x.1) (z, w) :=
        fun hh => hh.continuousAt.comp (f := Prod.fst) continuousAt_fst
      have c2 : ∀ {h : ℂ → ℂ}, AnalyticAt ℂ h w → ContinuousAt (fun x : ℂ × ℂ => h x.2) (z, w) :=
        fun hh => hh.continuousAt.comp (f := Prod.snd) continuousAt_snd
      exact ((c1 h4.1.deriv).mul (c2 h5.1.deriv)).div (((c1 h4.1).sub (c2 h5.1)).pow 2)
        (h3 z (hc hz) w (hb hw) hzw)
  exact ⟨R / 2, half_pos hR, E, hE⟩

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {hAB : IsMarking A B}
  {K : X → X → ℂ}

/-- Off the diagonal the kernel is holomorphic in the first variable. -/
theorem differentiableAt_kernelCoeff (hK : IsNormalised hAB K) {e e' : atlas ℂ X} {z w : ℂ}
    (hz : z ∈ e.1.target) (hw : w ∈ e'.1.target) (h : e.1.symm z ≠ e'.1.symm w) :
    DifferentiableAt ℂ (fun z => kernelCoeff K e e' z w) z := by
  simp only [kernelCoeff_eq hK.symm e e' hw]
  exact (differentiableAt_formOf e hz (hK.analyticAt _ _ h)).mul_const _

/-- Off the diagonal the kernel is continuous in both variables. -/
theorem continuousAt_kernelCoeff (hK : IsNormalised hAB K) {e e' : atlas ℂ X} {z w : ℂ}
    (hz : z ∈ e.1.target) (hw : w ∈ e'.1.target) (h : e.1.symm z ≠ e'.1.symm w) :
    ContinuousAt (Function.uncurry (kernelCoeff K e e')) (z, w) := by
  obtain ⟨U, V, hU, hV, hzU, hwV, hUV⟩ := t2_separation h
  have hU' := e.1.isOpen_inter_preimage_symm hU
  have hV' := e'.1.isOpen_inter_preimage_symm hV
  refine (SeveralVariables.continuousOn_uncurry hU' hV' (fun w hw z hz =>
    (differentiableAt_kernelCoeff hK hz.1 hw.1 (hUV.ne_of_mem hz.2 hw.2)).differentiableWithinAt)
    fun z hz w hw => ?_).continuousAt (prod_mem_nhds (hU'.mem_nhds ⟨hz, hzU⟩)
      (hV'.mem_nhds ⟨hw, hwV⟩))
  rw [funext fun w => kernelCoeff_comm hK.symm e e' z w]
  exact (differentiableAt_kernelCoeff hK hw.1 hz.1
    (hUV.ne_of_mem hz.2 hw.2).symm).differentiableWithinAt

/-- Near each point the kernel differs from its double pole by a continuous function. -/
theorem exists_continuousOn_kernelCoeff (hK : IsNormalised hAB K) {e : atlas ℂ X} {z₀ : ℂ}
    (hz₀ : z₀ ∈ e.1.target) : ∃ ρ > 0, ∃ E : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry E) (ball z₀ ρ ×ˢ ball z₀ ρ) ∧
      ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, z ≠ w →
        kernelCoeff K e e z w = 1 / (z - w) ^ 2 + E z w := by
  obtain ⟨ρ, hρ, h1⟩ := nhds_basis_closedBall.mem_iff.1 (e.1.open_target.mem_nhds hz₀)
  have hb : ball z₀ ρ ⊆ e.1.target := ball_subset_closedBall.trans h1
  have h2 : ∀ w ∈ ball z₀ ρ, ∀ z ∈ closedBall z₀ ρ, z ≠ w → e.1.symm z ≠ e.1.symm w :=
    fun w hw z hz hzw h => hzw (e.1.symm.injOn (h1 hz) (hb hw) h)
  refine ⟨ρ, hρ, exists_continuousOn_sub hρ (fun w hw => ?_) (fun w hw z hz hzw =>
    differentiableAt_kernelCoeff hK (h1 hz) (hb hw) (h2 w hw z hz hzw)) fun w hw z hz hzw =>
      continuousAt_kernelCoeff hK (h1 hz) (hb hw) (h2 w hw z hz hzw)⟩
  set q := e.1.symm w
  set f := e.1.symm.trans (chartMem q).1
  have hs : w ∈ f.source := ⟨hb hw, mem_chart_source ℂ q⟩
  have hf : AnalyticAt ℂ f w := (differentiableOn_transition (chartMem q) e).analyticAt
    (f.open_source.mem_nhds hs)
  have hf0 : deriv f w ≠ 0 := deriv_transition_ne_zero (chartMem q) e hs
  obtain ⟨h, hh, h3⟩ := hK.diagonal q
  obtain ⟨G, hG, h4⟩ := exists_differentiableOn_sub_sq f.open_source
    (differentiableOn_transition (chartMem q) e) f.injOn hs hf0
  refine ⟨fun z => G z + h (f z) * deriv f z * deriv f w,
    (hG.analyticAt (f.open_source.mem_nhds hs)).fun_add (((AnalyticAt.fun_comp (g := h) (f := f)
      hh hf).fun_mul hf.deriv).fun_mul analyticAt_const), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (f.open_source.mem_nhds hs),
    (hf.differentiableAt.hasDerivAt.tendsto_nhdsNE hf0).eventually h3] with z hzw hz h5
  rw [kernelCoeff_eq hK.symm e e (hb hw), isCovariant_formOf (K q) (chartMem q) e z hz,
    formOf_eq_chartCoeff (K q) (f.map_source hz).1, h4 z hz hzw]
  have h6 : chartCoeff (K q) q (f z) = 1 / (f z - f w) ^ 2 + h (f z) := h5
  change chartCoeff (K q) q (f z) * deriv f z * deriv f w = 1 / (z - w) ^ 2 +
    (deriv f z * deriv f w / (f z - f w) ^ 2 - 1 / (z - w) ^ 2 + h (f z) * deriv f z * deriv f w)
  rw [h6]
  ring

end Supplements.RamifiedRoot
