/-
One-forms along smooth paths on a surface with a complex atlas.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Covector
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forms along paths

A form with continuous coefficients is continuous along the velocity of a smooth path, so its
integrals along paths are additive, and the integral of a differential round a loop vanishes.

## Main results

* `FarTopology.ConformalBlocks.continuous_apply_velocity`.
* `FarTopology.ConformalBlocks.pathIntegral_differential_loop`.
-/

open Set Filter StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- A form with continuous coefficients is continuous along the velocity of a smooth path. -/
theorem continuous_apply_velocity (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {η : CovectorField X}
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (h : ∀ t, ∀ e : atlas ℂ X, γ t ∈ e.1.source → ∃ a b : ℂ → ℂ, ContinuousAt a (e.1 (γ t)) ∧
      ContinuousAt b (e.1 (γ t)) ∧ ∀ᶠ y in 𝓝 (γ t), ∀ v, η y v =
        a (e.1 y) * coordinateDifferential e.1 y v + b (e.1 y) * conj (coordinateDifferential e.1 y v)) :
    Continuous fun t => η (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  set e := chartMem (γ t₀)
  have he : γ t₀ ∈ e.1.source := mem_chart_source ℂ _
  obtain ⟨a, b, ha, hb, hη⟩ := h t₀ e he
  set J := γ ⁻¹' e.1.source
  have hJ : IsOpen J := e.1.open_source.preimage hγ.continuous
  have hd : ContDiffOn ℝ ∞ (e.1 ∘ γ) J :=
    contMDiffOn_iff_contDiffOn.1 ((hs e.1 e.2).comp hγ.contMDiffOn fun _ ht => ht)
  have hd' : ContinuousAt (deriv (e.1 ∘ γ)) t₀ :=
    (hd.continuousOn_deriv_of_isOpen hJ (by simp)).continuousAt (hJ.mem_nhds he)
  have he' : ContinuousAt (fun t => e.1 (γ t)) t₀ :=
    (e.1.continuousAt he).comp hγ.continuous.continuousAt
  refine (((ha.comp_of_eq he' rfl).mul hd').add ((hb.comp_of_eq he' rfl).mul
    (Complex.continuous_conj.continuousAt.comp hd'))).congr ?_
  filter_upwards [hγ.continuous.continuousAt.eventually hη, hJ.mem_nhds he] with t ht htJ
  have hvel : coordinateDifferential e.1 (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) =
      deriv (e.1 ∘ γ) t := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp t (hC _ e.2 _ htJ).1
      (hγ.mdifferentiableAt (by simp))]
    rfl
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  rw [ht, hvel]

/-- The form `θ dz + σ dz̄` of smooth families is continuous along smooth paths. -/
theorem continuous_covector_velocity (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ RiemannSurface.holomorphicOneForms X)
    {σ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    Continuous fun t => (covectorOfForm θ - covectorOfConjForm σ : CovectorField X) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) := by
  refine continuous_apply_velocity hC hs hγ fun t e ht => ⟨θ e, fun z => -σ e z, ?_, ?_, ?_⟩
  · exact (hθ e e).1.continuousOn.continuousAt (e.1.open_target.mem_nhds (e.1.map_source ht))
  · exact ((hσ e e).1.continuousOn.continuousAt
      (e.1.open_target.mem_nhds (e.1.map_source ht))).neg
  · filter_upwards [e.1.open_source.mem_nhds ht] with y hy v
    show covectorOfForm θ y v - covectorOfConjForm σ y v = _
    rw [covectorOfForm_apply hC (fun a b z hz _ => (hθ a b).2.2 z hz) e hy,
      covectorOfConjForm_apply hC (fun a b z hz _ => (hσ a b).2.2 z hz) e hy]
    ring

/-- A form holomorphic on an open set is continuous along smooth paths in it. -/
theorem IsHolomorphicFormOn.continuous_velocity (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {U : Set X} (hU : IsOpen U)
    {η : CovectorField X} (hη : IsHolomorphicFormOn η U)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hγU : range γ ⊆ U) :
    Continuous fun t => η (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) := by
  refine continuous_apply_velocity hC hs hγ fun t e ht => ?_
  obtain ⟨f, hf, hfη⟩ := hη e.1 (IsManifold.subset_maximalAtlas e.2)
  have hS : IsOpen (e.1.source ∩ U) := e.1.open_source.inter hU
  refine ⟨f, fun _ => 0, ?_, continuousAt_const, ?_⟩
  · exact hf.continuousOn.continuousAt ((e.1.isOpen_image_of_subset_source hS
      inter_subset_left).mem_nhds (mem_image_of_mem _ ⟨ht, hγU (mem_range_self t)⟩))
  · filter_upwards [hS.mem_nhds ⟨ht, hγU (mem_range_self t)⟩] with y hy v
    rw [hfη y hy v, zero_mul, add_zero]

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The integral of a sum of forms continuous along the path is the sum of the integrals. -/
theorem pathIntegral_add {η η' : CovectorField X} {γ : ℝ → X}
    (h : Continuous fun t => η (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)))
    (h' : Continuous fun t => η' (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) :
    pathIntegral (η + η') γ = pathIntegral η γ + pathIntegral η' γ :=
  intervalIntegral.integral_add (h.intervalIntegrable 0 1) (h'.intervalIntegrable 0 1)

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- **The integral of a differential round a loop is zero.** -/
theorem pathIntegral_differential_loop {F : X → ℂ} {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hper : Function.Periodic γ 1)
    (hF : ∀ t, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) F (γ t))
    (hc : Continuous fun t => coordinateDifferential F (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) :
    pathIntegral (fun y => coordinateDifferential F y) γ = 0 := by
  have hd : ∀ t, HasDerivAt (F ∘ γ) (coordinateDifferential F (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) t := fun t => by
    have h := (hF t).comp t (hγ.mdifferentiableAt (by simp))
    have h' : DifferentiableAt ℝ (F ∘ γ) t := mdifferentiableAt_iff_differentiableAt.1 h
    refine h'.hasDerivAt.congr_deriv ?_
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
      mfderiv_comp t (hF t) (hγ.mdifferentiableAt (by simp))]
    rfl
  rw [pathIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)]
  have := hper 0
  simp only [zero_add] at this
  simp [this]

end FarTopology.ConformalBlocks

end
