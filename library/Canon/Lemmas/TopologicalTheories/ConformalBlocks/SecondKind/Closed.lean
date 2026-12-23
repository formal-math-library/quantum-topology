/-
Holomorphic forms and their conjugates are closed.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Loops
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Covector
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Holomorphic forms are closed

Near every point a holomorphic form is the differential of a primitive of its coefficient in a
chart, and the conjugate of a closed form is closed.

## Main results

* `FarTopology.ConformalBlocks.isClosedField_of_mem_holomorphicForms`.
* `FarTopology.ConformalBlocks.isClosedField_covectorOfForm_sub`: the forms `θ - k̄`.
-/

open Set Filter StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X]

/-- **A form holomorphic on an open set has a primitive near each of its points.** -/
theorem IsHolomorphicFormOn.exists_isPrimitiveOn (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {η : CovectorField X}
    {U : Set X} (hU : IsOpen U) (hη : IsHolomorphicFormOn η U) {x : X} (hxU : x ∈ U) :
    ∃ W F, x ∈ W ∧ IsPrimitiveOn η W F := by
  set e := chartMem x
  obtain ⟨f, hf, hfη⟩ := hη e.1 (IsManifold.subset_maximalAtlas e.2)
  have hx : x ∈ e.1.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.1.isOpen_image_of_subset_source
    (e.1.open_source.inter hU) inter_subset_left) _ (mem_image_of_mem _ ⟨hx, hxU⟩)
  obtain ⟨G, hG⟩ := (hf.mono hball).isExactOn_ball
  set W : Set X := e.1.source ∩ e.1 ⁻¹' Metric.ball (e.1 x) r
  have hGd : DifferentiableOn ℂ G (Metric.ball (e.1 x) r) := fun w hw =>
    (hG w hw).differentiableAt.differentiableWithinAt
  refine ⟨W, G ∘ e.1, ⟨hx, Metric.mem_ball_self hr⟩, ⟨e.1.isOpen_inter_preimage Metric.isOpen_ball,
    ?_, fun y hy => ?_⟩⟩
  · exact ((((hGd.contDiffOn Metric.isOpen_ball (n := ∞)).restrict_scalars ℝ)).contMDiffOn).comp
      ((hs e.1 e.2).mono inter_subset_left) fun y hy => hy.2
  · have hyU : y ∈ U := by
      obtain ⟨y', ⟨hy', hy'U⟩, he⟩ := hball hy.2
      rwa [e.1.injOn hy' hy.1 he] at hy'U
    have hev : (G ∘ e.1) ∘ e.1.symm =ᶠ[𝓝 (e.1 y)] G := by
      filter_upwards [e.1.open_target.mem_nhds (e.1.map_source hy.1)] with w hw
      simp [e.1.right_inv hw]
    have hd : DifferentiableAt ℂ G (e.1 y) := (hG _ hy.2).differentiableAt
    refine ContinuousLinearMap.ext fun v => ?_
    rw [mfderiv_eq_wirtinger hC (IsManifold.subset_maximalAtlas e.2) hy.1
      ((hd.restrictScalars ℝ).congr_of_eventuallyEq hev), (wirtinger_congr hev).1,
      (wirtinger_congr hev).2, (wirtinger_of_differentiableAt hd).1,
      (wirtinger_of_differentiableAt hd).2, (hG _ hy.2).deriv, zero_mul, add_zero]
    exact hfη y ⟨hy.1, hyU⟩ v

/-- **A holomorphic form is closed.** -/
theorem isClosedField_of_mem_holomorphicForms (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {η : CovectorField X}
    (hη : η ∈ holomorphicForms X) : IsClosedField η := fun x =>
  IsHolomorphicFormOn.exists_isPrimitiveOn hC hs isOpen_univ hη (mem_univ x)

omit [RiemannSurface X] in
/-- The field of a conjugate family is the conjugate of the field of the family. -/
theorem covectorOfConjForm_conj (k : atlas ℂ X → ℂ → ℂ) :
    covectorOfConjForm (fun e z => conj (k e z)) =
      fun y => Complex.conjCLE.toContinuousLinearMap.comp (covectorOfForm k y) := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  show conj (k _ _) * conj _ = conj (k _ _ * _)
  rw [map_mul]

/-- The field `θ dz - k̄ dz̄` of two holomorphic families is closed. -/
theorem isClosedField_covectorOfForm_sub (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    {θ k : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ RiemannSurface.holomorphicOneForms X)
    (hk : k ∈ RiemannSurface.holomorphicOneForms X) :
    IsClosedField (covectorOfForm θ - covectorOfConjForm fun e z => conj (k e z)) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (covectorOfConjForm fun e z => conj (k e z)),
    covectorOfConjForm_conj]
  exact (isClosedField_of_mem_holomorphicForms hC hs (covectorOfForm_mem hC hθ)).add
    ((isClosedField_of_mem_holomorphicForms hC hs (covectorOfForm_mem hC hk)).conj.smul (-1))

end FarTopology.ConformalBlocks

end
