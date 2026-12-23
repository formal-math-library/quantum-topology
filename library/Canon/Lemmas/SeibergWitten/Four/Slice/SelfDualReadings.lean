/-
Smooth convergence of self-dual forms in the frames of the Seiberg-Witten operator.
-/
import Canon.Lemmas.Manifold.SmoothFormTopology.SelfDualSpace
import Canon.Lemmas.Manifold.SpincFour.Operator.FormReadings
import Canon.Lemmas.SeibergWitten.Four.SmoothTopology

/-!
# Self-dual forms in frames

The coefficients of a two-form in the positive frame of a chart are a linear function of its
components in the chart that depends smoothly on the point, so self-dual forms that converge in
the smooth topology have readings in the frames that converge with all derivatives.

## Main results

* `Manifold.exists_selfDualCoeff_change`: from components to coefficients.
* `Manifold.SpincStructureFour.tendstoNear_selfDualReading`: convergence of the readings.
-/

open Module Set Filter Bundle
open SmoothConvergence (TendstoNear tendstoNear_const)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Two-forms on four-space are finite dimensional. -/
theorem finiteDimensional_twoForms : FiniteDimensional ℝ (E4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  have := FloerAnalysis.SmoothAscoli.finiteDimensional_cmm (E := E4) (F := ℝ) 2
  FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E4) (F := ℝ)
      (ι := Fin 2)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)

/-- In every chart the coefficients of two-forms in its frame are obtained from their components
by a linear map that is smooth in the point. -/
theorem exists_selfDualCoeff_change (c : M) :
    ∃ Φ : E4 → (E4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E4,
      ContDiffOn ℝ ∞ Φ (extChartAt (𝓡 4) c).target ∧
      ∀ β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ, ∀ y ∈ (extChartAt (𝓡 4) c).target,
        Φ y (formInChartB (𝓡 4) c β y) =
          selfDualCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm y))
            (β ((extChartAt (𝓡 4) c).symm y), 0) := by
  have := finiteDimensional_twoForms
  let K₀ : (E4 [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] FormCoeff.Coeff 4 :=
    { toFun := fun w => FormCoeff.formCoeff (Pi.single 2 w)
      map_add' := fun w w' => by ext S; simp [FormCoeff.formCoeff, Pi.single_add]
      map_smul' := fun r w => by ext S; simp [FormCoeff.formCoeff, Pi.single_smul] }
  refine ⟨fun y => FormCoeff.selfDualProj ∘L FormCoeff.pull (positiveFrameInChart g o c y) ∘L
      LinearMap.toContinuousLinearMap K₀,
    contDiffOn_const.clm_comp ((FormCoeff.contDiff_pull.comp_contDiffOn
      (contDiffOn_positiveFrameInChart c)).clm_comp contDiffOn_const), fun β y hy => ?_⟩
  set x := (extChartAt (𝓡 4) c).symm y with hx
  show FormCoeff.selfDualProj (FormCoeff.pull (positiveFrameInChart g o c y)
      (FormCoeff.formCoeff (Pi.single 2 (formInChartB (𝓡 4) c β y)))) =
    FormCoeff.selfDualProj (pointCoeff (positiveFrameMap g o c x)
      (singleDegree 2 (β x) + singleDegree 0 (zeroFormOf 0)))
  rw [map_zero, map_zero, add_zero, ← FormCoeff.formCoeff_comp, pointCoeff_apply]
  refine congrArg _ (congrArg _ (funext fun q => ?_))
  rcases eq_or_ne q 2 with rfl | hq
  · simp only [singleDegree, LinearMap.coe_single, Pi.single_eq_same]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, formInChart_apply]
    rw [positiveFrameMap_eq ((extChartAt (𝓡 4) c).map_target hy), hx,
      (extChartAt (𝓡 4) c).right_inv hy]
    rfl
  · simp only [singleDegree, LinearMap.coe_single, Pi.single_eq_of_ne hq]
    rfl

end

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- **Self-dual forms that converge in the smooth topology have readings in the frames that
converge with all derivatives.** -/
theorem tendstoNear_selfDualReading (S : SpincStructureFour g o) (c : S.Cover) {α : Type*}
    {l : Filter α} {F : α → SelfDualForms g o} {η : SelfDualForms g o} (h : Tendsto F l (𝓝 η))
    {y : E4} (hy : y ∈ (extChartAt (𝓡 4) c).target) :
    TendstoNear l
      (fun a => S.selfDualCharts.reading c fun x => ((F a).form x.base, (0 : ℝ)))
      (S.selfDualCharts.reading c fun x => (η.form x.base, (0 : ℝ))) y := by
  have := finiteDimensional_twoForms
  obtain ⟨Φ, hΦ, hval⟩ := exists_selfDualCoeff_change g o c.base
  set U := (extChartAt (𝓡 4) c.base).target
  have hU : IsOpen U := isOpen_extChartAt_target c.base
  have hyU : y ∈ U := Refined.extChartAt_target_subset c hy
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hyU)
  have hform : TendstoNear l (fun a => formInChartB (𝓡 4) c.base (F a).form)
      (formInChartB (𝓡 4) c.base η.form) y :=
    Configuration.tendstoNear_of_tendstoUniformlyOn hU Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hrU) (fun a => (F a).isSmooth c.base)
      (η.isSmooth c.base)
      (fun j => (SelfDualForms.tendsto_nhds_iff.1 h c.base j _ (isCompact_closedBall y r)
        hrU).mono Metric.ball_subset_closedBall) (Metric.mem_ball_self hr)
  refine (((tendstoNear_const hU hyU hΦ).prodMk hform).comp isOpen_univ
    isBoundedBilinearMap_apply.contDiff.contDiffOn (mem_univ _)).congr
      ((isOpen_extChartAt_target c).mem_nhds hy)
      (Eventually.of_forall fun a z hz =>
        (hval (F a).form z (Refined.extChartAt_target_subset c hz)).symm)
      fun z hz => (hval η.form z (Refined.extChartAt_target_subset c hz)).symm

end SpincStructureFour

end Manifold
