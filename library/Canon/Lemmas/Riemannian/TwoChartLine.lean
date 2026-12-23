/-
The flat line with the two charts `x ↦ x` and `x ↦ -x`.
-/
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Riemannian.Volume
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The flat line with two charts

An example of a manifold whose atlas has two charts with the same domain, for statements on
measures glued from charts.

* `Riemannian.TwoChartLine`: the line with the charts `x ↦ x` and `x ↦ -x`.
* `Riemannian.TwoChartLine.metric`: its flat metric, of density `1` in both charts.
-/

open scoped Manifold ContDiff
open Bundle Set

noncomputable section

namespace Riemannian

/-- The line as a manifold with the two charts `x ↦ x` and `x ↦ -x`. -/
def TwoChartLine : Type := EuclideanSpace ℝ (Fin 1)

namespace TwoChartLine

instance : TopologicalSpace TwoChartLine :=
  inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 1)))

/-- The chart `x ↦ x`. -/
def idChart : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1)) :=
  (Homeomorph.refl (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorph

/-- The chart `x ↦ -x`. -/
def negChart : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1)) :=
  (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorph

instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) TwoChartLine where
  atlas := {idChart, negChart}
  chartAt _ := idChart
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := Or.inl rfl

/-- The two charts differ. -/
theorem idChart_ne_negChart : idChart ≠ negChart := fun h => by
  have h1 := congrArg
    (fun e : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1)) =>
      e (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0) h
  have h2 : (1 : ℝ) = -1 := by
    refine (Eq.trans ?_ h1).trans ?_
    · show (1 : ℝ) = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      simp
    · show -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1
      simp
  norm_num at h2

/-- Both charts are defined everywhere and change into each other by linear isometries. -/
theorem exists_change {e e' : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 1)) TwoChartLine)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin 1)) TwoChartLine) :
    ∃ L : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1),
      (e' ∘ e.symm : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = L := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact ⟨LinearIsometryEquiv.refl ℝ _, rfl⟩
  · exact ⟨LinearIsometryEquiv.neg ℝ, rfl⟩
  · exact ⟨LinearIsometryEquiv.neg ℝ, rfl⟩
  · exact ⟨LinearIsometryEquiv.refl ℝ _, funext fun z => neg_neg z⟩

instance : IsManifold (𝓡 1) ∞ TwoChartLine :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨L, hL⟩ := exists_change he he'
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, range_id, inter_univ, preimage_id_eq, id_eq]
    exact L.contDiff.contDiffOn.congr fun z _ => congrFun hL z

/-- The form `dx²` is the same in both charts. -/
theorem isLocalMetric : LocalModels.IsLocalMetric
    fun _ : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1)) =>
      fun _ : EuclideanSpace ℝ (Fin 1) =>
        (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) where
  contDiffOn _ _ := contDiffOn_const
  symm _ _ _ _ u v := real_inner_comm v u
  pos _ _ _ _ u hu := real_inner_self_pos.2 hu
  compat e he e' he' x _ _ u v := by
    obtain ⟨L, hL⟩ := exists_change he he'
    rw [hL, show fderiv ℝ (L : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (e x) =
      L.toContinuousLinearEquiv from L.toContinuousLinearEquiv.fderiv]
    exact (L.inner_map_map u v).symm

/-- The flat metric of the line with two charts. -/
def metric : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun x : TwoChartLine => TangentSpace (𝓡 1) x) :=
  LocalModels.metric isLocalMetric

/-- The density of the flat metric is `1` in both charts. -/
theorem chartVolumeDensity_eq_one
    {e : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 1)) TwoChartLine) (y : EuclideanSpace ℝ (Fin 1)) :
    chartVolumeDensity metric e y = 1 := by
  have hy : y ∈ e.target := by rcases he with rfl | rfl <;> exact mem_univ _
  have hm : (Matrix.of fun i j : Fin 1 => AdmitsCompleteMetricWithCurvatureIn.chartMetric
      metric.inner e y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
    ext i j
    rw [Matrix.of_apply, metric, isLocalMetric.chartMetric_metric he hy, innerSL_apply_apply,
      Matrix.one_apply, Subsingleton.elim i j, if_pos rfl, EuclideanSpace.inner_single_left]
    simp
  rw [chartVolumeDensity, hm, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]

end TwoChartLine

end Riemannian
