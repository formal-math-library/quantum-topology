/-
One-forms on vector fields.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.Divergence.ChartField

/-!
# The value of a one-form on a vector field

The function `x ↦ η x (X x)` of a one-form `η` and a vector field `X`, read in charts; it is smooth
if both are.

## Main results

* `Manifold.formInChartB_chartVectorField`: the one-form and the field may be read in the chart.
* `Manifold.IsSmoothForm.contMDiff_apply_vectorField`: a smooth one-form on a smooth vector field is
  a smooth function.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- A one-form on a vector field, read in a chart, is the form read in the chart on the field read
in the chart. -/
theorem formInChartB_chartVectorField (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V)
    (X : (x : M) → TangentSpace I x) (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ η z ![chartVectorField X x₀ z] =
      η ((extChartAt I x₀).symm z) ![X ((extChartAt I x₀).symm z)] := by
  set p := (extChartAt I x₀).symm z with hp
  have hx : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  rw [formInChart_apply, ← tangentCoordChange_apply_eq_chartVectorField X x₀ hz, ← hp]
  refine congrArg (η p) (funext fun i => ?_)
  fin_cases i
  simp only [Matrix.cons_val_fin_one, Fin.zero_eta]
  have key : ∀ w : E, tangentCoordChange I x₀ p p (tangentCoordChange I p x₀ p w) = w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hx⟩, mem_extChartAt_source p⟩,
      tangentCoordChange_self (mem_extChartAt_source p)]
  exact key _

/-- A smooth one-form on a smooth vector field is a smooth function. -/
theorem IsSmoothForm.contMDiff_apply_vectorField
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V} (hη : IsSmoothForm I η)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M)) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x => η x ![X x] := by
  intro x
  have hT : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    (isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)
  have hF : ContDiffAt ℝ ∞ (formInChartB I x η) (extChartAt I x x) := (hη x).contDiffAt hT
  have hW : ContDiffAt ℝ ∞ (chartVectorField X x) (extChartAt I x x) :=
    (contDiffOn_chartVectorField hX x).contDiffAt hT
  have hL : ContDiffAt ℝ ∞ (fun z : E => (ContinuousAlternatingMap.ofSubsingleton ℝ E V
      (0 : Fin 1)).symm (formInChartB I x η z)) (extChartAt I x x) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V) (0 : Fin 1)).symm.toContinuousLinearEquiv
      |>.contDiff.contDiffAt.comp (extChartAt I x x) hF
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞
      (fun z => formInChartB I x η z ![chartVectorField X x z]) (extChartAt I x x) := by
    refine ((hL.clm_apply hW).congr_of_eventuallyEq ?_).contMDiffAt
    filter_upwards with z
    exact congrArg (formInChartB I x η z) (funext fun i => by fin_cases i; rfl)
  refine (h.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  rw [Function.comp_apply, formInChartB_chartVectorField η X x ((extChartAt I x).map_source hy),
    (extChartAt I x).left_inv hy]

end Manifold

