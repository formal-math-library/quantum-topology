/-
A smooth two-form on two smooth vector fields is a smooth function.
-/
import Canon.Lemmas.Manifold.OneFormBracket
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Two-forms on vector fields

On a manifold without boundary the value of a smooth two-form on two smooth vector fields is
smooth: read in a chart it is the form of the chart on the fields of the chart.

## Main results

* `Manifold.IsSmoothForm.contMDiff_apply_vectorFields`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth two-form on two smooth vector fields is a smooth function. -/
theorem IsSmoothForm.contMDiff_apply_vectorFields
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V} (hη : IsSmoothForm I η)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M))
    (hY : ContMDiff I I.tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle I M)) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x => η x ![X x, Y x] := by
  intro x
  have hT : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    (isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)
  have hF : ContDiffAt ℝ ∞ (formInChartB I x η) (extChartAt I x x) := (hη x).contDiffAt hT
  have h₁ : ContDiffAt ℝ ∞ (chartVectorField X x) (extChartAt I x x) :=
    (contDiffOn_chartVectorField hX x).contDiffAt hT
  have h₂ : ContDiffAt ℝ ∞ (chartVectorField Y x) (extChartAt I x x) :=
    (contDiffOn_chartVectorField hY x).contDiffAt hT
  let C : (E [⋀^Fin 2]→L[ℝ] V) →L[ℝ] (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] V) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  have hC₀ : ContDiff ℝ ∞ C :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] V)
      (F := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] V) C
  have hC : ContDiffAt ℝ ∞ (fun z : E => C (formInChartB I x η z) (chartVectorField X x z))
      (extChartAt I x x) :=
    (hC₀.contDiffAt.comp (extChartAt I x x) hF).clm_apply h₁
  have hL : ContDiffAt ℝ ∞ (fun z : E => (ContinuousAlternatingMap.ofSubsingleton ℝ E V
      (0 : Fin 1)).symm (C (formInChartB I x η z) (chartVectorField X x z)))
      (extChartAt I x x) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V)
      (0 : Fin 1)).symm.toContinuousLinearEquiv |>.contDiff.contDiffAt.comp (extChartAt I x x) hC
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞
      (fun z => formInChartB I x η z ![chartVectorField X x z, chartVectorField Y x z])
      (extChartAt I x x) := by
    refine ((hL.clm_apply h₂).congr_of_eventuallyEq ?_).contMDiffAt
    filter_upwards with z
    exact congrArg (formInChartB I x η z) (funext fun i => by fin_cases i <;> rfl)
  refine (h.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  have hy' := (extChartAt I x).map_source hy
  have key : ∀ (Z : (x : M) → TangentSpace I x),
      tangentCoordChange I x y y (chartVectorField Z x (extChartAt I x y)) = Z y := fun Z => by
    have hp : (extChartAt I x).symm (extChartAt I x y) = y := (extChartAt I x).left_inv hy
    have hc : ∀ w : E, tangentCoordChange I x y y (tangentCoordChange I y x y w) = w := fun w => by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
        tangentCoordChange_self (mem_extChartAt_source y)]
    rw [← tangentCoordChange_apply_eq_chartVectorField Z x hy', hp]
    exact hc _
  rw [Function.comp_apply, formInChart_apply, (extChartAt I x).left_inv hy]
  exact congrArg (η y) (funext fun i => by
    fin_cases i
    · exact (key X).symm
    · exact (key Y).symm)

end Manifold
