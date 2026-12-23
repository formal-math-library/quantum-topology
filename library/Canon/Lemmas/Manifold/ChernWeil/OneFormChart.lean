/-
One-forms through their values on the fields of a chart.
-/
import Canon.Lemmas.Manifold.ChernWeil.ChartField
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz

/-!
# One-forms on the fields of a chart

A one-form is smooth at a point if its values on the fields with constant coordinates in the chart
are, and these values give its exterior derivative.

## Main results

* `ChernWeil.contDiffWithinAt_formInChart_of_chartField`: smoothness.
* `ChernWeil.extDeriv_apply_chartField`: the exterior derivative.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] G} {x : M}

/-- A one-form read in a chart has its values on the fields of the chart. -/
theorem formInChartB_apply_one (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] G) (x : M) (z v : E) :
    Manifold.formInChartB I x η z ![v] =
      η ((extChartAt I x).symm z) ![chartField I x v ((extChartAt I x).symm z)] := by
  rw [Manifold.formInChart_apply]
  congr 1
  funext i
  fin_cases i
  rfl

/-- **A one-form is smooth** at a point if its values on the fields of the chart are. -/
theorem contDiffWithinAt_formInChart_of_chartField [FiniteDimensional ℝ E]
    (h : ∀ v : E, ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => η y ![chartField I x v y]) x) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x η) (range I) (extChartAt I x x) := by
  let e := finBasis ℝ E
  let T (k : Fin (finrank ℝ E)) : G →L[ℝ] E [⋀^Fin 1]→L[ℝ] G :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := G)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.smulRightL ℝ E G (e.coord k).toContinuousLinearMap)
  have h1 : Manifold.formInChartB I x η = fun z => ∑ k, T k
      (η ((extChartAt I x).symm z) ![chartField I x (e k) ((extChartAt I x).symm z)]) := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    let L : E →L[ℝ] G := (ContinuousAlternatingMap.ofSubsingleton ℝ E G (0 : Fin 1)).symm
      (Manifold.formInChartB I x η z)
    have hL (w : E) : L w = Manifold.formInChartB I x η z ![w] :=
      congrArg (Manifold.formInChartB I x η z) (funext fun i => by fin_cases i; rfl)
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, ← hL]
    conv_lhs => rw [← e.sum_repr (v 0), map_sum]
    rw [ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hL, formInChartB_apply_one]
    rfl
  rw [h1]
  refine ContDiffWithinAt.sum fun k _ => (T k).contDiff.comp_contDiffWithinAt ?_
  have h2 := (contMDiffAt_iff.1 (h (e k))).2
  exact h2

/-- The derivative of the value of a one-form on a field of the chart. -/
theorem mvfderiv_apply_chartField
    (h : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x))
    (v : E) (u : TangentSpace I x) : mvfderiv I (fun y => η y ![chartField I x v y]) x u =
      fderivWithin ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x) u ![v] := by
  let L := ContinuousAlternatingMap.apply ℝ E G ![v]
  let D : E →L[ℝ] G :=
    L.comp (fderivWithin ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x))
  have h1 : HasFDerivWithinAt (fun z => L (Manifold.formInChartB I x η z)) D (range I)
      (extChartAt I x x) := L.hasFDerivAt.comp_hasFDerivWithinAt _ h.hasFDerivWithinAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, G) (fun y => η y ![chartField I x v y]) x D := by
    refine ⟨?_, h1.congr_of_eventuallyEq (.of_forall fun z => ?_) ?_⟩
    · have h3 : ContinuousAt (fun y => L (Manifold.formInChartB I x η (extChartAt I x y))) x :=
        (h1.continuousWithinAt.tendsto).comp (tendsto_nhdsWithin_iff.2
          ⟨continuousAt_extChartAt x, .of_forall fun y => mem_range_self _⟩)
      refine h3.congr ?_
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      refine (formInChartB_apply_one η x _ v).trans ?_
      rw [(extChartAt I x).left_inv hy]
    · exact (formInChartB_apply_one η x z v).symm
    · exact (formInChartB_apply_one η x _ v).symm
  exact congrArg (fun T => T u) h2.mfderiv

/-- **The exterior derivative of a one-form** through its values on the fields of the chart. -/
theorem extDeriv_apply_chartField
    (h : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x))
    (u v : E) : Manifold.extDeriv I η x ![(u : TangentSpace I x), v] =
      mvfderiv I (fun y => η y ![chartField I x v y]) x u -
        mvfderiv I (fun y => η y ![chartField I x u y]) x v :=
  (Manifold.extDerivWithin_apply_pair _ _ _ _ _).trans (congrArg₂ (· - ·)
    (mvfderiv_apply_chartField h v u).symm (mvfderiv_apply_chartField h u v).symm)

end ChernWeil

end
