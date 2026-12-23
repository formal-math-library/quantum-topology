/-
Forms given by their readings in a chart.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Forms given in a chart

A family of alternating maps on the model space gives, on the domain of a chart, the form with
that reading.  It is smooth where the family is, and its exterior derivative is given by the
exterior derivative within the range of the model.

* `Manifold.LocalCohomology.contDiffWithinAt_chartForm`
* `Manifold.LocalCohomology.extDeriv_chartForm`
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}

variable (I) in
/-- The form which reads `θ` in the chart at `c`, on the domain of this chart. -/
def chartForm (c : M) (θ : E → E [⋀^Fin q]→L[ℝ] ℝ) (x : M) :
    TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ :=
  show E [⋀^Fin q]→L[ℝ] ℝ from
    (θ (extChartAt I c x)).compContinuousLinearMap (tangentCoordChange I x c x)

variable (I) in
/-- A family of alternating maps on the model, as a form on the model. -/
def modelForm (θ : E → E [⋀^Fin q]→L[ℝ] ℝ) (h : H) : TangentSpace I h [⋀^Fin q]→L[ℝ] ℝ :=
  θ (I h)

/-- The reading of `chartForm I c θ` in the chart at `c` is `θ`. -/
theorem formInChartB_chartForm (c : M) (θ : E → E [⋀^Fin q]→L[ℝ] ℝ) {z : E}
    (hz : z ∈ (extChartAt I c).target) : formInChartB I c (chartForm I c θ) z = θ z := by
  set e := extChartAt I c
  have hs : e.symm z ∈ e.source := e.map_target hz
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (formInChart_apply c (chartForm I c θ) z v).trans ?_
  show θ (e (e.symm z)) _ = θ z v
  rw [e.right_inv hz]
  refine congrArg (θ z) (funext fun i => ?_)
  show tangentCoordChange I (e.symm z) c (e.symm z)
    (tangentCoordChange I c (e.symm z) (e.symm z) (v i)) = v i
  rw [tangentCoordChange_comp (I := I) ⟨⟨hs, mem_extChartAt_source (I := I) _⟩, hs⟩,
    tangentCoordChange_self (I := I) hs]

/-- A form is the one given by its reading in a chart, on the domain of the chart. -/
theorem chartForm_formInChartB (c : M) (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) {x : M}
    (hx : x ∈ (extChartAt I c).source) : chartForm I c (formInChartB I c η) x = η x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (formInChart_apply (I := I) c η (extChartAt I c x) _).trans ?_
  rw [(extChartAt I c).left_inv hx]
  refine congrArg (η x) (funext fun i => ?_)
  show tangentCoordChange I c x x (tangentCoordChange I x c x (v i)) = v i
  exact (tangentCoordChange_comp (I := I) ⟨⟨mem_extChartAt_source (I := I) x, hx⟩,
    mem_extChartAt_source (I := I) x⟩).trans
      (tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) x))

/-- Near the points of the domain of a chart the chart is smooth. -/
theorem eventually_contMDiffAt_chartAt {c x : M} (hx : x ∈ (extChartAt I c).source) :
    ∀ᶠ x' in 𝓝 x, ContMDiffAt I I ∞ (chartAt H c) x' := by
  rw [extChartAt_source] at hx
  filter_upwards [(chartAt H c).open_source.mem_nhds hx] with x' hx'
  exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hx'

/-- Near the points of the domain of a chart, `chartForm` is a pullback from the model. -/
theorem eventually_chartForm_eq_pullback {c x : M} (θ : E → E [⋀^Fin q]→L[ℝ] ℝ)
    (hx : x ∈ (extChartAt I c).source) :
    ∀ᶠ y in 𝓝 x, chartForm I c θ y = pullback I I (chartAt H c) (modelForm I θ) y := by
  filter_upwards [(isOpen_extChartAt_source (I := I) c).mem_nhds hx] with y hy
  have hd : mfderiv I I (chartAt H c) y = tangentCoordChange I y c y := by
    rw [((eventually_contMDiffAt_chartAt hy).self_of_nhds.mdifferentiableAt (by simp)).mfderiv,
      tangentCoordChange_def]
    simp only [writtenInExtChartAt, chartAt_self_eq, extChartAt, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_trans, ModelWithCorners.toPartialEquiv_coe,
      OpenPartialHomeomorph.toFun_eq_coe]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine Eq.trans ?_ (pullback_apply (I := I) (I' := I) (chartAt H c) _ y v).symm
  rw [hd]
  rfl

/-- A family on the model, seen as a form on the model, reads as itself. -/
theorem eqOn_formInChartB_modelSpace (θ : E → E [⋀^Fin q]→L[ℝ] ℝ) (h : H) :
    EqOn (formInChartB I h (modelForm I θ)) θ (range I) := by
  rintro _ ⟨h', rfl⟩
  rw [formInChart_modelSpace]
  show θ (I (I.symm (I h'))) = θ (I h')
  rw [I.left_inv]

/-- The form given by a smooth family is smooth. -/
theorem contDiffWithinAt_chartForm {c x : M} {θ : E → E [⋀^Fin q]→L[ℝ] ℝ}
    (hx : x ∈ (extChartAt I c).source)
    (hθ : ContDiffWithinAt ℝ ∞ θ (range I) (extChartAt I c x)) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x (chartForm I c θ)) (range I)
      (extChartAt I x x) := by
  have heq := formInChart_eventuallyEq_of_eventuallyEq
    (η := chartForm I c θ) x (mem_extChartAt_target x)
    (by rw [extChartAt_to_inv]; exact eventually_chartForm_eq_pullback θ hx)
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
    (heq.self_of_nhdsWithin (mem_range_self _))
  refine contDiffWithinAt_formInChart_pullback (eventually_contMDiffAt_chartAt hx) ?_
  rw [show extChartAt I (chartAt H c x) (chartAt H c x) = extChartAt I c x by
    simp [chartAt_self_eq]]
  exact hθ.congr (eqOn_formInChartB_modelSpace θ _) (eqOn_formInChartB_modelSpace θ _
    (mem_range_self _))

/-- The exterior derivative of the form given by a family is given by that of the family. -/
theorem extDeriv_chartForm {c x : M} {θ : E → E [⋀^Fin q]→L[ℝ] ℝ}
    (hx : x ∈ (extChartAt I c).source)
    (hθ : ContDiffWithinAt ℝ ∞ θ (range I) (extChartAt I c x)) :
    Manifold.extDeriv I (chartForm I c θ) x =
      chartForm I c (extDerivWithin θ (range I)) x := by
  rw [extDeriv_congr_of_eventuallyEq (eventually_chartForm_eq_pullback θ hx),
    extDeriv_pullback_apply (eventually_contMDiffAt_chartAt hx) (by
      rw [show extChartAt I (chartAt H c x) (chartAt H c x) = extChartAt I c x by
        simp [chartAt_self_eq]]
      exact (hθ.congr (eqOn_formInChartB_modelSpace θ _) (eqOn_formInChartB_modelSpace θ _
        (mem_range_self _))).differentiableWithinAt (by simp))]
  refine Eq.trans ?_ (eventually_chartForm_eq_pullback (extDerivWithin θ (range I))
    hx).self_of_nhds.symm
  congr 1
  funext h
  rw [extDeriv_modelSpace]
  refine extDerivWithin_congr' ?_ (mem_range_self h)
  rintro _ ⟨h', rfl⟩
  show θ (I (I.symm (I h'))) = θ (I h')
  rw [I.left_inv]

end Manifold.LocalCohomology
