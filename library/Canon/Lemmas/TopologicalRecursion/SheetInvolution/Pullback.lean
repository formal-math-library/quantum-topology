/-
The pull-back of one-forms on a Riemann surface along a holomorphic map.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.LogCurve.OtherKernels
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Basic

/-!
# Pull-backs of one-forms

The forms of the topological recursion are given by their coefficients in the preferred charts.
This file is about their pull-backs along holomorphic maps.

## Main definition

* `TopologicalRecursion.pullForm`: the pull-back.

## Main results

* `TopologicalRecursion.formAlong_comp_map`: the form along the image of a path.
* `TopologicalRecursion.ActsAsNeg.pullForm_eq_neg`: holomorphic forms under an involution that acts
  as `-1` on them.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {κ : X → X} {φ : X → ℂ} {p : X}

/-- The map `κ` in the charts at `p` and at its image. -/
def inCharts (κ : X → X) (p : X) : ℂ → ℂ :=
  extChartAt 𝓘(ℂ) (κ p) ∘ κ ∘ (extChartAt 𝓘(ℂ) p).symm

/-- The pull-back of the one-form `φ` along the map `κ`. -/
def pullForm (κ : X → X) (φ : X → ℂ) (p : X) : ℂ :=
  φ (κ p) * deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p)

theorem inCharts_self : inCharts κ p (extChartAt 𝓘(ℂ) p p) = extChartAt 𝓘(ℂ) (κ p) (κ p) := by
  rw [inCharts, Function.comp_apply, Function.comp_apply, extChartAt_to_inv]

/-- In charts a holomorphic map is holomorphic. -/
theorem analyticAt_inCharts (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) (p : X) :
    AnalyticAt ℂ (inCharts κ p) (extChartAt 𝓘(ℂ) p p) := by
  have h := (contMDiffAt_iff.1 (hκ p)).2
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h
  exact h.analyticAt

/-- Near a point a map comes from its form in charts. -/
theorem eventually_symm_inCharts (hκ : Continuous κ) (p : X) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) p p), (extChartAt 𝓘(ℂ) (κ p)).symm (inCharts κ p z) =
      κ ((extChartAt 𝓘(ℂ) p).symm z) := by
  have h := (hκ.continuousAt.comp (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) p)).eventually
    ((isOpen_extChartAt_source (I := 𝓘(ℂ)) (κ p)).mem_nhds (by
      rw [Function.comp_apply, extChartAt_to_inv]
      exact mem_extChartAt_source (κ p)))
  filter_upwards [h] with z hz using (extChartAt 𝓘(ℂ) (κ p)).left_inv hz

/-- The velocity of the image of a path. -/
theorem velocity_comp_map (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) {c : ℝ → X} {t : ℝ} (hc : ContinuousAt c t)
    (hd : DifferentiableAt ℝ (extChartAt 𝓘(ℂ) (c t) ∘ c) t) :
    velocity (κ ∘ c) t = deriv (inCharts κ (c t)) (extChartAt 𝓘(ℂ) (c t) (c t)) * velocity c t := by
  have h : extChartAt 𝓘(ℂ) ((κ ∘ c) t) ∘ κ ∘ c =ᶠ[𝓝 t]
      inCharts κ (c t) ∘ extChartAt 𝓘(ℂ) (c t) ∘ c := by
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (c t))] with s hs
    exact congrArg (fun q => extChartAt 𝓘(ℂ) (κ (c t)) (κ q))
      ((extChartAt 𝓘(ℂ) (c t)).left_inv hs).symm
  rw [velocity, h.deriv_eq]
  exact ((analyticAt_inCharts hκ (c t)).differentiableAt.hasDerivAt.comp t hd.hasDerivAt).deriv

/-- A form along the image of a path is its pull-back along the path. -/
theorem formAlong_comp_map (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) (φ : X → ℂ) {c : ℝ → X} {t : ℝ}
    (hc : ContinuousAt c t) (hd : DifferentiableAt ℝ (extChartAt 𝓘(ℂ) (c t) ∘ c) t) :
    formAlong φ (κ ∘ c) t = formAlong (pullForm κ φ) c t := by
  rw [formAlong, velocity_comp_map hκ hc hd, formAlong, pullForm, Function.comp_apply, mul_assoc]

/-- The derivatives of an involution at a point and at its image. -/
theorem deriv_inCharts_mul (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) (h2 : Function.Involutive κ) (p : X) :
    deriv (inCharts κ (κ p)) (extChartAt 𝓘(ℂ) (κ p) (κ p)) *
      deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p) = 1 := by
  have h1 := (analyticAt_inCharts hκ (κ p)).differentiableAt.hasDerivAt
  rw [← inCharts_self] at h1 ⊢
  have h3 := h1.comp _ (analyticAt_inCharts hκ p).differentiableAt.hasDerivAt
  refine h3.unique ((hasDerivAt_id _).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_symm_inCharts hκ.continuous p,
    extChartAt_target_mem_nhds (I := 𝓘(ℂ)) p] with z hz hz'
  rw [Function.comp_apply, inCharts, Function.comp_apply, Function.comp_apply, hz, h2, h2, id,
    (extChartAt 𝓘(ℂ) p).right_inv hz']

variable [RiemannSurface X]

/-- The coefficient of a pull-back in a chart. -/
theorem eventually_chartCoeff_pullForm (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) (φ : X → ℂ) (p : X) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) p p), chartCoeff (pullForm κ φ) p z =
      chartCoeff φ (κ p) (inCharts κ p z) * deriv (inCharts κ p) z := by
  have h0 : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) p p), inCharts κ p z ∈ (extChartAt 𝓘(ℂ) (κ p)).target :=
    (analyticAt_inCharts hκ p).continuousAt.eventually
      (inCharts_self (κ := κ) ▸ extChartAt_target_mem_nhds (I := 𝓘(ℂ)) (κ p))
  filter_upwards [(eventually_symm_inCharts hκ.continuous p).eventually_nhds, h0,
    extChartAt_target_mem_nhds (I := 𝓘(ℂ)) p, (analyticAt_inCharts hκ p).eventually_analyticAt]
    with z h1 h2 h3 h4
  set q := (extChartAt 𝓘(ℂ) p).symm z with hq
  have h5 := h1.self_of_nhds
  have h6 : (extChartAt 𝓘(ℂ) (κ p)).symm (inCharts κ p z) ∈ (extChartAt 𝓘(ℂ) (κ q)).source :=
    h5.symm ▸ mem_extChartAt_source (κ q)
  have h7 := (analyticAt_transition h2 h6).differentiableAt.hasDerivAt.comp z
    h4.differentiableAt.hasDerivAt
  have h8 := (analyticAt_inCharts hκ q).differentiableAt.hasDerivAt.comp z
    (analyticAt_transition h3 (mem_extChartAt_source q)).differentiableAt.hasDerivAt
  have h9 : (extChartAt 𝓘(ℂ) (κ q) ∘ (extChartAt 𝓘(ℂ) (κ p)).symm) ∘ inCharts κ p =ᶠ[𝓝 z]
      inCharts κ q ∘ extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm := by
    filter_upwards [h1, eventually_transition h3 (mem_extChartAt_source q)] with w hw hw'
    rw [Function.comp_apply, Function.comp_apply, hw, inCharts, Function.comp_apply,
      Function.comp_apply, Function.comp_apply, Function.comp_apply, hw']
  rw [chartCoeff, chartCoeff, h5, mul_assoc (φ _), h7.unique (h8.congr_of_eventuallyEq h9)]
  exact mul_assoc _ _ _

/-- The pull-back is holomorphic where the form is holomorphic at the image. -/
theorem analyticAt_chartCoeff_pullForm (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ)
    (hφ : AnalyticAt ℂ (chartCoeff φ (κ p)) (extChartAt 𝓘(ℂ) (κ p) (κ p))) :
    AnalyticAt ℂ (chartCoeff (pullForm κ φ) p) (extChartAt 𝓘(ℂ) p p) := by
  have h := analyticAt_inCharts hκ p
  rw [← inCharts_self] at hφ
  exact ((hφ.comp h).mul h.deriv).congr
    ((eventually_chartCoeff_pullForm hκ φ p).mono fun z hz => hz.symm)

/-- The pull-back of a holomorphic form is holomorphic. -/
theorem isHolomorphicForm_pullForm (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) (hφ : IsHolomorphicForm φ) :
    IsHolomorphicForm (pullForm κ φ) := fun p => analyticAt_chartCoeff_pullForm hκ (hφ (κ p))

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ}

/-- An involution that acts as `-1` on the periods of the holomorphic forms does so on the forms. -/
theorem ActsAsNeg.pullForm_eq_neg (h : ActsAsNeg η κ) (hη : IsPeriodData A B η τ)
    (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) (i : Fin g) : pullForm κ (η i) = -η i := by
  have h1 : ∀ k, integralAlong (pullForm κ (η i)) (A k) = -integralAlong (η i) (A k) := fun k => by
    have hc := (hη.isMarking.contMDiff k).1
    refine Eq.trans ?_ (h i (A k) hc)
    exact intervalIntegral.integral_congr fun t _ => (formAlong_comp_map hκ (η i)
      hc.continuous.continuousAt ((FurtherTheory.RiemannRelations.contDiffAt_chart hc
        t).differentiableAt one_ne_zero)).symm
  rw [FurtherTheory.Marking.eq_sum_integralAlong hη
    (isHolomorphicForm_pullForm hκ (hη.holomorphic i))]
  simp [h1, hη.periodA]

end TopologicalRecursion

end
