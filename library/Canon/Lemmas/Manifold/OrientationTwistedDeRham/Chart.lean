/-
The twisted exterior derivative of forms with values in the orientation lines of a vector bundle:
independence of the linear chart, smoothness, and vanishing of its square.
-/
import Canon.Manifold.OrientationTwistedDeRham

/-!
# The twisted exterior derivative in a linear chart

A form `σ` with values in the orientation lines of the fibres of `V` gives a real form in each
linear chart of `V`.  The real forms in two linear charts differ, near each point of the
overlap, by a constant sign.  Hence the twisted exterior derivative of `σ`, which is defined by
the linear chart around each point, is computed by every linear chart; it is smooth when `σ`
is, and applying it twice to a smooth form gives zero.
-/

open Module Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] {k n n' : ℕ}
  {e : Trivialization (Fin n → ℝ) (π F V)} {e' : Trivialization (Fin n' → ℝ) (π F V)}

/-- At a point of the overlap of two linear charts, the real form in the second chart is the
real form in the first chart times the sign of the determinant of the change of frame. -/
theorem orientationFormInChart_eq_sign_smul (he : IsLinearChart F V e)
    (he' : IsLinearChart F V e') {x : M} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    orientationFormInChart I he' σ x =
      Real.sign ((he.frameAt hx).det (he'.frameAt hx')) • orientationFormInChart I he σ x := by
  rw [orientationFormInChart_of_mem I he' σ hx', orientationFormInChart_of_mem I he σ hx]
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact orientationLine.apply_eq (σ x v) (he.frameAt hx) (he'.frameAt hx')

/-- Near a point of the overlap of two linear charts, the real form in the second chart is the
real form in the first chart times the transition sign at the point. -/
theorem orientationFormInChart_eventually_eq_smul (he : IsLinearChart F V e)
    (he' : IsLinearChart F V e') {x : M} (hx : x ∈ e.baseSet ∩ e'.baseSet)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    ∀ᶠ y in 𝓝 x, orientationFormInChart I he' σ y =
      (he.transitionSign he' x • orientationFormInChart I he σ) y := by
  have hopen : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
  filter_upwards [hopen.mem_nhds hx, he.eventually_transitionSign_eq he' hx] with y hy hy'
  rw [Pi.smul_apply, ← hy', he.transitionSign_of_mem he' hy.1 hy.2]
  exact orientationFormInChart_eq_sign_smul I he he' hy.1 hy.2 σ

variable [IsManifold I ∞ M]

/-- The exterior derivatives of the real forms in two linear charts differ, at a point of the
overlap, by the transition sign. -/
theorem extDeriv_orientationFormInChart_eq_smul (he : IsLinearChart F V e)
    (he' : IsLinearChart F V e') {x : M} (hx : x ∈ e.baseSet ∩ e'.baseSet)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    extDeriv I (orientationFormInChart I he' σ) x =
      he.transitionSign he' x • extDeriv I (orientationFormInChart I he σ) x := by
  rw [extDeriv_congr_of_eventuallyEq (orientationFormInChart_eventually_eq_smul I he he' hx σ),
    extDeriv_smul]
  rfl

/-- A form with values in the orientation lines that is smooth in one linear chart around a
point is smooth in every other linear chart around that point. -/
theorem contDiffWithinAt_formInChart_orientationFormInChart (he : IsLinearChart F V e)
    (he' : IsLinearChart F V e') {x : M} (hx : x ∈ e.baseSet ∩ e'.baseSet)
    {σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)}
    (h : ContDiffWithinAt ℝ ∞ (formInChartB I x (orientationFormInChart I he σ)) (range I)
      (extChartAt I x x)) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x (orientationFormInChart I he' σ)) (range I)
      (extChartAt I x x) := by
  have hev : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)),
      orientationFormInChart I he' σ y =
        (he.transitionSign he' x • orientationFormInChart I he σ) y := by
    rw [extChartAt_to_inv]
    exact orientationFormInChart_eventually_eq_smul I he he' hx σ
  have heq := formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x) hev
  rw [formInChart_smul] at heq
  have h' : ContDiffWithinAt ℝ ∞ (fun z => he.transitionSign he' x •
      formInChartB I x (orientationFormInChart I he σ) z) (range I) (extChartAt I x x) :=
    h.const_smul _
  exact h'.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))

end Chart

section VectorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] {k n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}

/-- The twisted exterior derivative is computed by every linear chart: its real form in a
linear chart is, over the base set, the exterior derivative of the real form in that chart. -/
theorem orientationFormInChart_orientationExtDeriv (he : IsLinearChart F V e)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) {x : M}
    (hx : x ∈ e.baseSet) :
    orientationFormInChart I he (orientationExtDeriv I F V σ) x =
      extDeriv I (orientationFormInChart I he σ) x := by
  have hx₀ := mem_baseSet_trivializationAt F V x
  rw [orientationFormInChart_of_mem I he _ hx, extDeriv_orientationFormInChart_eq_smul I
    (isLinearChart_transFiberHomeomorph (trivializationAt F V x)) he ⟨hx₀, hx⟩ σ,
    IsLinearChart.transitionSign_of_mem _ he hx₀ hx]
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact orientationLine.ofValue_apply _ _ _

variable {F V} in
/-- The twisted exterior derivative of a smooth form is smooth. -/
theorem IsSmoothOrientationForm.orientationExtDeriv
    {σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)}
    (hσ : IsSmoothOrientationForm I F σ) :
    IsSmoothOrientationForm I F (orientationExtDeriv I F V σ) := by
  intro n e he x hx
  have hev : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)),
      orientationFormInChart I he (Manifold.orientationExtDeriv I F V σ) y =
        extDeriv I (orientationFormInChart I he σ) y := by
    rw [extChartAt_to_inv]
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact orientationFormInChart_orientationExtDeriv I F V he σ hy
  have heq := formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x) hev
  exact (contDiffWithinAt_formInChart_extDeriv e.open_baseSet (fun y hy => hσ n e he y hy)
    hx).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))

variable {F V} in
/-- The twisted exterior derivative of the twisted exterior derivative of a smooth form is
zero. -/
theorem orientationExtDeriv_orientationExtDeriv
    {σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)}
    (hσ : IsSmoothOrientationForm I F σ) :
    orientationExtDeriv I F V (orientationExtDeriv I F V σ) = 0 := by
  funext x
  have hx₀ := mem_baseSet_trivializationAt F V x
  have he := isLinearChart_transFiberHomeomorph (trivializationAt F V x)
  have hopen : IsOpen (trivializationAt F V x).baseSet := (trivializationAt F V x).open_baseSet
  have hev : ∀ᶠ y in 𝓝 x, orientationFormInChart I he (orientationExtDeriv I F V σ) y =
      extDeriv I (orientationFormInChart I he σ) y := by
    filter_upwards [hopen.mem_nhds hx₀] with y hy
    exact orientationFormInChart_orientationExtDeriv I F V he σ hy
  have h0 : extDeriv I (orientationFormInChart I he (orientationExtDeriv I F V σ)) x = 0 := by
    rw [extDeriv_congr_of_eventuallyEq hev]
    exact extDeriv_extDeriv_apply hopen (fun y hy => hσ _ _ he y hy) hx₀
  show ((orientationLine.evalCLE (he.frameAt hx₀)).symm :
    ℝ →L[ℝ] orientationLine (V x)).compContinuousAlternatingMap
      (extDeriv I (orientationFormInChart I he (orientationExtDeriv I F V σ)) x) = 0
  rw [h0]
  exact map_zero (ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ _ ℝ _ _)

end VectorBundle

end Manifold
