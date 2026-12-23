/-
Criteria for a differential form to be continuous in charts.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.DifferentialForm

/-!
# Forms which are continuous in charts

The results on `Manifold.integral` are stated for forms which are continuous in charts
(`Manifold.ContinuousInCharts`).  This file gives two ways to check this condition:

* `Manifold.IsSmoothForm.continuousInCharts`: smooth forms are continuous in charts;
* `Manifold.continuousInCharts_of_frame`: a form of top degree whose value on a continuous frame
  is a continuous function is continuous in charts.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth differential form is continuous in charts. -/
theorem IsSmoothForm.continuousInCharts {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : IsSmoothForm I α) :
    ContinuousInCharts I α := by
  intro c v
  have h1 : ContinuousOn (fun x => formInChartB I c α (extChartAt I c x))
      (extChartAt I c).source :=
    (hα c).continuousOn.comp (continuousOn_extChartAt (I := I) c) (extChartAt I c).mapsTo
  have h2 : ContinuousOn (fun x => formInChartB I c α (extChartAt I c x) v)
      (extChartAt I c).source :=
    (continuous_eval_const v).comp_continuousOn h1
  refine h2.congr fun x hx => ?_
  show _ = formInChartB I c α (extChartAt I c x) v
  unfold formInChartB
  rw [(extChartAt I c).left_inv hx]
  rfl

/-- A continuous vector field, read in the preferred chart at `c`, is continuous on the domain of
that chart. -/
theorem continuousOn_tangentCoordChange_of_continuous {V : ∀ x : M, TangentSpace I x}
    (hV : Continuous fun x : M => (⟨x, V x⟩ : TangentBundle I M)) (c : M) :
    ContinuousOn (fun x : M => (tangentCoordChange I x c x (V x) : E))
      (extChartAt I c).source := by
  intro x₁ hx₁
  rw [extChartAt_source] at hx₁
  set e := trivializationAt E (TangentSpace I) c with he
  have hmem : (⟨x₁, V x₁⟩ : TangentBundle I M) ∈ e.source := by
    rw [e.mem_source]
    exact hx₁
  have h0 : ContinuousAt e (⟨x₁, V x₁⟩ : TangentBundle I M) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hmem)
  have h1 : ContinuousAt (fun x : M => e (⟨x, V x⟩ : TangentBundle I M)) x₁ :=
    ContinuousAt.comp (f := fun x : M => (⟨x, V x⟩ : TangentBundle I M)) (g := e) h0
      hV.continuousAt
  exact (continuous_snd.continuousAt.comp h1).continuousWithinAt

/-- **Frame criterion.**  Let `X` be a continuous frame of the manifold `M`: a basis `X x` of
every tangent space whose vectors are continuous vector fields.  A differential form `α` of top
degree is continuous in charts as soon as its value `α x (X x)` on the frame is a continuous
function of `x`. -/
theorem continuousInCharts_of_frame {n : ℕ} (X : ∀ x : M, Basis (Fin n) ℝ (TangentSpace I x))
    (hX : ∀ i, Continuous fun x : M => (⟨x, X x i⟩ : TangentBundle I M))
    {α : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hα : Continuous fun x => α x (X x)) : ContinuousInCharts I α := by
  intro c v
  -- a fixed basis of the model space: the frame at `c`
  let b₀ : Basis (Fin n) ℝ E := X c
  -- the frame read in the chart at `c`
  have hY : ContinuousOn (fun x : M => fun i => (tangentCoordChange I x c x (X x i) : E))
      (extChartAt I c).source :=
    continuousOn_pi.2 fun i => continuousOn_tangentCoordChange_of_continuous I (hX i) c
  have hdet : ContinuousOn
      (fun x : M => b₀.det fun i => (tangentCoordChange I x c x (X x i) : E))
      (extChartAt I c).source :=
    (continuous_basis_det b₀).comp_continuousOn hY
  have key : ∀ x ∈ (extChartAt I c).source,
      α x (fun i => tangentCoordChange I c x x (v i)) =
        (b₀.det v / b₀.det fun i => (tangentCoordChange I x c x (X x i) : E)) • α x (X x) ∧
        (b₀.det fun i => (tangentCoordChange I x c x (X x i) : E)) ≠ 0 := by
    intro x hx
    have hx' : x ∈ (chartAt H c).source := by rwa [extChartAt_source] at hx
    set T : TangentSpace I x ≃ₗ[ℝ] TangentSpace I c := tangentCoordChangeEquiv (I := I) hx'
    let Y : Basis (Fin n) ℝ E := (X x).map T
    have hYapp : (fun i => (tangentCoordChange I x c x (X x i) : E)) = ⇑Y := by
      funext i
      rfl
    have h1 : α x (fun i => tangentCoordChange I c x x (v i)) =
        (X x).det (fun i => tangentCoordChange I c x x (v i)) • α x (X x) :=
      alternatingMap_eq_det_smul (X x) (α x).toAlternatingMap _
    have h2 : (X x).det (fun i => tangentCoordChange I c x x (v i)) = Y.det v :=
      ((X x).det_map T v).symm
    have h3 : b₀.det v = Y.det v * b₀.det Y := alternatingMap_eq_det_smul Y b₀.det v
    have h4 : b₀.det Y ≠ 0 := (b₀.isUnit_det Y).ne_zero
    rw [hYapp]
    refine ⟨?_, h4⟩
    rw [h1, h2, h3, mul_div_cancel_right₀ _ h4]
  have hcont : ContinuousOn (fun x : M =>
      (b₀.det v / b₀.det fun i => (tangentCoordChange I x c x (X x i) : E)) • α x (X x))
      (extChartAt I c).source :=
    (continuousOn_const.div hdet fun x hx => (key x hx).2).smul hα.continuousOn
  exact hcont.congr fun x hx => (key x hx).1

end Manifold
