/-
Linearity of the basic operations on vector-valued differential forms on a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Linearity of the operations on differential forms

Differential forms on a manifold `M` with values in a normed space `V` are dependent functions
`η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V` (see `Canon.Manifold.DifferentialForm`).  This
file proves that the exterior derivative and the wedge product with a one-form are linear on
smooth forms.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- A smooth form, read in the chart at a point, is differentiable at the coordinates of that
point within the range of the model with corners. -/
theorem IsSmoothForm.differentiableWithinAt {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (x : M) :
    DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x) := by
  have h1 : ContDiffWithinAt ℝ ∞ (formInChartB I x η) (extChartAt I x).target (extChartAt I x x) :=
    h x _ (mem_extChartAt_target x)
  have h2 : DifferentiableWithinAt ℝ (formInChartB I x η) (extChartAt I x).target
      (extChartAt I x x) := h1.differentiableWithinAt (by simp)
  exact h2.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)

/-- The exterior derivative is additive on smooth forms. -/
theorem extDeriv_add {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h₁ : IsSmoothForm I η₁) (h₂ : IsSmoothForm I η₂) :
    extDeriv I (η₁ + η₂) = extDeriv I η₁ + extDeriv I η₂ := by
  funext x
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  change extDerivWithin (formInChartB I x (η₁ + η₂)) (range I) (extChartAt I x x) =
    extDerivWithin (formInChartB I x η₁) (range I) (extChartAt I x x) +
      extDerivWithin (formInChartB I x η₂) (range I) (extChartAt I x x)
  rw [formInChart_add]
  exact extDerivWithin_add hu (h₁.differentiableWithinAt x) (h₂.differentiableWithinAt x)

/-- The exterior derivative commutes with multiplication by a real number. -/
theorem extDeriv_smul (c : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    extDeriv I (c • η) = c • extDeriv I η := by
  funext x
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  change extDerivWithin (formInChartB I x (c • η)) (range I) (extChartAt I x x) =
    c • extDerivWithin (formInChartB I x η) (range I) (extChartAt I x x)
  rw [formInChart_smul]
  exact extDerivWithin_smul c _ hu

/-- The wedge product with a one-form, at a point, is additive in the second form. -/
theorem wedgeOneAt_add_right (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b₁ b₂ : E [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOneAt B a (b₁ + b₂) = wedgeOneAt B a b₁ + wedgeOneAt B a b₂ := by
  ext v
  simp [wedgeOneAt_apply, Finset.sum_add_distrib]

/-- The wedge product with a one-form, at a point, commutes with real multiples of the second
form. -/
theorem wedgeOneAt_smul_right (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁) (c : ℝ)
    (b : E [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOneAt B a (c • b) = c • wedgeOneAt B a b := by
  ext v
  simp [wedgeOneAt_apply, Finset.smul_sum, smul_comm c]

omit [IsManifold I ∞ M] in
/-- The wedge product with a one-form is additive in the second form. -/
theorem wedgeOne_add_right (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β₁ β₂ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOne I B α (β₁ + β₂) = wedgeOne I B α β₁ + wedgeOne I B α β₂ := by
  funext x
  exact wedgeOneAt_add_right B _ _ _

omit [IsManifold I ∞ M] in
/-- The wedge product with a one-form commutes with real multiples of the second form. -/
theorem wedgeOne_smul_right (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁) (c : ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOne I B α (c • β) = c • wedgeOne I B α β := by
  funext x
  exact wedgeOneAt_smul_right B _ c _

omit [IsManifold I ∞ M] in
/-- The wedge product of the zero one-form with any form vanishes. -/
theorem wedgeOne_zero_left (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOne I B (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁) β = 0 := by
  funext x
  ext v
  rw [wedgeOne_apply]
  simp

end Manifold
