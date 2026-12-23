/-
The wedge product with a multiple of a one-form.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# The wedge product is homogeneous in the one-form

For a real number `c`, a one-form `α` and a form `β`, the form `(c α) ∧ β` is `c (α ∧ β)`.

## Main results

* `Manifold.wedgeOne_smul_left`: real multiples of the one-form come out of the wedge product.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {V₁ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] {k : ℕ}

/-- The wedge product with a one-form commutes with real multiples of the one-form. -/
theorem wedgeOne_smul_left (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (c : ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOne I B (c • α) β = c • wedgeOne I B α β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [wedgeOne_apply]
  show _ = c • wedgeOne I B α β x v
  rw [wedgeOne_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm c]
  congr 1
  show B (c • α x ![v i]) _ = c • B (α x ![v i]) _
  rw [map_smul]
  rfl

end Manifold
