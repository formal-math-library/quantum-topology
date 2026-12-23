/-
Square-integrable functions on a finite set with the counting measure.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count

/-!
# Square-integrable functions on a finite set with the counting measure

On a finite set in which every subset is measurable, with the counting measure, a class of
square-integrable functions is a function.

## Main results

* `MeasureTheory.lpCountEquiv α`: the square-integrable classes are linearly the complex
  functions on `α`.
* `MeasureTheory.inner_lp_count`: the inner product is the sum of the products of the values.
-/

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Finite α]

/-- On a finite set with the counting measure, a class of square-integrable functions is a
function: the square-integrable classes are linearly the complex functions on the set. -/
def lpCountEquiv (α : Type*) [MeasurableSpace α] [DiscreteMeasurableSpace α] [Finite α] :
    Lp ℂ 2 (Measure.count : Measure α) ≃ₗ[ℂ] (α → ℂ) where
  toFun φ := φ
  invFun f := (MemLp.of_discrete : MemLp f 2 Measure.count).toLp f
  map_add' φ ψ := funext (Measure.ae_count_iff.1 (Lp.coeFn_add φ ψ))
  map_smul' c φ := funext (Measure.ae_count_iff.1 (Lp.coeFn_smul c φ))
  left_inv φ := Lp.toLp_coeFn φ _
  right_inv _ := funext (Measure.ae_count_iff.1 (MemLp.coeFn_toLp _))

/-- The function of a class of square-integrable functions on a finite set. -/
theorem lpCountEquiv_apply (φ : Lp ℂ 2 (Measure.count : Measure α)) : lpCountEquiv α φ = φ :=
  rfl

/-- The inner product of two square-integrable classes on a finite set with the counting
measure is the sum of the products of their values, the first conjugated. -/
theorem inner_lp_count [Fintype α] (ψ φ : Lp ℂ 2 (Measure.count : Measure α)) :
    ⟪ψ, φ⟫_ℂ = ∑ a, conj (ψ a) * φ a := by
  rw [L2.inner_def, integral_count]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, mul_comm]

end MeasureTheory
