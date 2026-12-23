/-
Square-integrable functions on a finite set with a finite measure in which every point has
positive mass.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Square-integrable functions on a finite set of points of positive mass

On a finite set in which every subset is measurable, with a finite measure for which every
point has positive mass, a class of square-integrable functions is a function.

## Main results

* `MeasureTheory.ae_iff_forall_of_singleton_ne_zero`: what holds almost everywhere holds
  everywhere.
* `MeasureTheory.lpFiniteEquiv μ hμ`: the square-integrable classes are linearly the complex
  functions.
* `MeasureTheory.inner_lp_finite`: the inner product is the sum of the products of the values,
  weighted by the masses of the points.
-/

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- When every point has positive mass, what holds almost everywhere holds everywhere. -/
theorem ae_iff_forall_of_singleton_ne_zero (hμ : ∀ a, μ {a} ≠ 0) {p : α → Prop} :
    (∀ᵐ a ∂μ, p a) ↔ ∀ a, p a := by
  refine ⟨fun h a => ?_, fun h => Filter.Eventually.of_forall h⟩
  by_contra ha
  exact hμ a (measure_mono_null (Set.singleton_subset_iff.2 ha) h)

variable [DiscreteMeasurableSpace α] [Finite α] [IsFiniteMeasure μ]

/-- On a finite set with a finite measure for which every point has positive mass, a class of
square-integrable functions is a function: the square-integrable classes are linearly the
complex functions on the set. -/
def lpFiniteEquiv (μ : Measure α) [IsFiniteMeasure μ] (hμ : ∀ a, μ {a} ≠ 0) :
    Lp ℂ 2 μ ≃ₗ[ℂ] (α → ℂ) where
  toFun φ := φ
  invFun f := (MemLp.of_discrete : MemLp f 2 μ).toLp f
  map_add' φ ψ := funext ((ae_iff_forall_of_singleton_ne_zero hμ).1 (Lp.coeFn_add φ ψ))
  map_smul' c φ := funext ((ae_iff_forall_of_singleton_ne_zero hμ).1 (Lp.coeFn_smul c φ))
  left_inv φ := Lp.toLp_coeFn φ _
  right_inv _ := funext ((ae_iff_forall_of_singleton_ne_zero hμ).1 (MemLp.coeFn_toLp _))

/-- The function of a class of square-integrable functions. -/
theorem lpFiniteEquiv_apply (hμ : ∀ a, μ {a} ≠ 0) (φ : Lp ℂ 2 μ) : lpFiniteEquiv μ hμ φ = φ :=
  rfl

/-- The inner product of two square-integrable classes on a finite set is the sum of the
products of their values, the first conjugated, weighted by the masses of the points. -/
theorem inner_lp_finite [Fintype α] (ψ φ : Lp ℂ 2 μ) :
    ⟪ψ, φ⟫_ℂ = ∑ a, μ.real {a} * (conj (ψ a) * φ a) := by
  rw [L2.inner_def, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, Complex.real_smul, mul_comm (φ a)]

end MeasureTheory
