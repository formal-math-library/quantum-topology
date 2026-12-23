/-
Multiplication of square integrable functions by bounded fields of linear maps.
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Multiplication by a bounded field

An essentially bounded field of continuous linear maps acts on square integrable functions by
pointwise application.  No finiteness of the measure is assumed.

## Main definition

* `MeasureTheory.fieldMulL`: the operator.
-/

open scoped ENNReal

noncomputable section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pointwise application of an essentially bounded field of linear maps, on `L²`. -/
def fieldMulL (A : X → V →L[ℝ] W) (hA : MemLp A ∞ μ) : Lp V 2 μ →L[ℝ] Lp W 2 μ :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL μ ∞ 2 2 (hA.toLp A)

variable {μ}

/-- It acts pointwise. -/
theorem coeFn_fieldMulL {A : X → V →L[ℝ] W} (hA : MemLp A ∞ μ) (u : Lp V 2 μ) :
    fieldMulL μ A hA u =ᵐ[μ] fun x => A x (u x) := by
  filter_upwards [(ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder (r := 2) (hA.toLp A) u,
    hA.coeFn_toLp] with x hx hx'
  rw [fieldMulL, ContinuousLinearMap.holderL_apply_apply, hx, hx']
  rfl

/-- A bound of the field where the function does not vanish bounds the image. -/
theorem norm_fieldMulL_apply_le {A : X → V →L[ℝ] W} (hA : MemLp A ∞ μ) (u : Lp V 2 μ) {C : ℝ}
    (h : ∀ᵐ x ∂μ, u x ≠ 0 → ‖A x‖ ≤ C) : ‖fieldMulL μ A hA u‖ ≤ C * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_fieldMulL hA u, h] with x hx hC
  rw [hx]
  by_cases h0 : u x = 0
  · simp [h0]
  · exact (A x).le_of_opNorm_le (hC h0) _

end MeasureTheory
