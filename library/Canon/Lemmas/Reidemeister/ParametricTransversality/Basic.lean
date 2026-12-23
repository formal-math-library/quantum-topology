/-
Definitions and first lemmas: parametric transversality, zero-dimensional case.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Parametric transversality, zero-dimensional case: definitions and first lemmas
-/

open MeasureTheory Set Filter Topology Module

namespace ParamTransversality

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A continuous linear endomorphism of a finite-dimensional space that is not injective has
determinant zero. -/
theorem det_eq_zero_of_not_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) (hT : ¬ Function.Injective T) : T.det = 0 := by
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro h
  exact hT (LinearMap.ker_eq_bot.1 h)

/-- The set of degenerate zeros of the family `g`: zeros at which the partial derivative in the
direction of `X` is not injective. -/
def degenerateZeros (g : P × X → Y) (Ω : Set (P × X)) : Set (P × X) :=
  {z | z ∈ Ω ∧ g z = 0 ∧ ¬ Function.Injective (fderiv ℝ g z ∘L ContinuousLinearMap.inr ℝ P X)}

end ParamTransversality
