/-
Functions of class `Lᵖ` which vanish on a set.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Functions which vanish on a set

The functions of class `Lᵖ` which vanish on a set are the kernel of an operator.  Those of class
`L²` are orthogonal to the functions which vanish off this set.

## Main results

* `MeasureTheory.LpToLpRestrictCLM_eq_zero_iff`: the kernel.
* `MeasureTheory.L2.ae_eq_zero_of_forall_inner_eq_zero`: the orthogonal complement.
-/

open scoped ENNReal RealInnerProductSpace
open Set

namespace MeasureTheory

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] {s : Set X}
  (hs : MeasurableSet s)
include hs

/-- **The functions which vanish on a set** are the kernel of the restriction. -/
theorem LpToLpRestrictCLM_eq_zero_iff [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp V p μ) :
    LpToLpRestrictCLM X V ℝ μ p s f = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → f x = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero, ← ae_restrict_iff' hs]
  exact ⟨(LpToLpRestrictCLM_coeFn ℝ s f).symm.trans, (LpToLpRestrictCLM_coeFn ℝ s f).trans⟩

/-- **Functions which are orthogonal** to those which vanish off a set are zero on this set. -/
theorem L2.ae_eq_zero_of_forall_inner_eq_zero [InnerProductSpace ℝ V] {f : Lp V 2 μ}
    (h : ∀ g : Lp V 2 μ, (∀ᵐ x ∂μ, x ∉ s → g x = 0) → ⟪f, g⟫ = 0) : ∀ᵐ x ∂μ, x ∈ s → f x = 0 := by
  set g := ((Lp.memLp f).indicator hs).toLp
  have h1 : g =ᵐ[μ] s.indicator f := ((Lp.memLp f).indicator hs).coeFn_toLp
  have h2 : ⟪g, g⟫ = ⟪f, g⟫ := by
    rw [inner_def, inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1] with x hx
    by_cases hxs : x ∈ s
    · rw [hx, indicator_of_mem hxs]
    · rw [hx, indicator_of_notMem hxs, inner_zero_right, inner_zero_right]
  have h3 : g = 0 := inner_self_eq_zero.1 (h2.trans (h g (h1.mono fun x hx hxs =>
    hx.trans (indicator_of_notMem hxs f))))
  filter_upwards [h1, Lp.eq_zero_iff_ae_eq_zero.1 h3] with x hx hx' hxs
  rw [← indicator_of_mem hxs f, ← hx, hx', Pi.zero_apply]

end MeasureTheory
