/-
The two sides of a sum, and a radius that grows from zero.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The data of the families of curves at a wall

The two families of curves at a wall are the two sides of a sum of spaces, which are open.  The
radius of the second one is Mathlib's function `expNegInvGlue`, which is `e^{-1/x}` for positive `x`
and zero otherwise.
-/

open Set

namespace AdditionalLemmas.Wall

/-- The left side of a sum, and the right one. -/
def side {α β : Type*} (i : Bool) : Set (α ⊕ β) :=
  if i then range Sum.inr else range Sum.inl

@[simp]
theorem side_true {α β : Type*} : (side true : Set (α ⊕ β)) = range Sum.inr := rfl

theorem isOpen_side {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (i : Bool) :
    IsOpen (side i : Set (α ⊕ β)) := by
  cases i
  exacts [isOpen_range_inl, isOpen_range_inr]

theorem expNegInvGlue_eq {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-1 / x) := by
  rw [expNegInvGlue, if_neg hx.not_ge, neg_div, one_div]

/-- The function `e^{-1/x}` grows from zero. -/
theorem expNegInvGlue_grows : ContinuousOn expNegInvGlue (Ici 0) ∧
    StrictMonoOn expNegInvGlue (Ici 0) ∧ expNegInvGlue 0 = 0 := by
  refine ⟨(expNegInvGlue.contDiff (n := 0)).continuous.continuousOn, fun x hx y _ hxy => ?_,
    expNegInvGlue.zero_of_nonpos le_rfl⟩
  have hy : 0 < y := (mem_Ici.1 hx).trans_lt hxy
  rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
  · exact (expNegInvGlue.zero_of_nonpos le_rfl).trans_lt (expNegInvGlue.pos_of_pos hy)
  · rw [expNegInvGlue_eq hx, expNegInvGlue_eq hy, Real.exp_lt_exp, neg_div, neg_div,
      neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt hx hxy

end AdditionalLemmas.Wall
