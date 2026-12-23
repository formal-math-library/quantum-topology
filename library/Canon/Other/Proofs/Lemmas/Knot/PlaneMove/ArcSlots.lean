import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Levels for the arcs of a move

The arcs of a move in a disc are lifted one above the other, each with monotone height, and moved
straight to their new places, which stay in the disc as it is convex.
-/

noncomputable section

open Set

namespace Canon

/-- A closed round disc is convex. -/
lemma convex_roundDisc (c : ℝ × ℝ) (r : ℝ) : Convex ℝ (roundDisc c r) := by
  intro x hx y hy a b ha hb hab
  simp only [roundDisc, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  obtain rfl : a = 1 - b := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2 - y.2))]

/-- A closed round disc is compact. -/
lemma isCompact_roundDisc (c : ℝ × ℝ) (r : ℝ) : IsCompact (roundDisc c r) := by
  refine (isCompact_Icc (a := (c.1 - |r|, c.2 - |r|)) (b := (c.1 + |r|, c.2 + |r|))).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
  simp only [roundDisc, Set.mem_ofPred_eq] at hx
  have h₁ := abs_le.1 (sq_le_sq.1 (show (x.1 - c.1) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (x.2 - c.2)]))
  have h₂ := abs_le.1 (sq_le_sq.1 (show (x.2 - c.2) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (x.1 - c.1)]))
  exact ⟨⟨by linarith [h₁.1], by linarith [h₂.1]⟩, by linarith [h₁.2], by linarith [h₂.2]⟩

/-- An open round disc is open. -/
lemma isOpen_openRoundDisc (c : ℝ × ℝ) (r : ℝ) : IsOpen (openRoundDisc c r) :=
  isOpen_lt (by fun_prop) continuous_const

namespace DiagramArc

variable {n k : ℕ} {α β : DiagramArc n} {a b : Fin k}

/-- The height along the `a`-th arc of a move: decreasing if `desc`, and below those of the
arcs before it. -/
def slotHeight (α : DiagramArc n) (a : Fin k) (desc : Bool) (t : ℝ) : ℝ :=
  -3 * (a : ℕ) + (if desc then -1 else 1) * (t - α.start)

lemma slotHeight_lt (hab : a < b) {d d' : Bool} {s t : ℝ} (hs : s ∈ Icc α.start α.finish)
    (ht : t ∈ Icc β.start β.finish) : β.slotHeight b d' t < α.slotHeight a d s := by
  have h : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab
  have := α.finish_lt
  have := β.finish_lt
  cases d <;> cases d' <;> simp only [slotHeight, Bool.false_eq_true, if_false, if_true] <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

lemma hasDerivAt_slotHeight (α : DiagramArc n) (a : Fin k) (d : Bool) (t : ℝ) :
    HasDerivAt (α.slotHeight a d) (if d then -1 else 1) t :=
  ((((hasDerivAt_id t).sub_const α.start).const_mul _).const_add _).congr_deriv (mul_one _)

end DiagramArc

end Canon
