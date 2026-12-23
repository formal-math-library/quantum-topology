import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Collapse

/-!
# The exchange of a pair of neighbouring points

The transposition of the two points of a pair keeps the clusters of the pair and reverses the
velocity with which the pair opens.
-/

noncomputable section

namespace Canon.NilpotentODE

variable {n : ℕ} (i : Fin n)

/-- The exchange of the two strands of the pair. -/
abbrev pairSwap : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.castSucc i.succ

/-- The exchange keeps the clusters. -/
theorem predAbove_pairSwap (a : Fin (n + 1)) :
    i.predAbove (pairSwap i a) = i.predAbove a := by
  rcases eq_or_ne a i.castSucc with rfl | h₁
  · rw [Equiv.swap_apply_left, predAbove_castSucc_pair, predAbove_succ_pair]
  rcases eq_or_ne a i.succ with rfl | h₂
  · rw [Equiv.swap_apply_right, predAbove_castSucc_pair, predAbove_succ_pair]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The exchange turns the velocity of the pair round. -/
theorem splitDir_pairSwap (a : Fin (n + 1)) : splitDir i (pairSwap i a) = -splitDir i a := by
  rcases eq_or_ne a i.castSucc with rfl | h₁
  · rw [Equiv.swap_apply_left, splitDir_castSucc, splitDir_succ, neg_neg]
  rcases eq_or_ne a i.succ with rfl | h₂
  · rw [Equiv.swap_apply_right, splitDir_castSucc, splitDir_succ]
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂, splitDir, h₁, h₂]

end Canon.NilpotentODE
