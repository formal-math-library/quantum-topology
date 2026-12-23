/-
One more bead at the beginning of a half-edge.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Diagram

/-!
# One more vertex at the beginning of a half-edge

For a half-edge `h₀` of a graph the numbers `incr n h₀` have one more new vertex at `h₀`, the
first one met from `h₀`; the others follow in their order.

## Main results

* `SkeinStructure.LoopExpansion.Beads.attachFun_shiftHalf`: the graph for `n` sits in the graph
  for `incr n h₀`, the half-edge `h₀` becoming slot `1` of the new vertex.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace SkeinStructure.LoopExpansion.Beads

variable {V L : Type*} [DecidableEq V] [DecidableEq L] (n : HalfEdge V L → ℕ) (h₀ : HalfEdge V L)

/-- The numbers `n` with one more at `h₀`. -/
def incr (h : HalfEdge V L) : ℕ := n h + if h = h₀ then 1 else 0

/-- The numbers `incr n h₀` are `n` updated at `h₀`. -/
theorem incr_eq_update : incr n h₀ = Function.update n h₀ (n h₀ + 1) := by
  funext h
  by_cases hh : h = h₀ <;> simp [incr, hh]

/-- One leg more at the chosen half-edge. -/
theorem incr_self : incr n h₀ h₀ = n h₀ + 1 := by simp [incr]

/-- A half-edge with a leg still has one. -/
theorem incr_pos {h : HalfEdge V L} (hn : 0 < n h) : 0 < incr n h₀ h :=
  Nat.add_pos_left hn _

/-- The other half-edges keep their numbers of legs. -/
theorem incr_of_ne {h : HalfEdge V L} (hh : h ≠ h₀) : incr n h₀ h = n h := by simp [incr, hh]

/-- The place of an old new vertex, moved by one at `h₀`. -/
def shiftBead : Bead n → Bead (incr n h₀)
  | ⟨h, i⟩ => ⟨h, ⟨i.1 + (if h = h₀ then 1 else 0), by
      have := i.2
      unfold incr
      split_ifs <;> omega⟩⟩

/-- The new first vertex of `h₀`. -/
def newBead : Bead (incr n h₀) :=
  ⟨h₀, ⟨0, by rw [incr_self]; exact Nat.succ_pos _⟩⟩

/-- The new vertices are the first one of `h₀` and the old ones. -/
theorem bijective_elim_shiftBead :
    Function.Bijective (fun o : Option (Bead n) => o.elim (newBead n h₀) (shiftBead n h₀)) := by
  constructor
  · rintro (_ | ⟨h, i⟩) (_ | ⟨h', i'⟩) hb
    · rfl
    all_goals simp only [Option.elim_some, Option.elim_none, shiftBead, newBead] at hb
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj hb
      have := Fin.val_eq_of_eq (eq_of_heq h2)
      simp at this
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj hb
      have := Fin.val_eq_of_eq (eq_of_heq h2)
      simp at this
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj hb
      have := Fin.val_eq_of_eq (eq_of_heq h2)
      rw [Fin.ext (show i.1 = i'.1 by simpa using this)]
  · rintro ⟨h, i⟩
    by_cases hh : h = h₀
    · subst hh
      by_cases hi : i.1 = 0
      · exact ⟨none, congrArg (Sigma.mk h) (Fin.ext hi.symm)⟩
      · have hlt : i.1 - 1 < n h := by
          have := lt_of_lt_of_eq i.2 (incr_self n h)
          omega
        refine ⟨some ⟨h, ⟨i.1 - 1, hlt⟩⟩, congrArg (Sigma.mk h) (Fin.ext ?_)⟩
        simp only [if_true]
        omega
    · refine ⟨some ⟨h, ⟨i.1, lt_of_lt_of_eq i.2 (incr_of_ne n h₀ hh)⟩⟩,
        congrArg (Sigma.mk h) (Fin.ext ?_)⟩
      simp [hh]

/-- The correspondence of the new vertices. -/
def shiftEquiv : Option (Bead n) ≃ Bead (incr n h₀) :=
  Equiv.ofBijective _ (bijective_elim_shiftBead n h₀)

/-- An old half-edge in the graph with one more vertex at `h₀`. -/
def shiftOld (h : HalfEdge V L) : BeadedHalfEdge (incr n h₀) :=
  if h = h₀ then Sum.inl (Sum.inr (newBead n h₀), 1) else oldHalf _ h

/-- The half-edges of the graph for `n` in the graph with one more vertex at `h₀`. -/
def shiftHalf : BeadedHalfEdge n → BeadedHalfEdge (incr n h₀)
  | Sum.inl (Sum.inl v, j) => shiftOld n h₀ (Sum.inl (v, j))
  | Sum.inl (Sum.inr b, j) => Sum.inl (Sum.inr (shiftBead n h₀ b), j)
  | Sum.inr (Sum.inl l) => shiftOld n h₀ (Sum.inr l)
  | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr (shiftBead n h₀ b))

/-- Old half-edges go to their places. -/
theorem shiftHalf_oldHalf (h : HalfEdge V L) :
    shiftHalf n h₀ (oldHalf n h) = shiftOld n h₀ h := by
  rcases h with ⟨v, i⟩ | l <;> rfl

omit [DecidableEq V] [DecidableEq L] in
/-- A new vertex is named by its half-edge and number. -/
theorem bead_mk_congr {m : HalfEdge V L → ℕ} {h : HalfEdge V L} {i j : Fin (m h)}
    (hij : i.1 = j.1) :
    (⟨h, i⟩ : Bead m) = ⟨h, j⟩ :=
  congrArg (Sigma.mk h) (Fin.ext hij)

variable (G : Diagram V L)

/-- What lies beyond the vertices of a half-edge moves accordingly. -/
theorem beyond_shiftHalf (h : HalfEdge V L) :
    shiftHalf n h₀ (beyond G n h) = beyond G (incr n h₀) h := by
  by_cases hp : 0 < n (G.pair h)
  · rw [beyond, beyond, dif_pos hp, dif_pos (incr_pos n h₀ hp)]
    simp only [shiftHalf, shiftBead]
    exact congrArg (fun b => Sum.inl (Sum.inr b, 1))
      (bead_mk_congr (show n (G.pair h) - 1 + _ = n (G.pair h) + _ - 1 by split_ifs <;> omega))
  · rw [beyond, beyond, dif_neg hp, shiftHalf_oldHalf, shiftOld]
    by_cases hh : G.pair h = h₀
    · rw [if_pos hh, dif_pos (by rw [incr, if_pos hh]; exact Nat.succ_pos _)]
      subst hh
      exact congrArg (fun b => Sum.inl (Sum.inr b, 1))
        (bead_mk_congr (show 0 = n (G.pair h) + _ - 1 by rw [if_pos rfl]; omega))
    · rw [if_neg hh, dif_neg (by rwa [incr_of_ne n h₀ hh])]

/-- On the old half-edges the two graphs correspond. -/
theorem attachFun_shiftOld (h : HalfEdge V L) :
    attachFun G (incr n h₀) (shiftOld n h₀ h) = shiftHalf n h₀ (enter G n h) := by
  by_cases hh : h = h₀
  · subst hh
    rw [shiftOld, if_pos rfl, enter]
    by_cases hn : 0 < n h
    · rw [dif_pos hn]
      have h1 : (0 : ℕ) + 1 < incr n h h := by rw [incr_self]; omega
      simp only [attachFun, newBead, shiftHalf, shiftBead, Fin.reduceEq, if_false, if_true]
      exact dif_pos h1
    · rw [dif_neg hn]
      have h1 : ¬(0 : ℕ) + 1 < incr n h h := by rw [incr_self]; omega
      simp only [attachFun, newBead, Fin.reduceEq, if_false, if_true]
      exact (dif_neg h1).trans (beyond_shiftHalf n h G h).symm
  · rw [shiftOld, if_neg hh, attachFun_oldHalf, enter, enter]
    by_cases hn : 0 < n h
    · rw [dif_pos hn, dif_pos (by rwa [incr_of_ne n h₀ hh])]
      simp only [shiftHalf, shiftBead]
      exact congrArg (fun b => Sum.inl (Sum.inr b, 2))
        (bead_mk_congr (show 0 = 0 + _ by rw [if_neg hh]))
    · rw [dif_neg hn, dif_neg (by rwa [incr_of_ne n h₀ hh])]
      exact (beyond_shiftHalf n h₀ G h).symm

/-- The graph for `n` sits in the graph with one more vertex at `h₀`. -/
theorem attachFun_shiftHalf (x : BeadedHalfEdge n) :
    attachFun G (incr n h₀) (shiftHalf n h₀ x) = shiftHalf n h₀ (attachFun G n x) := by
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | b
  · exact attachFun_shiftOld n h₀ G (Sum.inl (v, j))
  · fin_cases j
    · rfl
    · simp only [shiftHalf, shiftBead, attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        if_false, if_true]
      by_cases hi : i.1 + 1 < n h
      · rw [dif_pos hi, dif_pos (show _ < incr n h₀ h by unfold incr; omega)]
        exact congrArg (fun b => Sum.inl (Sum.inr b, 2)) (bead_mk_congr (Nat.add_right_comm _ _ _))
      · rw [dif_neg hi, dif_neg (show ¬_ < incr n h₀ h by unfold incr; omega)]
        exact (beyond_shiftHalf n h₀ G h).symm
    · simp only [shiftHalf, shiftBead, attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        if_false]
      by_cases hi : 0 < i.1
      · rw [dif_pos hi, dif_pos (by omega)]
        exact congrArg (fun b => Sum.inl (Sum.inr b, 1))
          (bead_mk_congr (show i.1 + (if h = h₀ then 1 else 0) - 1 =
              i.1 - 1 + (if h = h₀ then 1 else 0)
            by omega))
      · rw [dif_neg hi]
        change _ = shiftHalf n h₀ (oldHalf n h)
        rw [shiftHalf_oldHalf, shiftOld]
        by_cases hh : h = h₀
        · subst hh
          rw [dif_pos (by rw [if_pos rfl]; omega)]
          simp only [if_true, newBead]
          exact congrArg (fun b => Sum.inl (Sum.inr b, 1))
            (bead_mk_congr (show i.1 + _ - 1 = 0 by omega))
        · rw [dif_neg (by rw [if_neg hh]; omega), if_neg hh]
  · exact attachFun_shiftOld n h₀ G (Sum.inr l)
  · rfl

/-- The new first vertex leads back to `h₀`. -/
theorem attachFun_newBead :
    attachFun G (incr n h₀) (Sum.inl (Sum.inr (newBead n h₀), 2)) = oldHalf _ h₀ :=
  attachFun_first G _ _

end SkeinStructure.LoopExpansion.Beads

end
