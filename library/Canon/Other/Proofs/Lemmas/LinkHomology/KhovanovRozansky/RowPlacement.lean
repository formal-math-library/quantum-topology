import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap
import Mathlib.Data.List.Basic

/-!
# Placing rows around one removed row

The rows after a removed one move up by one place; the pairs of rows at the crossings come first
and keep their places, and the rows of the arcs follow the list of arcs without the removed one.
-/

namespace Canon.LinkHomology.KhovanovRozansky

variable {M M' : ℕ} (h : M = M' + 1) (t : ℕ)

/-- The places of `M'` rows among `M' + 1`, leaving out the place `t`. -/
def skipRow (i : Fin M') : Fin M :=
  if (i : ℕ) < t then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩

lemma skipRow_val (i : Fin M') : (skipRow h t i : ℕ) = if (i : ℕ) < t then (i : ℕ) else i + 1 := by
  unfold skipRow
  split <;> rfl

lemma strictMono_skipRow : StrictMono (skipRow h t) := fun i j hij => by
  rw [Fin.lt_def] at hij ⊢
  rw [skipRow_val, skipRow_val]
  split <;> split <;> omega

lemma mem_range_skipRow {r : Fin M} (hr : (r : ℕ) = t) (x : Fin M) :
    x ∈ Set.range (skipRow h t) ↔ x ≠ r := by
  have hx := x.2
  have hr' := r.2
  constructor
  · rintro ⟨i, rfl⟩ e
    have := congrArg Fin.val e
    rw [skipRow_val, hr] at this
    split at this <;> omega
  · intro hne
    have h' : (x : ℕ) ≠ t := fun e => hne (Fin.ext (e.trans hr.symm))
    rcases lt_or_gt_of_ne h' with h' | h'
    · exact ⟨⟨x, by omega⟩, Fin.ext (by rw [skipRow_val, if_pos h'])⟩
    · exact ⟨⟨x - 1, by omega⟩, Fin.ext (by rw [skipRow_val, if_neg (by simp; omega)]; simp; omega)⟩

variable {N K K' : ℕ} (h' : N * 2 + K = N * 2 + K' + 1)

lemma skipRow_row (ht : N * 2 ≤ t) (c : Fin N) (u : Fin 2) :
    skipRow h' t (PairMap.row c u) = PairMap.row c u := by
  have hc : (PairMap.row c u : Fin (N * 2 + K')).val < N * 2 := by
    simpa [PairMap.row] using (finProdFinEquiv (c, u)).2
  refine Fin.ext ?_
  rw [skipRow_val, if_pos (by omega)]
  simp [PairMap.row]

/-- After the pairs the rows follow a list without one of its members. -/
lemma exists_skipRow_natAdd {α : Type*} {L A B : List α} {q : α}
    (hL : L = A ++ q :: B) (hK : K = L.length) (hK' : K' = (A ++ B).length) (r : Fin K') :
    ∃ u : Fin K, skipRow h' (N * 2 + A.length) (Fin.natAdd _ r) = Fin.natAdd _ u ∧
      L[(u : ℕ)]'(hK ▸ u.2) = (A ++ B)[(r : ℕ)]'(hK' ▸ r.2) := by
  have hr := r.2
  have hlen := congrArg List.length hL
  simp only [List.length_append, List.length_cons] at hlen hK'
  by_cases hlt : (r : ℕ) < A.length
  · refine ⟨⟨r, by omega⟩, Fin.ext (by rw [skipRow_val, if_pos (by simp; omega)]; simp), ?_⟩
    simp only [hL, List.getElem_append_left hlt]
  · refine ⟨⟨r + 1, by omega⟩,
      Fin.ext (by rw [skipRow_val, if_neg (by simp; omega)]; simp; omega), ?_⟩
    simp only [hL, List.getElem_append_right (Nat.le_of_not_lt hlt),
      List.getElem_append_right (Nat.le_succ_of_le (Nat.le_of_not_lt hlt))]
    simp [Nat.succ_sub (Nat.le_of_not_lt hlt)]

end Canon.LinkHomology.KhovanovRozansky
