/-
The colours that a tangle with standard ends admits.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FurtherTheory.Kirby.ArcLabels
import Canon.Lemmas.Tangle.Coloured.Product

/-!
# The arcs of a tangle with standard ends

A framed tangle with standard ends has one arc on each pair of ends.  So its strings can be coloured
with given colours at the ends just when the two ends of every pair have the same colour.

## Main results

* `StatementNotions.admits_iff_of_hasStandardEnds`.
-/

open Set TangleB FiniteTypeFoundations
open FurtherTheory.KirbyArcs (Paired)

namespace StatementNotions

variable {α : Type*}

/-- Labels are equal on the two ends of each pair when they are read off labels of the pairs. -/
theorem paired_iff {n : ℕ} {x : List α} :
    Paired n x ↔ ∃ c : Fin n → α, x = (List.finRange n).flatMap fun j => [c j, c j] := by
  induction n generalizing x with
  | zero => exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ n ih =>
    simp only [Paired, ih, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    constructor
    · rintro ⟨_, d, rfl, c, rfl⟩
      exact ⟨Fin.snoc c d, by simp⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, c (Fin.last n), by simp, fun j => c j.castSucc, rfl⟩

variable {g f k : ℕ} {T : FramedTangleB (g + f) k}

/-- The ends of a pair and those of two pairs come from left to right. -/
theorem pairPoint_lt {n : ℕ} {i j : Fin n} {r r' : Bool}
    (h : i < j ∨ i = j ∧ r = false ∧ r' = true) : pairPoint n i r < pairPoint n j r' := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine sub_lt_sub_right ((div_lt_div_iff_of_pos_right hd).2 ?_) _
  rcases h with h | ⟨rfl, rfl, rfl⟩
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    cases r <;> cases r' <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
  · simp only [Bool.false_eq_true, if_false, if_true]
    linarith

/-- A row of pairs with increasing places is increasing. -/
theorem pairwise_flatMap_pair {β : Type*} {n : ℕ} (p : Fin n → Bool → β) (u : β → ℝ)
    (h : ∀ i j r r', i < j ∨ i = j ∧ r = false ∧ r' = true → u (p i r) < u (p j r')) :
    ((List.finRange n).flatMap fun j => [p j false, p j true]).Pairwise fun e e' => u e < u e' := by
  refine List.pairwise_flatMap.2 ⟨fun j _ => by simp [h j j false true],
    (List.pairwise_lt_finRange n).imp fun {i j} hij x hx y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact h _ _ _ _ (Or.inl hij)

/-- The ends on the top line are those of the top arcs, in their order. -/
theorem faceEnds_true (h : HasStandardEnds T) :
    T.faceEnds true = (List.finRange g).flatMap fun j =>
      [(finSumFinEquiv (.inl j), false), (finSumFinEquiv (.inl j), true)] := by
  have hw := T.width_pos
  refine (T.eq_faceEnds true (fun e => ?_)
    (pairwise_flatMap_pair (fun j r => (finSumFinEquiv (.inl j), r)) (fun e => (T.endPoint e).1)
      fun i j r r' hij => ?_)).symm
  · obtain ⟨e, b⟩ := e
    obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := g) (n := f)).surjective e
    rw [h.isTopEnd_iff]
    rcases x with i | i <;> cases b <;> simp [ArcIndex.isTop, -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]
  · simp only [h.endPoint_fst, ArcIndex.endX, ArcIndex.rightEnd]
    have := pairPoint_lt hij
    gcongr

/-- The ends on the bottom line are those of the bottom arcs, in their order. -/
theorem faceEnds_false (h : HasStandardEnds T) :
    T.faceEnds false = (List.finRange f).flatMap fun j =>
      [(finSumFinEquiv (.inr j), true), (finSumFinEquiv (.inr j), false)] := by
  have hw := T.width_pos
  refine (T.eq_faceEnds false (fun e => ?_)
    (pairwise_flatMap_pair (fun j r => (finSumFinEquiv (.inr j), !r)) (fun e => (T.endPoint e).1)
      fun i j r r' hij => ?_)).symm
  · obtain ⟨e, b⟩ := e
    obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := g) (n := f)).surjective e
    rw [h.isTopEnd_iff]
    rcases x with i | i <;> cases b <;> simp [ArcIndex.isTop, -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]
  · simp only [h.endPoint_fst, ArcIndex.endX, ArcIndex.rightEnd, Bool.not_not]
    have := pairPoint_lt hij
    gcongr

/-- **The colours at the ends of a tangle with standard ends** are those that agree on every
pair. -/
theorem admits_iff_of_hasStandardEnds [Nonempty α] (h : HasStandardEnds T) {x y : List α} :
    T.toTangleB.Admits x y ↔ Paired f x ∧ Paired g y := by
  constructor
  · rintro ⟨κ, hκ, rfl, rfl⟩
    have e : ∀ i b, κ (T.endPoint (i, b)) = κ (T.arc i 0) := fun i b => by
      cases b
      · rfl
      · exact hκ.1 i 1 (right_mem_Icc.2 zero_le_one)
    constructor
    · refine paired_iff.2 ⟨fun j => κ (T.arc (finSumFinEquiv (.inr j)) 0), ?_⟩
      rw [ptWord, faceEnds_false h, List.map_map, List.map_flatMap]
      simp [e]
    · refine paired_iff.2 ⟨fun j => κ (T.arc (finSumFinEquiv (.inl j)) 0), ?_⟩
      rw [ptWord, faceEnds_true h, List.map_map, List.map_flatMap]
      simp [e]
  · rintro ⟨hx, hy⟩
    obtain ⟨c, rfl⟩ := paired_iff.1 hx
    obtain ⟨d, rfl⟩ := paired_iff.1 hy
    let o : α := Classical.arbitrary α
    let col : Fin (g + f) → α := fun i => Sum.elim d c (finSumFinEquiv.symm i)
    have e : ∀ i b, T.ptCol col o (T.endPoint (i, b)) = col i := fun i b => by
      cases b
      · exact T.ptCol_arc col o i (left_mem_Icc.2 zero_le_one)
      · exact T.ptCol_arc col o i (right_mem_Icc.2 zero_le_one)
    refine ⟨T.ptCol col o, T.isColouring_ptCol col o, ?_, ?_⟩
    · rw [ptWord, faceEnds_false h, List.map_map, List.map_flatMap]
      simp [e, col, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · rw [ptWord, faceEnds_true h, List.map_map, List.map_flatMap]
      simp [e, col, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

end StatementNotions
