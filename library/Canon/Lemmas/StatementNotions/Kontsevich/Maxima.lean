/-
The numbers of maxima of a decomposed link diagram.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramCaps
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.Kontsevich.Combinatorial.Stack

/-!
# The numbers of maxima of a decomposed diagram

Every level with a maximum is counted for exactly one component, the one that runs through its two
feet, and every component has a maximum.  In a product of two diagrams every component keeps its
number.

* `StatementNotions.CombinatorialKontsevich.sum_numMaxima`
* `StatementNotions.CombinatorialKontsevich.numMaxima_pos`
* `StatementNotions.CombinatorialKontsevich.numMaxima_product`
-/

namespace StatementNotions.CombinatorialKontsevich

open Kontsevich

/-- Counting by classes: when every counted element has exactly one class, the counts of the
classes add up. -/
theorem sum_countP {α ι : Type*} [Fintype ι] (P : ι → α → Bool) (Q : α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∑ c, (if P c a then 1 else 0) = if Q a then 1 else 0) :
    ∑ c, l.countP (P c) = l.countP Q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The left foot of a maximum is a point of the cut below it. -/
theorem foot_mem_cutPoints {j : ℕ} (hj : j < D.levels.length) {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (h : D.levels[j] = .cap t i (hi := hi)) :
    (j + 1, i) ∈ Level.cutPoints D.dirs D.levels.length := by
  have hb := D.chained.below_eq hj
  rw [h] at hb
  obtain ⟨-, e⟩ := Level.Shape.width_cap t i hi
  refine D.mem_cutPoints_iff.2 ⟨?_, ?_⟩
  · show j + 1 < D.levels.length
    by_contra hge
    rw [Level.Shape.cutWidth_of_le (by omega : D.levels.length ≤ j + 1)] at hb
    omega
  · show i < Level.Shape.cutWidth D.levels (j + 1)
    omega

/-- **The maxima of all components together are the levels with a maximum.** -/
theorem sum_numMaxima : ∑ c, D.numMaxima c =
    D.levels.countP fun l => match l with
      | .cap _ _ => true
      | _ => false := by
  let Q : Level.Shape → Bool := fun l => match l with
    | .cap _ _ => true
    | _ => false
  have hQ : D.levels.countP Q =
      (List.finRange D.levels.length).countP fun j => Q D.levels[j] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := D.levels), List.ofFn_eq_map, List.countP_map]
    rfl
  refine (sum_countP _ (fun j : Fin D.levels.length => Q D.levels[j]) _ fun j _ => ?_).trans hQ.symm
  cases hl : D.levels[j] with
  | @cap t i hi =>
    have hs := foot_mem_cutPoints D j.isLt hl
    have h := fun c => D.componentOf_eq_iff ⟨_, hs⟩ c
    simp only [← h, decide_eq_true_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true, Q]
  | crossing => simp [Q]
  | cup => simp [Q]
  | move => simp [Q]

/-- **Every component has a maximum.** -/
theorem numMaxima_pos (c : Fin k) : 0 < D.numMaxima c := by
  have hp : ∀ c, ∃ s : D.Strand, D.componentOf s = c := fun c => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (D.walk_ne_nil c)
    exact ⟨⟨x, D.mem_cutPoints_of_mem_walk hx⟩, (D.componentOf_eq_iff _ c).2 hx⟩
  choose p hp using hp
  rw [D.numMaxima_eq_period p hp]
  exact (D.isBase_pairBelow p hp).period_pos c

/-- The number of indices with a property as a sum. -/
theorem countP_finRange {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = ∑ j, if p j then 1 else 0 := by
  rw [Fin.sum_univ_def]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, List.map_cons, List.sum_cons, ih, add_comm]

attribute [-simp] List.getD_eq_getElem?_getD in
/-- Each component of a product of two diagrams keeps its number of maxima. -/
theorem numMaxima_product {k k' : ℕ} (D : ParenthesizedDiagram k) (D' : ParenthesizedDiagram k')
    {E : ParenthesizedDiagram (k + k')} (hs : E.slices = D.slices ++ D'.slices)
    (hl : ∀ c, E.walk (Fin.castAdd k' c) = D.walk c)
    (hr : ∀ c, E.walk (Fin.natAdd k c) =
      (D'.walk c).map fun x => (x.1 + D.slices.length, x.2)) :
    (∀ c, E.numMaxima (Fin.castAdd k' c) = D.numMaxima c) ∧
      ∀ c, E.numMaxima (Fin.natAdd k c) = D'.numMaxima c := by
  have hlev : E.levels = D.levels ++ D'.levels := by
    simp [ParenthesizedDiagram.levels, hs, Level.shapes]
  have hlen : D.levels.length = D.slices.length := by
    simp [ParenthesizedDiagram.levels, Level.shapes]
  let q (w : List (ℕ × ℕ)) (j : ℕ) (l : Level.Shape) : ℕ :=
    if (match l with
      | .cap _ i => decide ((j + 1, i) ∈ w)
      | _ => false) then 1 else 0
  have hD : ∀ {k : ℕ} (D : ParenthesizedDiagram k) (c : Fin k),
      D.numMaxima c = ∑ j : Fin D.levels.length, q (D.walk c) j D.levels[j] := fun D c =>
    countP_finRange _
  have hsum : ∀ c, E.numMaxima c =
      ∑ j : Fin D.levels.length, q (E.walk c) j D.levels[j] +
        ∑ j : Fin D'.levels.length, q (E.walk c) (D.levels.length + j) D'.levels[j] := fun c => by
    rw [hD, ← (finCongr (show D.levels.length + D'.levels.length = E.levels.length by
      simp [hlev])).sum_comp, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · simp [hlev, List.getElem_append_left]
    · simp [hlev, List.getElem_append_right]
  have hmem : ∀ c (j i : ℕ), (D.levels.length + j, i) ∈ E.walk (Fin.natAdd k c) ↔
      (j, i) ∈ D'.walk c := fun c j i => by
    rw [hr, List.mem_map, hlen]
    refine ⟨?_, fun h => ⟨_, h, by rw [Nat.add_comm]⟩⟩
    rintro ⟨⟨a, b⟩, h, e⟩
    obtain ⟨e, rfl⟩ := Prod.mk.inj e
    rwa [show j = a by omega]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [hsum, hD, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin D'.levels.length)))
      (fun j _ => ?_), add_zero, hl]
    cases D'.levels[j] with
    | cap t i =>
      have : ¬ (D.levels.length + j + 1, i) ∈ D.walk c := fun h => by
        have := D.lt_length_of_mem_walk h
        omega
      simp [q, hl, this]
    | _ => rfl
  · rw [hsum, hD, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin D.levels.length)))
      (fun j _ => ?_), zero_add]
    · refine Finset.sum_congr rfl fun j _ => ?_
      cases D'.levels[j] with
      | cap t i => simp only [q, Nat.add_assoc, hmem]
      | _ => rfl
    · cases D.levels[j] with
      | cap t i =>
        have : ¬ ((j : ℕ) + 1, i) ∈ E.walk (Fin.natAdd k c) := fun h => by
          obtain ⟨⟨a, b⟩, ha, e⟩ := List.mem_map.1 (hr c ▸ h)
          have e₁ : a + D.slices.length = j + 1 := (Prod.mk.inj e).1
          obtain rfl : a = 0 := by omega
          have := D'.mem_cutPoints_of_mem_walk ha
          simp [Level.cutPoints, D'.getD_dirs_zero] at this
        simp [q, this]
      | _ => rfl

end StatementNotions.CombinatorialKontsevich
