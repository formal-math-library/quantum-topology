/-
Closed virtual braids with a given signed Gauss code that begin with a given block.
-/
import Canon.Lemmas.Virtual.Word.Closing

/-!
# Codes realised by a closed word with a given block

The crossings of a signed Gauss code that do not occur in a given block of letters are put side by
side to the right of it; virtual letters below close the word.

## Main results

* `Virtual.NamedWord.exists_realisation_of_block`: the closure with the code.
-/

open Reidemeister

namespace Virtual.NamedWord

variable {C : Type*} {s : C → Bool}

/-- A strand to the right of a word meets none of its letters. -/
theorem first_of_le {u : List (ℕ × Option C)} {p q : ℕ} (hu : ∀ a ∈ u, a.1 + 1 < p) (hq : p ≤ q) :
    first s u q = .inr q := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha := hu a List.mem_cons_self
    rw [first_cons_of_ne (by omega)]
    exact ih fun a ha => hu a (List.mem_cons_of_mem _ ha)

/-- Named letters side by side, from the position `p` on. -/
def row : ℕ → List C → List (ℕ × Option C)
  | _, [] => []
  | p, c :: cs => (p, some c) :: row (p + 2) cs

/-- The names of the letters of a row. -/
theorem filterMap_row (p : ℕ) (cs : List C) : (row p cs).filterMap Prod.snd = cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => exact congrArg (c :: ·) (ih (p + 2))

/-- The positions of a row. -/
theorem mem_row {p : ℕ} {cs : List C} {a : ℕ × Option C} (h : a ∈ row p cs) :
    p ≤ a.1 ∧ a.1 + 1 < p + 2 * cs.length := by
  induction cs generalizing p with
  | nil => exact absurd h List.not_mem_nil
  | cons c cs ih =>
    rw [List.length_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨le_rfl, by show p + 1 < _; omega⟩
    · have := ih h
      omega

/-- A strand beside a row meets none of its letters. -/
theorem first_row_of_lt {p q : ℕ} (h : q < p) (cs : List C) : first s (row p cs) q = .inr q := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    rw [row, first, if_neg (by omega), if_neg (by omega)]
    exact ih (by omega)

/-- A strand at a position of a row meets a letter. -/
theorem exists_first_row {p q : ℕ} (h : p ≤ q) {cs : List C} (h' : q < p + 2 * cs.length) :
    ∃ r, first s (row p cs) q = .inl r := by
  induction cs generalizing p with
  | nil => exact absurd h' (by simpa using h)
  | cons c cs ih =>
    rw [List.length_cons] at h'
    rw [row, first]
    split_ifs with h1 h2
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ih (by omega) (by omega)

/-- Below a letter of a row the strands meet no further letter of it. -/
theorem first_drop_row {p : ℕ} {cs : List C} {j : ℕ} (hj : j < (row p cs).length) {q : ℕ}
    (hq : q ≤ (row p cs)[j].1 + 1) : first s ((row p cs).drop (j + 1)) q = .inr q := by
  induction cs generalizing p j with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons c cs ih =>
    cases j with
    | zero => exact first_row_of_lt (by change q ≤ p + 1 at hq; omega) cs
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hj) hq

/-- **Realisation of a code with a given block.**  Let `B` be a word on `p` positions in which
different letters have different names, each strand meets a named letter, and passages that follow
each other on a strand do so in the code `G`.  Then `G` is the code of the closure of a word that
begins with `B`.  If the strand that arrives at the bottom of `B` on the left goes on as in `G` when
it runs around the closure, the other letters can leave the first position alone. -/
theorem exists_realisation_of_block [Finite C] [Nonempty C] {G : GaussCode C} {p : ℕ}
    {B : List (ℕ × Option C)} (hp : ∀ a ∈ B, a.1 + 1 < p) (hnd : (B.filterMap Prod.snd).Nodup)
    (hmeet : ∀ q < p, ∃ r, first G.sgn B q = .inl r)
    (hfit : ∀ (j : ℕ) (hj : j < B.length) (c : C), B[j].2 = some c → ∀ r,
      (first G.sgn (B.drop (j + 1)) (B[j].1 + 1) = .inl r → G.nxt (c, !G.sgn c) = r) ∧
        (first G.sgn (B.drop (j + 1)) B[j].1 = .inl r → G.nxt (c, G.sgn c) = r)) :
    ∃ (n : ℕ) (L : List (ℕ × Option C)) (hL : ∀ a ∈ B ++ L, a.1 + 1 < n)
      (e : C ≃ (picture G.sgn (B ++ L) hL G.loops).ClassicalCrossing),
      Arrow.diagramCode (picture G.sgn (B ++ L) hL G.loops) = G.map e ∧
        (∀ (j : ℕ) (hj : j < B.length) (c : C), B[j].2 = some c → (e c).1.val = j) ∧
          ((∃ (j : ℕ) (hj : j < B.length) (c : C), B[j].2 = some c ∧
            first G.sgn (B.drop (j + 1)) B[j].1 = .inr 0 ∧
              first G.sgn B 0 = .inl (G.nxt (c, G.sgn c))) → ∀ a ∈ L, 1 ≤ a.1) := by
  classical
  have := Fintype.ofFinite C
  set cs : List C := (Finset.univ.filter fun c => c ∉ B.filterMap Prod.snd).toList with hcs
  have hmem : ∀ c, c ∈ cs ↔ c ∉ B.filterMap Prod.snd := fun c => by simp [hcs]
  have hrow : ∀ a ∈ B ++ row p cs, a.1 + 1 < p + 2 * cs.length := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · have := hp a ha
      omega
    · exact (mem_row ha).2
  have hfirst : ∀ (u : List (ℕ × Option C)), (∀ a ∈ u, a.1 + 1 < p) → ∀ q < p,
      first G.sgn (u ++ row p cs) q = first G.sgn u q := fun u hu q hq => by
    rw [first_append]
    cases h : first G.sgn u q with
    | inl r => rfl
    | inr q' => exact first_row_of_lt (lt_of_first_eq hu hq h) cs
  have hget : ∀ (j : ℕ) (hj : j < (B ++ row p cs).length) (c : C),
      (B ++ row p cs)[j].2 = some c → ∀ r,
      (first G.sgn ((B ++ row p cs).drop (j + 1)) ((B ++ row p cs)[j].1 + 1) = .inl r →
          G.nxt (c, !G.sgn c) = r) ∧
        (first G.sgn ((B ++ row p cs).drop (j + 1)) (B ++ row p cs)[j].1 = .inl r →
          G.nxt (c, G.sgn c) = r) := fun j hj c hc r => by
    by_cases hj' : j < B.length
    · have hlt := hp _ (List.getElem_mem hj')
      have hdrop : ∀ a ∈ B.drop (j + 1), a.1 + 1 < p := fun a ha => hp a (List.mem_of_mem_drop ha)
      rw [List.getElem_append_left hj'] at hc ⊢
      rw [List.drop_append_of_le_length hj', hfirst _ hdrop _ hlt, hfirst _ hdrop _ (by omega)]
      exact hfit j hj' c hc r
    · have hj1 : j - B.length < (row p cs).length := by
        rw [List.length_append] at hj
        omega
      have hd : (B ++ row p cs).drop (j + 1) = (row p cs).drop (j - B.length + 1) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        congr 1
        omega
      rw [List.getElem_append_right (not_lt.1 hj'), hd, first_drop_row hj1 le_rfl,
        first_drop_row hj1 (Nat.le_succ _)]
      exact ⟨fun h => absurd h Sum.inr_ne_inl, fun h => absurd h Sum.inr_ne_inl⟩
  obtain ⟨v, h⟩ := exists_realisation (G := G) hrow
    (by
      rw [List.filterMap_append, filterMap_row]
      exact hnd.append (Finset.nodup_toList _) fun c h h' => (hmem c).1 h' h)
    (fun c => by
      rw [List.filterMap_append, filterMap_row, List.mem_append, hmem]
      exact Classical.em _)
    (fun q hq => by
      by_cases hq' : q < p
      · rw [hfirst B hp q hq']
        exact hmeet q hq'
      · rw [first_append, first_of_le hp (not_lt.1 hq')]
        exact exists_first_row (not_lt.1 hq') hq)
    hget
  rw [List.append_assoc] at h
  obtain ⟨hL, e, he, hidx, hzero⟩ := h
  refine ⟨p + 2 * cs.length, _, hL, e, he, fun j hj c hc => hidx j ?_ c ?_, fun h a ha => ?_⟩
  · rw [List.length_append]
    omega
  · rw [List.getElem_append_left hj]
    exact hc
  · obtain ⟨j, hj, c, hc, h1, h2⟩ := h
    have hlt := hp _ (List.getElem_mem hj)
    rcases List.mem_append.1 ha with ha | ha
    · have := (mem_row ha).1
      omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      refine hzero ⟨j, by rw [List.length_append]; omega, c, ?_, ?_, ?_⟩ i hi
      · rw [List.getElem_append_left hj]
        exact hc
      · rw [List.getElem_append_left hj, List.drop_append_of_le_length hj,
          hfirst _ (fun a ha => hp a (List.mem_of_mem_drop ha)) _ (by omega)]
        exact h1
      · rw [hfirst B hp 0 (by omega)]
        exact h2

end Virtual.NamedWord
