import Canon.WKnot.ArrowSpace
import Canon.Lemmas.WKnot.ArrowSpace
import Canon.Lemmas.WKnot.ArrowDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The 6T relation in low degrees

Facts about the triangles of the words of arrow diagrams with at most three arrows, found by
going through all rearrangements of the ends: there is no triangle with fewer than three
arrows, the diagrams with two arrows are twelve, and the 6T relations among them are the
kernel of an explicit map onto `ℤ⁷`.
-/

namespace WKnot

open List

/-- The arrows of a triangle are arrows of the word. -/
theorem IsTriangle.arrows_mem {w : List (ℕ ⊕ ℕ)} {a b c : ℕ} (h : IsTriangle w a b c) :
    a ∈ tails w ∧ b ∈ tails w ∧ c ∈ tails w :=
  ⟨mem_tails.2 (h.2.1.subset (by simp)), mem_tails.2 (h.2.1.subset (by simp)),
    mem_tails.2 (h.2.2.1.subset (by simp))⟩

/-- The arrows of a triangle in the word of a diagram are among the arrows of the diagram. -/
theorem IsTriangle.lt_degree {E : ArrowDiagram} {a b c : ℕ} (h : IsTriangle E.word a b c) :
    a < E.degree ∧ b < E.degree ∧ c < E.degree := by
  have ht : tails E.word = List.range E.degree := E.isArrowWord.1
  obtain ⟨ha, hb, hc⟩ := h.arrows_mem
  rw [ht] at ha hb hc
  exact ⟨List.mem_range.1 ha, List.mem_range.1 hb, List.mem_range.1 hc⟩

/-- A diagram with at most two arrows has no triangle. -/
theorem not_isTriangle_of_degree_le_two {E : ArrowDiagram} (hE : E.degree ≤ 2) (a b c : ℕ) :
    ¬ IsTriangle E.word a b c := by
  intro h
  obtain ⟨ha, hb, hc⟩ := h.lt_degree
  have hp := E.word_perm
  have key0 : ∀ w ∈ ([] : List (ℕ ⊕ ℕ)).permutations', ∀ a ∈ List.range 0, ∀ b ∈ List.range 0,
      ∀ c ∈ List.range 0, ¬ IsTriangle w a b c := by decide
  have key1 : ∀ w ∈ ([Sum.inl 0, Sum.inr 0] : List (ℕ ⊕ ℕ)).permutations',
      ∀ a ∈ List.range 1, ∀ b ∈ List.range 1, ∀ c ∈ List.range 1, ¬ IsTriangle w a b c := by
    decide
  have key2 : ∀ w ∈ ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] : List (ℕ ⊕ ℕ)).permutations',
      ∀ a ∈ List.range 2, ∀ b ∈ List.range 2, ∀ c ∈ List.range 2, ¬ IsTriangle w a b c := by
    decide
  have h012 : E.degree = 0 ∨ E.degree = 1 ∨ E.degree = 2 := by omega
  rcases h012 with h0 | h1 | h2
  · rw [h0] at ha; omega
  · rw [h1] at hp ha hb hc
    exact key1 E.word (mem_permutations'.2 hp) a (List.mem_range.2 ha) b (List.mem_range.2 hb) c
      (List.mem_range.2 hc) h
  · rw [h2] at hp ha hb hc
    exact key2 E.word (mem_permutations'.2 hp) a (List.mem_range.2 ha) b (List.mem_range.2 hb) c
      (List.mem_range.2 hc) h

/-- The twelve diagrams with two arrows. -/
theorem word_of_degree_eq_two {D : ArrowDiagram} (h : D.degree = 2) :
    D.word = [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1] ∨
      D.word = [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1] ∨
      D.word = [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1] ∨
      D.word = [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1] ∨
      D.word = [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1] ∨
      D.word = [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0] ∨
      D.word = [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1] ∨
      D.word = [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] ∨
      D.word = [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1] ∨
      D.word = [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0] ∨
      D.word = [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] ∨
      D.word = [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0] := by
  have hp := D.word_perm
  rw [h] at hp
  have key : ∀ w ∈ ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] : List (ℕ ⊕ ℕ)).permutations',
      IsArrowWord w →
      w = [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1] ∨
        w = [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1] ∨
        w = [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1] ∨
        w = [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1] ∨
        w = [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1] ∨
        w = [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0] ∨
        w = [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1] ∨
        w = [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] ∨
        w = [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1] ∨
        w = [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0] ∨
        w = [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] ∨
        w = [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0] := by
    decide
  exact key D.word (mem_permutations'.2 hp) D.isArrowWord

/-- Coordinates on the diagrams with two arrows that respect the 6T relation: the seven
diagrams in which the first end is a tail and the second is not its head, or the first end is
the head of the second arrow, are sent to the standard basis of `ℤ⁷`, and the five others to
the combinations of these that the 6T relation gives. Diagrams with another number of arrows
are sent to `0`. -/
def coordTwo (D : ArrowDiagram) : Fin 7 → ℤ :=
  if D.word = [Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1] then ![1, -1, 0, 0, 1, 1, -1]
  else if D.word = [Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1] then ![1, 1, 0, 0, -1, -1, 1]
  else if D.word = [Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1] then ![0, 0, 0, 0, 1, 1, -1]
  else if D.word = [Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1] then ![1, 0, 0, 0, 0, 0, 0]
  else if D.word = [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1] then ![0, 1, 0, 0, 0, 0, 0]
  else if D.word = [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0] then ![0, 0, 1, 0, 0, 0, 0]
  else if D.word = [Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1] then ![0, 0, 0, 0, 1, 1, -1]
  else if D.word = [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] then ![0, 0, 0, 0, 0, -1, 2]
  else if D.word = [Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1] then ![0, 0, 0, 1, 0, 0, 0]
  else if D.word = [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0] then ![0, 0, 0, 0, 1, 0, 0]
  else if D.word = [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] then ![0, 0, 0, 0, 0, 1, 0]
  else if D.word = [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0] then ![0, 0, 0, 0, 0, 0, 1]
  else 0

set_option maxRecDepth 100000 in
/-- The coordinates `coordTwo` vanish on every instance of the 6T relation among the diagrams
with two arrows. -/
theorem sum_sixTerms_coordTwo {E : ArrowDiagram} {a b c : ℕ} (hE : E.degree = 3)
    (h : IsTriangle E.word a b c) :
    ((sixTerms E.word a b c).map fun p => p.1 • coordTwo p.2).sum = 0 := by
  have key : ∀ w ∈ ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2] :
      List (ℕ ⊕ ℕ)).permutations', ∀ a ∈ List.range 3, ∀ b ∈ List.range 3, ∀ c ∈ List.range 3,
      IsTriangle w a b c → ((sixTerms w a b c).map fun p => p.1 • coordTwo p.2).sum = 0 := by
    decide +kernel
  obtain ⟨ha, hb, hc⟩ := h.lt_degree
  have hp := E.word_perm
  rw [hE] at hp ha hb hc
  exact key E.word (mem_permutations'.2 hp) a (List.mem_range.2 ha) b (List.mem_range.2 hb) c
    (List.mem_range.2 hc) h

/-- A diagram in the support of a formal sum of diagrams with coefficients is one of the
diagrams of the sum. -/
theorem exists_mem_of_mem_support_sum_single (l : List (ℤ × ArrowDiagram)) {D : ArrowDiagram}
    (hD : D ∈ ((l.map fun p => Finsupp.single p.2 p.1).sum).support) : ∃ p ∈ l, p.2 = D := by
  induction l with
  | nil => simp at hD
  | cons q l ih =>
    rw [map_cons, sum_cons] at hD
    rcases Finset.mem_union.1 (Finsupp.support_add hD) with h | h
    · exact ⟨q, mem_cons_self, (Finset.mem_singleton.1 (Finsupp.support_single_subset h)).symm⟩
    · obtain ⟨p, hp, rfl⟩ := ih h
      exact ⟨p, mem_cons_of_mem _ hp, rfl⟩

/-- The six terms of a 6T relation of a diagram with `n + 1` arrows have `n` arrows. -/
theorem degree_of_mem_support_sixTerms {n : ℕ} {E : ArrowDiagram} {a b c : ℕ}
    (hE : E.degree = n + 1) (h : IsTriangle E.word a b c) {D : ArrowDiagram}
    (hD : D ∈ (((sixTerms E.word a b c).map fun p => Finsupp.single p.2 p.1).sum).support) :
    D.degree = n := by
  obtain ⟨p, hp, rfl⟩ := exists_mem_of_mem_support_sum_single _ hD
  have := ArrowSpace.degree_sixTerms h p hp
  omega

/-- The restriction to the diagrams with `n` arrows of a formal multiple of such a diagram. -/
theorem subtypeDomain_single_of_degree_eq {n : ℕ} {D : ArrowDiagram} (h : D.degree = n) (k : ℤ) :
    (Finsupp.single D k).subtypeDomain (fun D => D.degree = n) =
      Finsupp.single (⟨D, h⟩ : {D : ArrowDiagram // D.degree = n}) k := by
  ext ⟨D', h'⟩
  simp [Finsupp.subtypeDomain_apply, Finsupp.single_apply]

/-- The six terms of the 6T relation for three arcs that follow each other along the line,
without further arrows. -/
theorem sixTerms_three_arcs :
    sixTerms [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2] 0 1 2 =
      [(1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩)] := by
  decide

end WKnot
