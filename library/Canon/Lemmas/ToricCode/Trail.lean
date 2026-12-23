import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic

/-!
# Cycles and closed trails in finite multigraphs

A multigraph is given by the two endpoint maps `s t : ι → V` of its edges.  A finite set of edges
is a cycle when every vertex has even degree in it.  A cycle on which a functional with values
modulo two is odd contains a closed trail on which it is odd, and the trails of a given length
from a given vertex are few when the degree is bounded.  These are the combinatorial inputs of
Peierls bounds for decoding.
-/

open Finset

namespace EdgeTrail

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] (s t : ι → V)

/-- The degree of the vertex `v` in the edge set `S`, a loop counting twice. -/
def degree (S : Finset ι) (v : V) : ℕ :=
  #{e ∈ S | s e = v} + #{e ∈ S | t e = v}

/-- An edge set is a cycle when all its degrees are even. -/
def IsCycle (S : Finset ι) : Prop := ∀ v, Even (degree s t S v)

/-- The endpoint of the edge `e` opposite to `v`. -/
def other (e : ι) (v : V) : V := if s e = v then t e else s e

/-- A walk from `v` through the edges of the list `l` ending at `w`. -/
def IsWalk : V → List ι → V → Prop
  | v, [], w => v = w
  | v, e :: l, w => (s e = v ∨ t e = v) ∧ IsWalk (other s t e v) l w

variable {s t}

omit [DecidableEq ι] in
/-- A walk extended by an edge at its end is a walk. -/
theorem IsWalk.concat {v w : V} {l : List ι} (h : IsWalk s t v l w) {e : ι}
    (he : s e = w ∨ t e = w) : IsWalk s t v (l ++ [e]) (other s t e w) := by
  induction l generalizing v with
  | nil => obtain rfl : v = w := h; exact ⟨he, rfl⟩
  | cons a l ih => exact ⟨h.1, ih h.2⟩

/-- Degrees add over disjoint edge sets. -/
theorem degree_union {A B : Finset ι} (h : Disjoint A B) (v : V) :
    degree s t (A ∪ B) v = degree s t A v + degree s t B v := by
  simp only [degree, filter_union]
  rw [card_union_of_disjoint (disjoint_filter_filter h),
    card_union_of_disjoint (disjoint_filter_filter h)]
  omega

/-- Taking a cycle out of a cycle leaves a cycle. -/
theorem IsCycle.sdiff {S T : Finset ι} (hS : IsCycle s t S) (hT : IsCycle s t T) (h : T ⊆ S) :
    IsCycle s t (S \ T) := by
  intro v
  have hd := degree_union (s := s) (t := t) (disjoint_sdiff (s := T) (t := S)) v
  rw [union_sdiff_of_subset h] at hd
  have := hS v
  have := hT v
  grind

/-- The degree in a trail is odd exactly at its two ends when they differ. -/
theorem IsWalk.even_degree_add {v w : V} {l : List ι} (h : IsWalk s t v l w) (hl : l.Nodup)
    (x : V) :
    Even (degree s t l.toFinset x + ((if x = v then 1 else 0) + if x = w then 1 else 0)) := by
  induction l generalizing v with
  | nil =>
    obtain rfl : v = w := h
    simp only [List.toFinset_nil, degree, filter_empty, card_empty]
    split_ifs <;> decide
  | cons a l ih =>
    obtain ⟨ha, hwalk⟩ := h
    obtain ⟨hna, hl⟩ := List.nodup_cons.mp hl
    have hna' : Disjoint {a} l.toFinset := by simpa using hna
    have hdeg : degree s t (a :: l).toFinset x =
        ((if s a = x then 1 else 0) + if t a = x then 1 else 0) + degree s t l.toFinset x := by
      rw [List.toFinset_cons, insert_eq, degree_union hna']
      simp only [degree, filter_singleton]
      split_ifs <;> simp
    have := ih hwalk hl
    rw [hdeg]
    simp only [other] at this
    rcases ha with ha | ha <;> split_ifs at this ⊢ <;> grind

/-- A closed trail is a cycle. -/
theorem IsWalk.isCycle {v : V} {l : List ι} (h : IsWalk s t v l v) (hl : l.Nodup) :
    IsCycle s t l.toFinset := by
  intro x
  have := h.even_degree_add hl x
  split_ifs at this <;> grind

/-- A trail inside a cycle that has not come back can be extended inside it until it closes. -/
theorem exists_closed_trail_of_walk {S : Finset ι} (hS : IsCycle s t S) {v : V} :
    ∀ (n : ℕ) {l : List ι} {w : V}, S.card ≤ l.length + n → IsWalk s t v l w → l.Nodup →
      l.toFinset ⊆ S → l ≠ [] →
      ∃ l' : List ι, IsWalk s t v l' v ∧ l'.Nodup ∧ l'.toFinset ⊆ S ∧ l' ≠ [] := by
  intro n
  induction n with
  | zero =>
    intro l w hn hw hl hsub hne
    have hlS : l.toFinset = S :=
      eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hl]; omega)
    by_cases hwv : w = v
    · exact ⟨l, hwv ▸ hw, hl, hsub, hne⟩
    · have h1 := hw.even_degree_add hl w
      have h2 := hS w
      rw [hlS, if_neg hwv, if_pos rfl] at h1
      grind
  | succ n ih =>
    intro l w hn hw hl hsub hne
    by_cases hwv : w = v
    · exact ⟨l, hwv ▸ hw, hl, hsub, hne⟩
    obtain ⟨e, heS, hel, hinc⟩ : ∃ e ∈ S, e ∉ l.toFinset ∧ (s e = w ∨ t e = w) := by
      by_contra hno
      push Not at hno
      have key : degree s t S w = degree s t l.toFinset w := by
        unfold degree
        congr 2 <;>
        · ext e
          simp only [mem_filter]
          refine ⟨fun he => ⟨?_, he.2⟩, fun he => ⟨hsub he.1, he.2⟩⟩
          by_contra hn'
          have := hno e he.1 hn'
          tauto
      have h1 := hw.even_degree_add hl w
      have h2 := hS w
      rw [if_neg hwv, if_pos rfl] at h1
      grind
    refine ih (l := l ++ [e]) (by simp; omega) (hw.concat hinc) ?_ ?_ (by simp)
    · rw [List.nodup_append]
      exact ⟨hl, List.nodup_singleton e, by simp at hel ⊢; grind⟩
    · intro a ha
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hsub (List.mem_toFinset.mpr ha)
      · exact heS

/-- A non-empty cycle contains a non-empty closed trail. -/
theorem IsCycle.exists_closed_trail {S : Finset ι} (hS : IsCycle s t S) (hne : S.Nonempty) :
    ∃ v, ∃ l : List ι, IsWalk s t v l v ∧ l.Nodup ∧ l.toFinset ⊆ S ∧ l ≠ [] := by
  obtain ⟨e, he⟩ := hne
  exact ⟨s e, exists_closed_trail_of_walk hS S.card (l := [e]) (by simp)
    ⟨Or.inl rfl, rfl⟩ (List.nodup_singleton e) (by simpa using he) (by simp)⟩

/-- A cycle on which a functional modulo two is odd contains a closed trail on which it is
odd. -/
theorem IsCycle.exists_odd_closed_trail (φ : ι → ZMod 2) {S : Finset ι} (hS : IsCycle s t S)
    (hφ : ∑ e ∈ S, φ e = 1) :
    ∃ v, ∃ l : List ι, IsWalk s t v l v ∧ l.Nodup ∧ l.toFinset ⊆ S ∧
      ∑ e ∈ l.toFinset, φ e = 1 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hne : S.Nonempty := by
      by_contra h
      simp [not_nonempty_iff_eq_empty.mp h] at hφ
    obtain ⟨v, l, hw, hl, hsub, hlne⟩ := hS.exists_closed_trail hne
    by_cases h1 : ∑ e ∈ l.toFinset, φ e = 1
    · exact ⟨v, l, hw, hl, hsub, h1⟩
    have h0 : ∑ e ∈ l.toFinset, φ e = 0 := by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (∑ e ∈ l.toFinset, φ e) with h | h
      · exact h
      · exact absurd h h1
    rw [← sum_sdiff hsub, h0, add_zero] at hφ
    have hlt : S \ l.toFinset ⊂ S :=
      sdiff_ssubset hsub ((List.toFinset_nonempty_iff l).mpr hlne)
    obtain ⟨v', l', hw', hl', hsub', h'⟩ := ih _ hlt (hS.sdiff (hw.isCycle hl) hsub) hφ
    exact ⟨v', l', hw', hl', hsub'.trans sdiff_subset, h'⟩

section Count

variable (s t) [Fintype ι]

/-- All walks with `n` edges that start at `v`. -/
def walks : ℕ → V → Finset (List ι)
  | 0, _ => {[]}
  | n + 1, v =>
    (univ.filter fun e => s e = v ∨ t e = v).biUnion fun e =>
      (walks n (other s t e v)).image (e :: ·)

variable {s t}

/-- A walk belongs to the walks of its length and starting vertex. -/
theorem IsWalk.mem_walks {v w : V} {l : List ι} (h : IsWalk s t v l w) :
    l ∈ walks s t l.length v := by
  induction l generalizing v with
  | nil => simp [walks]
  | cons a l ih =>
    simp only [List.length_cons, walks, mem_biUnion, mem_filter, mem_image]
    exact ⟨a, ⟨mem_univ a, h.1⟩, l, ih h.2, rfl⟩

/-- With at most `D` edges at each vertex there are at most `D ^ n` walks of `n` edges from a
vertex. -/
theorem card_walks_le {D : ℕ} (hD : ∀ v, #{e : ι | s e = v ∨ t e = v} ≤ D) (n : ℕ) (v : V) :
    #(walks s t n v) ≤ D ^ n := by
  induction n generalizing v with
  | zero => simp [walks]
  | succ n ih =>
    simp only [walks]
    refine (card_biUnion_le_card_mul _ _ (D ^ n) fun e _ => card_image_le.trans (ih _)).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (hD v)

/-- The walks with `n` edges are lists of length `n`. -/
theorem length_of_mem_walks {n : ℕ} {v : V} {l : List ι} (h : l ∈ walks s t n v) :
    l.length = n := by
  induction n generalizing v l with
  | zero => simp_all [walks]
  | succ n ih =>
    simp only [walks, mem_biUnion, mem_image] at h
    obtain ⟨e, -, l', hl', rfl⟩ := h
    simp [ih hl']

end Count

section MinimumWeight

variable {E C : Finset ι}

/-- If `C` is no larger than any edge set that differs from it by a cycle, every cycle inside
the symmetric difference of `E` and `C` has at least half of its edges in `E`. -/
theorem card_le_two_mul_card_inter (hmin : ∀ T, IsCycle s t T → C.card ≤ #(symmDiff C T))
    {T : Finset ι} (hT : IsCycle s t T) (hsub : T ⊆ symmDiff E C) : T.card ≤ 2 * #(T ∩ E) := by
  have h1 := hmin T hT
  have h2 : #(symmDiff C T) + 2 * #(C ∩ T) = C.card + T.card := by
    have e1 := card_sdiff_add_card_inter C T
    have e2 := card_sdiff_add_card_inter T C
    rw [inter_comm] at e2
    have e3 : #(symmDiff C T) = #(C \ T) + #(T \ C) := card_union_of_disjoint disjoint_sdiff_sdiff
    omega
  have h3 : #(T ∩ E) + #(C ∩ T) = T.card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext e
      have := @hsub e
      simp only [mem_symmDiff, mem_union, mem_inter] at this ⊢
      tauto
    · rw [disjoint_left]
      intro e
      have := @hsub e
      simp only [mem_symmDiff, mem_inter] at this ⊢
      tauto
  omega

end MinimumWeight

end EdgeTrail
