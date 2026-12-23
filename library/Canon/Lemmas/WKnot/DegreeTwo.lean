import Canon.Lemmas.WKnot.ArrowSpace
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# A functional of degree two on the space of arrow diagrams

The diagram with two crossed arrows whose heads lie between their tails occurs in no TC or RI
relation, and in every 6T relation its occurrences cancel. So its coefficient in a formal
combination of diagrams is a linear functional `WKnot.ArrowSpace.crossCoeff` on the space of
arrow diagrams. It separates the wheel with two spokes from the square of the arrow.

The other three diagrams in the wheel with two spokes are equal to the diagram of two
consecutive arrows, by TC and RI relations and two 6T relations.
-/

namespace WKnot

open ArrowDiagram List

/-- The diagram with two crossed arrows whose heads lie between their tails. -/
def crossed : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩

/-- No two tails are consecutive in the crossed diagram. -/
theorem crossed_no_tail_tail (p q : ℕ) : ¬ [Sum.inl p, Sum.inl q] <:+: crossed.word := by
  intro h
  have hp : (Sum.inl p : ℕ ⊕ ℕ) ∈ crossed.word := h.subset (by simp)
  have hq : (Sum.inl q : ℕ ⊕ ℕ) ∈ crossed.word := h.subset (by simp)
  simp only [crossed, mem_cons, Sum.inl.injEq, reduceCtorEq, not_mem_nil, or_false,
    false_or] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> exact absurd h (by decide)

/-- No arrow of the crossed diagram has its tail immediately before its head. -/
theorem crossed_no_tail_head (p : ℕ) : ¬ [Sum.inl p, Sum.inr p] <:+: crossed.word := by
  intro h
  have hp : (Sum.inl p : ℕ ⊕ ℕ) ∈ crossed.word := h.subset (by simp)
  simp only [crossed, mem_cons, Sum.inl.injEq, reduceCtorEq, not_mem_nil, or_false,
    false_or] at hp
  rcases hp with rfl | rfl <;> exact absurd h (by decide)

/-- No arrow of the crossed diagram has its head immediately before its tail. -/
theorem crossed_no_head_tail (p : ℕ) : ¬ [Sum.inr p, Sum.inl p] <:+: crossed.word := by
  intro h
  have hp : (Sum.inl p : ℕ ⊕ ℕ) ∈ crossed.word := h.subset (by simp)
  simp only [crossed, mem_cons, Sum.inl.injEq, reduceCtorEq, not_mem_nil, or_false,
    false_or] at hp
  rcases hp with rfl | rfl <;> exact absurd h (by decide)

/-- After two consecutive letters of the word of a diagram have been exchanged, they are
still consecutive, in the other order, in the word of the new diagram. -/
theorem exists_infix_ofWord_swapLetters (D : ArrowDiagram) {x y : ℕ ⊕ ℕ}
    (h : [x, y] <:+: D.word) :
    ∃ f : ℕ → ℕ, [Sum.map f f y, Sum.map f f x] <:+: (ofWord (swapLetters x y D.word)).word := by
  have hx : x ∈ D.word := h.subset (by simp)
  have hy : y ∈ D.word := h.subset (by simp)
  refine ⟨fun a => (tails (swapLetters x y D.word)).idxOf a, ?_⟩
  rw [word_ofWord (D.valid_word.swapLetters hx hy), renumber_eq_map]
  have h' : [y, x] <:+: swapLetters x y D.word := by
    have := h.map (Equiv.swap x y)
    simpa [swapLetters] using this
  exact h'.map _

/-- The crossed diagram occurs in no TC relation. -/
theorem ne_crossed_of_tcPair {D D' : ArrowDiagram} (h : TCPair D D') :
    D ≠ crossed ∧ D' ≠ crossed := by
  obtain ⟨a, -, b, -, hinf, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact crossed_no_tail_tail a b hinf
  · intro e
    obtain ⟨f, hf⟩ := exists_infix_ofWord_swapLetters D hinf
    rw [e] at hf
    exact crossed_no_tail_tail _ _ hf

/-- The crossed diagram occurs in no RI relation. -/
theorem ne_crossed_of_riPair {D D' : ArrowDiagram} (h : RIPair D D') :
    D ≠ crossed ∧ D' ≠ crossed := by
  obtain ⟨a, -, hinf, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact crossed_no_tail_head a hinf
  · intro e
    obtain ⟨f, hf⟩ := exists_infix_ofWord_swapLetters D hinf
    rw [e] at hf
    exact crossed_no_head_tail _ hf

/-- The signed number of occurrences of the crossed diagram among the six terms of a 6T
relation. -/
def sixCount (w : List (ℕ ⊕ ℕ)) (a b c : ℕ) : ℤ :=
  ((sixTerms w a b c).map fun p => if p.2 = crossed then p.1 else 0).sum

set_option maxRecDepth 100000 in
/-- In every 6T relation among diagrams with two arrows, the occurrences of the crossed
diagram cancel: a check of the words with three arrows. -/
theorem sixCount_eq_zero_of_mem_permutations' :
    ∀ w ∈ ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2] :
        List (ℕ ⊕ ℕ)).permutations',
      ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], ∀ c ∈ [0, 1, 2],
        IsTriangle w a b c → sixCount w a b c = 0 := by
  decide

/-- In every 6T relation the occurrences of the crossed diagram cancel. -/
theorem sixCount_eq_zero {D : ArrowDiagram} {a b c : ℕ} (h : IsTriangle D.word a b c) :
    sixCount D.word a b c = 0 := by
  by_cases hd : D.degree = 3
  · have hp := word_perm D
    rw [hd] at hp
    have ht : tails D.word = [0, 1, 2] := by
      have := D.isArrowWord.1
      rw [show (tails D.word).length = 3 from hd] at this
      exact this
    obtain ⟨-, h1, h2, -⟩ := id h
    have ha : a ∈ [0, 1, 2] := ht ▸ mem_tails.2 (h1.subset (by simp))
    have hb : b ∈ [0, 1, 2] := ht ▸ mem_tails.2 (h1.subset (by simp))
    have hc : c ∈ [0, 1, 2] := ht ▸ mem_tails.2 (h2.subset (by simp))
    exact sixCount_eq_zero_of_mem_permutations' D.word (mem_permutations'.2 hp) a ha b hb c hc h
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
    have hdeg := ArrowSpace.degree_sixTerms h p hp
    rw [if_neg]
    rintro e
    rw [e] at hdeg
    exact hd hdeg.symm

namespace ArrowSpace

/-- The coefficient of the crossed diagram vanishes on the relations among arrow diagrams. -/
theorem apply_crossed_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    r crossed = 0 := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, h, rfl⟩
  · obtain ⟨h1, h2⟩ : D ≠ crossed ∧ D' ≠ crossed := h.elim ne_crossed_of_tcPair ne_crossed_of_riPair
    rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg h1, if_neg h2,
      sub_zero]
  · have key := congrArg (Int.cast : ℤ → ℚ) (sixCount_eq_zero h)
    rw [sixCount, Int.cast_list_sum, map_map, Int.cast_zero] at key
    rw [← key]
    have e := map_list_sum (Finsupp.applyAddHom (M := ℚ) crossed)
      ((sixTerms D.word a b c).map fun p => Finsupp.single p.2 (p.1 : ℚ))
    rw [map_map] at e
    refine e.trans (congrArg List.sum (map_congr_left fun p _ => ?_))
    simp only [Function.comp_apply, Finsupp.applyAddHom_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- The coefficient of the crossed diagram, a linear functional on the space of arrow
diagrams: the crossed diagram is sent to `1` and every other diagram to `0`. -/
noncomputable def crossCoeff : ArrowSpace →ₗ[ℚ] ℚ :=
  (Submodule.span ℚ arrowRelations).liftQ (Finsupp.lapply crossed)
    (Submodule.span_le.2 fun _ hr => apply_crossed_eq_zero_of_mem hr)

/-- The coefficient of the crossed diagram is `1` on its class and `0` on the class of any
other diagram. -/
theorem crossCoeff_of (D : ArrowDiagram) : crossCoeff (of D) = if D = crossed then 1 else 0 :=
  Finsupp.single_apply

/-- The square of the arrow is the diagram with two parallel arrows: this is the 6T relation
of a triangle, in which four of the six terms cancel by a TC relation. -/
theorem of_parallel_eq :
    of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ := by
  have key := sum_sixTerms_eq_zero (D := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1,
    Sum.inr 2], by decide⟩) (a := 0) (b := 1) (c := 2) (by decide)
  have h6 : sixTerms [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2] 0 1 2 =
      [(1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩)] := by decide
  have htc : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  rw [h6] at key
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, ← htc] at key
  rw [eq_comm, ← sub_eq_zero, ← key]
  abel

/-- The three diagrams other than the crossed one in the wheel with two spokes are equal to
the square of the arrow. -/
theorem of_eq_sq_of_mem_wheelTwo :
    of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩ =
        of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ ∧
      of ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ =
        of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ ∧
      of ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ =
        of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ := by
  have hsq := of_parallel_eq
  -- the diagram with two arrows pointing left, the head of the second first
  have hnl : of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩ =
      of ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have hpl : of ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩ =
      of ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩ :=
    of_eq_of_tcPair (by decide)
  have hri : of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ =
      of ⟨[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1], by decide⟩ :=
    of_eq_of_riPair (by decide)
  have key := sum_sixTerms_eq_zero (D := ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1,
    Sum.inl 2], by decide⟩) (a := 1) (b := 2) (c := 0) (by decide)
  have h6 : sixTerms [Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2] 1 2 0 =
      [(1, ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩),
        (1, ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩),
        (1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩),
        (-1, ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩),
        (-1, ⟨[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1], by decide⟩)] := by decide
  rw [h6] at key
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, ← hnl, ← hpl, ← hri] at key
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← key]
    abel
  · have h1 : of ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ =
        of ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1], by decide⟩ :=
      of_eq_of_tcPair (by decide)
    have h2 : of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ =
        of ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1], by decide⟩ :=
      of_eq_of_riPair (by decide)
    rw [h1, h2]
  · have h1 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩ =
        of ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ :=
      of_eq_of_riPair (by decide)
    have h2 : of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ =
        of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩ :=
      of_eq_of_tcPair (by decide)
    rw [← h1, ← h2, hsq]

end ArrowSpace

/-! ### Sums over the ways of giving a number to one or two points -/

/-- A sum over the functions supported at one point with a given total has a single term. -/
theorem sum_piAntidiag_singleton {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (a : ι) (m : ℕ)
    (F : (ι → ℕ) → M) :
    ∑ k ∈ Finset.piAntidiag {a} m, F k = F fun t => if t = a then m else 0 := by
  have h : Finset.piAntidiag {a} m = {fun t => if t = a then m else 0} := by
    ext f
    simp only [Finset.mem_piAntidiag, Finset.sum_singleton, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      funext t
      by_cases ht : t = a
      · rw [if_pos ht, ht, h1]
      · rw [if_neg ht]
        exact not_not.1 fun h => ht (h2 t h)
    · rintro rfl
      exact ⟨if_pos rfl, fun i hi => not_not.1 fun h => hi (if_neg h)⟩
  rw [h, Finset.sum_singleton]

/-- A sum over the functions supported at two points with a given total is a sum over the
ways of splitting the total in two. -/
theorem sum_piAntidiag_pair {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {a b : ι}
    (hab : a ≠ b) (m : ℕ) (F : (ι → ℕ) → M) :
    ∑ k ∈ Finset.piAntidiag {a, b} m, F k =
      ∑ p ∈ Finset.antidiagonal m, F fun t => if t = a then p.1 else if t = b then p.2 else 0 := by
  refine Finset.sum_bij' (fun k _ => (k a, k b))
    (fun p _ t => if t = a then p.1 else if t = b then p.2 else 0) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_piAntidiag, Finset.sum_pair hab] at hk
    exact Finset.mem_antidiagonal.2 hk.1
  · intro p hp
    rw [Finset.mem_piAntidiag, Finset.sum_pair hab]
    refine ⟨?_, fun i hi => ?_⟩
    · simpa [hab.symm] using Finset.mem_antidiagonal.1 hp
    · by_contra h
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact hi (by rw [if_neg h.1, if_neg h.2])
  · intro k hk
    rw [Finset.mem_piAntidiag] at hk
    funext t
    by_cases hta : t = a
    · simp [hta]
    · by_cases htb : t = b
      · simp [htb, hab.symm]
      · simp only [if_neg hta, if_neg htb]
        by_contra h
        have := hk.2 t (Ne.symm h)
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim hta htb
  · intro p hp
    simp [hab.symm]
  · intro k hk
    rw [Finset.mem_piAntidiag] at hk
    congr 1
    funext t
    by_cases hta : t = a
    · simp [hta]
    · by_cases htb : t = b
      · simp [htb, hab.symm]
      · simp only [if_neg hta, if_neg htb]
        by_contra h
        have := hk.2 t h
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim hta htb

end WKnot
