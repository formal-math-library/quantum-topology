import Canon.Lemmas.WKnot.ExpansionTerm
import Canon.Lemmas.WKnot.TriangleMove

/-!
# The expansion of long w-knots by cabling

* The terms of the expansion of a signed word do not change under the moves of long w-knot
  diagrams (`WKnot.expansionTerm_eq_of_wMove`).
* The resulting linear map `WKnot.expansionMap` from the formal span of long w-knots to the
  graded completion of the space of arrow diagrams, and its values on resolutions.
-/

section

/-!
## Invariance of the expansion under the moves of long w-knot diagrams

The terms `WKnot.expansionTerm n x` of the expansion of a signed word by cabling do not
change under the moves of long w-knot diagrams, read on words.

### Main results

* `WKnot.expansionTerm_swapLetters_inl`: exchanging two consecutive tails (the overcrossings
  commute relation), term by term from `WKnot.ArrowSpace.ofWord_cable_swap_tails`.
* `WKnot.expansionTerm_swapLetters_kink`: turning over a kink (the spun first Reidemeister
  move), term by term from `WKnot.ArrowSpace.ofWord_cable_swap_kink`.
* `WKnot.expansionTerm_deleteArrow_pair`: the second Reidemeister move, removing two arrows
  of opposite signs with adjacent tails and adjacent heads. The sum over the numbers of
  copies of the two arrows is localised by `WKnot.expSum_union_congr`; the copies of the two
  arrows are parallel (`WKnot.ArrowSpace.ofWord_cable_parallel`), and the binomial formula
  with divided powers leaves `(sign + (-sign)) ^ d / d!`.
* `WKnot.expansionTerm_triangleSwap`: the third Reidemeister move, localised to the three
  arrows of the move by `WKnot.expSum_union_congr` and then `WKnot.expSum_cable_triangleSwap`.
-/

namespace WKnot

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Invariance under the exchange of two consecutive tails: the terms of the expansion do not
change when two consecutive over passages are exchanged. -/
theorem expansionTerm_swapLetters_inl (n : ℕ) {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {a b : ι × ℤˣ} (h : [Sum.inl a, Sum.inl b] <:+: x) :
    expansionTerm n (swapLetters (Sum.inl a) (Sum.inl b) x) = expansionTerm n x := by
  have ha : Sum.inl a ∈ x := h.subset (by simp)
  have hb : Sum.inl b ∈ x := h.subset (by simp)
  have hp := swapLetters_perm ha hb hv.nodup
  unfold expansionTerm
  rw [List.toFinset_eq_of_perm _ _ (Perm.tails hp)]
  exact expSum_congr fun k _ => ArrowSpace.ofWord_cable_swap_tails hv h k

/-- Invariance under turning over a kink: the terms of the expansion do not change when the
tail and the head of an arrow that stand next to each other are exchanged. -/
theorem expansionTerm_swapLetters_kink (n : ℕ) {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {a : ι × ℤˣ} (h : Adjacent x (Sum.inl a) (Sum.inr a)) :
    expansionTerm n (swapLetters (Sum.inl a) (Sum.inr a) x) = expansionTerm n x := by
  have ha : Sum.inl a ∈ x := by
    rcases h with h | h <;> exact h.subset (by simp)
  have hp := swapLetters_perm ha (hv.inr_mem_iff.2 ha) hv.nodup
  unfold expansionTerm
  rw [List.toFinset_eq_of_perm _ _ (Perm.tails hp)]
  exact expSum_congr fun k _ => ArrowSpace.ofWord_cable_swap_kink hv h k

/-- Invariance under the second Reidemeister move: removing two arrows of opposite signs whose
tails are adjacent and whose heads are adjacent does not change the terms of the
expansion. -/
theorem expansionTerm_deleteArrow_pair (n : ℕ) {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {a b : ι × ℤˣ} (hab : b.2 = -a.2) (h1 : Adjacent x (Sum.inl a) (Sum.inl b))
    (h2 : Adjacent x (Sum.inr a) (Sum.inr b)) :
    expansionTerm n (deleteArrow b (deleteArrow a x)) = expansionTerm n x := by
  have hne : a ≠ b := by
    rintro rfl
    exact units_ne_neg_self a.2 hab
  have ha : a ∈ tails x := by
    rcases h1 with h | h <;> exact mem_tails.2 (h.subset (by simp))
  have hb : b ∈ tails x := by
    rcases h1 with h | h <;> exact mem_tails.2 (h.subset (by simp))
  have hsgn : sgn a + sgn b = 0 := by
    unfold sgn
    rw [hab]
    simp
  have hs : (tails x).toFinset =
      (tails (deleteArrow b (deleteArrow a x))).toFinset ∪ {a, b} := by
    ext y
    simp only [tails_deleteArrow, List.mem_toFinset, Finset.mem_union, List.mem_filter,
      Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · intro hy
      by_cases hya : y = a
      · exact Or.inr (Or.inl hya)
      · by_cases hyb : y = b
        · exact Or.inr (Or.inr hyb)
        · exact Or.inl ⟨⟨hy, hya⟩, hyb⟩
    · rintro (⟨⟨hy, -⟩, -⟩ | rfl | rfl)
      · exact hy
      · exact ha
      · exact hb
  have hd : Disjoint (tails (deleteArrow b (deleteArrow a x))).toFinset {a, b} := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [tails_deleteArrow, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl
    · exact hy.1.2 rfl
    · exact hy.2 rfl
  unfold expansionTerm
  conv_lhs => rw [← Finset.union_empty (tails (deleteArrow b (deleteArrow a x))).toFinset]
  rw [hs]
  refine expSum_union_congr (Finset.disjoint_empty_right _) hd sgn _ _ (fun k d => ?_) n
  rw [expSum_empty, expSum_pair hne]
  have key : ∀ p ∈ antidiagonal d,
      ArrowSpace.ofWord (x.flatMap (cableBlock fun y =>
        if y ∈ ({a, b} : Finset (ι × ℤˣ)) then
          (fun z => if z = a then p.1 else if z = b then p.2 else 0) y else k y)) =
      ArrowSpace.ofWord ((deleteArrow b x).flatMap (cableBlock (Function.update k a d))) := by
    intro p hp
    rw [ArrowSpace.ofWord_cable_parallel hv hne h1 h2]
    congr 1
    refine flatMap_cableBlock_congr fun y hy => ?_
    have hyb : arrowOf y ≠ b := by
      have := (List.mem_filter.1 hy).2
      simpa using this
    by_cases hya : arrowOf y = a
    · rw [hya]
      simp [hne.symm, mem_antidiagonal.1 hp]
    · simp [hya, hyb]
  rw [Finset.sum_congr rfl fun p hp => by rw [key p hp], ← Finset.sum_smul,
    sum_antidiagonal_pow_div_factorial, hsgn]
  split_ifs with hd0
  · subst hd0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    congr 1
    rw [← flatMap_cableBlock_deleteArrow (k := Function.update k a 0) (a := a) (by simp)
      (deleteArrow b x)]
    have hcomm : deleteArrow a (deleteArrow b x) = deleteArrow b (deleteArrow a x) := by
      unfold deleteArrow
      rw [List.filter_comm]
    rw [hcomm]
    refine flatMap_cableBlock_congr fun y hy => ?_
    have hya : arrowOf y ≠ a := by
      have := (List.mem_filter.1 (List.mem_of_mem_filter hy)).2
      simpa using this
    simp [hya]
  · rw [zero_pow hd0, zero_div, zero_smul]

/-- Invariance under the third Reidemeister move: exchanging the letters of the three arrows of
a triangle does not change the terms of the expansion. -/
theorem expansionTerm_triangleSwap (n : ℕ) {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {a b c : ι × ℤˣ} (hac : a ≠ c) (h1 : Adjacent x (Sum.inl a) (Sum.inl b))
    (h2 : Adjacent x (Sum.inr a) (Sum.inl c)) (h3 : Adjacent x (Sum.inr b) (Sum.inr c))
    (s1 : a.2 * b.2 =
      orderSign x (Sum.inr a) (Sum.inl c) * orderSign x (Sum.inr b) (Sum.inr c)) :
    expansionTerm n (triangleSwap a b c x) = expansionTerm n x := by
  have ha : a ∈ tails x := by
    rcases h1 with h | h <;> exact mem_tails.2 (h.subset (by simp))
  have hb : b ∈ tails x := by
    rcases h1 with h | h <;> exact mem_tails.2 (h.subset (by simp))
  have hc : c ∈ tails x := by
    rcases h2 with h | h <;> exact mem_tails.2 (h.subset (by simp))
  have hp := triangleSwap_perm hv ha hb hc
  have hs : (tails x).toFinset = ((tails x).toFinset \ {a, b, c}) ∪ {a, b, c} := by
    rw [Finset.sdiff_union_of_subset]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact List.mem_toFinset.2 ha
    · exact List.mem_toFinset.2 hb
    · exact List.mem_toFinset.2 hc
  unfold expansionTerm
  rw [List.toFinset_eq_of_perm _ _ (Perm.tails hp), hs]
  exact expSum_union_congr Finset.sdiff_disjoint Finset.sdiff_disjoint sgn _ _
    (fun k d => (expSum_cable_triangleSwap hv hac h1 h2 h3 s1 k d).symm) n

end WKnot


end

section

/-!
## The expansion of long w-knots by cabling

The terms of the expansion of a signed word (`expansionTerm`, in
`Canon.Lemmas.WKnot.ExpansionTerm`) are invariant under the moves of long w-knot diagrams,
so they define a linear map `expansionMap` from the formal span of long w-knots to the graded
completion of the space of arrow diagrams. This map is universal: on the resolution of a
word with `m` semi-virtual arrows it vanishes in the degrees below `m`, and its term of
degree `m` is the class of the word of the semi-virtual arrows.
-/

namespace WKnot

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The expansion is invariant under the moves of long w-knot diagrams. -/
theorem expansionTerm_eq_of_wMove (n : ℕ) {G G' : LongGaussDiagram} (h : WMove G G') :
    expansionTerm n G.word = expansionTerm n G'.word := by
  rcases h with ⟨a, ha, h, rfl⟩ | ⟨a, ha, b, hb, hab, h1, h2, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, s1, s2, rfl⟩ | ⟨a, ha, b, hb, h, rfl⟩
  · rw [expansionTerm_word_ofWord n (G.valid_word.swapLetters (mem_tails.1 ha)
      (G.valid_word.inr_mem_iff.2 (mem_tails.1 ha))),
      expansionTerm_swapLetters_kink n G.valid_word h]
  · rw [expansionTerm_word_ofWord n ((G.valid_word.deleteArrow a).deleteArrow b),
      expansionTerm_deleteArrow_pair n G.valid_word hab h1 h2]
  · rw [expansionTerm_word_ofWord n (G.valid_word.triangleSwap ha hb hc),
      expansionTerm_triangleSwap n G.valid_word hac h1 h2 h3 s1]
  · rw [expansionTerm_word_ofWord n (G.valid_word.swapLetters (mem_tails.1 ha) (mem_tails.1 hb)),
      expansionTerm_swapLetters_inl n G.valid_word h]

/-- The term of degree `n` of the expansion of a long w-knot. -/
noncomputable def expansionTermKnot (n : ℕ) : LongWKnot → ArrowSpace.degreePart n :=
  Quot.lift (fun G => ⟨expansionTerm n G.word, expansionTerm_mem_degreePart n G.valid_word⟩)
    fun _ _ h => Subtype.ext (expansionTerm_eq_of_wMove n h)

/-- The expansion of a formal combination of long w-knots. -/
noncomputable def expansionFun (y : LongWKnot →₀ ℚ) : ArrowSpace.Completion :=
  fun n => Finsupp.lift (ArrowSpace.degreePart n) ℚ LongWKnot (expansionTermKnot n) y

/-- The term of degree `n` of the expansion of a formal combination is the linear extension
of the term of degree `n` of the expansion of a long w-knot. -/
theorem expansionFun_apply (y : LongWKnot →₀ ℚ) (n : ℕ) :
    expansionFun y n =
      Finsupp.lift (ArrowSpace.degreePart n) ℚ LongWKnot (expansionTermKnot n) y :=
  rfl

/-- The expansion of long w-knots, as a linear map from their formal span to the graded
completion of the space of arrow diagrams. -/
noncomputable def expansionMap : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion where
  toFun := expansionFun
  map_add' y z := ArrowSpace.Completion.ext fun n => by
    rw [ArrowSpace.Completion.add_apply, expansionFun_apply, expansionFun_apply,
      expansionFun_apply, map_add]
  map_smul' c y := ArrowSpace.Completion.ext fun n => by
    rw [RingHom.id_apply, ArrowSpace.Completion.smul_apply, expansionFun_apply,
      expansionFun_apply, map_smul]

/-- The term of degree `n` of `expansionMap` is the linear extension of the term of degree
`n` of the expansion of a long w-knot. -/
theorem expansionMap_apply (y : LongWKnot →₀ ℚ) (n : ℕ) :
    expansionMap y n =
      Finsupp.lift (ArrowSpace.degreePart n) ℚ LongWKnot (expansionTermKnot n) y :=
  rfl

/-- On the long w-knot of a diagram the expansion has the terms of the word of the
diagram. -/
theorem expansionMap_single_mk (G : LongGaussDiagram) (n : ℕ) :
    (expansionMap (Finsupp.single (LongWKnot.mk G) 1) n : ArrowSpace) = expansionTerm n G.word := by
  rw [expansionMap_apply, Finsupp.lift_apply, Finsupp.sum_single_index (by rw [zero_smul]),
    one_smul]
  rfl

/-- On the long w-knot of the diagram of a valid signed word the expansion has the terms of
that word. -/
theorem expansionMap_single_mk_ofWord {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x) (n : ℕ) :
    (expansionMap (Finsupp.single (LongWKnot.mk (LongGaussDiagram.ofWord x)) 1) n : ArrowSpace) =
      expansionTerm n x := by
  rw [expansionMap_single_mk, expansionTerm_word_ofWord n hv]

/-- The expansion of the resolution of a signed word with semi-virtual arrows, degree by
degree: the alternating sum of the expansions of the words in which some of the semi-virtual
arrows are removed. -/
theorem expansionMap_resW_eq {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    (M : Finset (ι × ℤˣ)) (n : ℕ) :
    (expansionMap (resW x M) n : ArrowSpace) =
      ∑ S ∈ M.powerset, ((∏ a ∈ S, sgn a) * ∏ a ∈ M \ S, (-sgn a)) •
        expansionTerm n (eraseArrows (M \ S) x) := by
  have h : (expansionMap (resW x M) n : ArrowSpace) =
      (ArrowSpace.degreePart n).subtype (ArrowSpace.Completion.term n (expansionMap (resW x M))) :=
    rfl
  rw [h]
  unfold resW
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  exact expansionMap_single_mk_ofWord (hv.eraseArrows _) n

/-- Universality of the expansion, below the number of semi-virtual arrows. -/
theorem expansionMap_resW_of_lt {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {M : Finset (ι × ℤˣ)} (hM : ∀ a ∈ M, a ∈ tails x) {n : ℕ} (hn : n < M.card) :
    expansionMap (resW x M) n = 0 :=
  Subtype.ext ((expansionMap_resW_eq hv M n).trans (sum_powerset_expansionTerm_of_lt hM hn))

/-- Universality of the expansion, in the degree equal to the number of semi-virtual arrows:
the term is the class of the word of the semi-virtual arrows. -/
theorem expansionMap_resW_card {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {M : Finset (ι × ℤˣ)} (hM : ∀ a ∈ M, a ∈ tails x) :
    (expansionMap (resW x M) M.card : ArrowSpace) =
      ArrowSpace.ofWord (x.filter fun l => decide (arrowOf l ∈ M)) :=
  (expansionMap_resW_eq hv M M.card).trans (sum_powerset_expansionTerm_card hM)

end WKnot


end
