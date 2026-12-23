import Canon.Lemmas.WKnot.Wheel
import Canon.Lemmas.WKnot.ExpansionTerm
import Canon.Lemmas.WKnot.TriangleMove
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Tactic.Abel

/-!
# The algebra of words of arrow ends

The word calculus behind the structure of the space `𝒜ˢʷ(↑)` of arrow diagrams on a long line.

A word in the letters `Sum.inl i` (the tail of the arrow `i`) and `Sum.inr i` (its head) has a
value in the space of arrow diagrams: its class if the word is valid, zero if it is not. Two
elements of the free algebra on the letters are identified when they have the same value in
every context; the quotient `WKnot.ArrowSpace.SlideAlg` is an algebra in which the relations
TC, RI and 6T of arrow diagrams become identities between products of letters:

* `SlideAlg.T_mul_T`, `SlideAlg.T_mul_H_self`: tails commute, the two ends of an arrow commute;
* `SlideAlg.kink_mul`: an isolated arrow `T a * H a` is central;
* `SlideAlg.headSlide_left`, `SlideAlg.headSlide_right`: the head of an arrow slides across
  the tail of another one up to a commutator of heads (6T and TC);
* `SlideAlg.T_mul_C`, `SlideAlg.T_mul_C_self`, `SlideAlg.C_mul_C`: for the blocks
  `C j i = H j * T i - T i * H j`, tails commute with blocks, the tail of `x` kills the blocks
  `C x m`, and blocks commute.

The value `SlideAlg.eval` is multiplicative on elements without common arrows
(`SlideAlg.eval_mul`), takes an isolated arrow to the arrow `arrowClass` and a closed chain of
blocks to a wheel (`SlideAlg.eval_kink`, `SlideAlg.eval_wheel`).
-/

namespace WKnot

open List

/-! ### Words -/

section Words

variable {ι : Type*}

/-- A concatenation of two words with no arrow in common is valid exactly when the two words
are. -/
theorem valid_append_iff {u v : List (ι ⊕ ι)} (h : Disjoint (arrows u) (arrows v)) :
    Valid (u ++ v) ↔ Valid u ∧ Valid v := by
  have hd : ∀ a, a ∈ arrows u → a ∈ arrows v → False := fun a ha ha' =>
    Set.disjoint_left.1 h ha ha'
  constructor
  · intro huv
    have hh := huv.nodup_heads
    have ht := huv.nodup_tails
    have hp := huv.2
    rw [heads_append] at hh hp
    rw [tails_append] at ht hp
    refine ⟨⟨ht.of_append_left, ?_⟩, ⟨ht.of_append_right, ?_⟩⟩
    · refine (perm_ext_iff_of_nodup hh.of_append_left ht.of_append_left).2 fun a => ?_
      constructor
      · intro ha
        rcases mem_append.1 (hp.subset (mem_append_left _ ha)) with h' | h'
        · exact h'
        · exact (hd a (Or.inr (mem_heads.1 ha)) (Or.inl (mem_tails.1 h'))).elim
      · intro ha
        rcases mem_append.1 (hp.symm.subset (mem_append_left _ ha)) with h' | h'
        · exact h'
        · exact (hd a (Or.inl (mem_tails.1 ha)) (Or.inr (mem_heads.1 h'))).elim
    · refine (perm_ext_iff_of_nodup hh.of_append_right ht.of_append_right).2 fun a => ?_
      constructor
      · intro ha
        rcases mem_append.1 (hp.subset (mem_append_right _ ha)) with h' | h'
        · exact (hd a (Or.inl (mem_tails.1 h')) (Or.inr (mem_heads.1 ha))).elim
        · exact h'
      · intro ha
        rcases mem_append.1 (hp.symm.subset (mem_append_right _ ha)) with h' | h'
        · exact (hd a (Or.inr (mem_heads.1 h')) (Or.inl (mem_tails.1 ha))).elim
        · exact h'
  · rintro ⟨hu, hv⟩
    refine ⟨?_, ?_⟩
    · rw [tails_append]
      refine hu.1.append hv.1 fun a ha ha' => hd a ?_ ?_
      · exact mem_arrows_of_mem_tails ha
      · exact mem_arrows_of_mem_tails ha'
    · rw [tails_append, heads_append]
      exact hu.2.append hv.2

/-- An entry of a list without repetitions occurs neither before nor after itself. -/
theorem not_mem_of_nodup_middle {α : Type*} {x : α} {s t : List α} (h : (s ++ x :: t).Nodup) :
    x ∉ s ∧ x ∉ t := by
  have := (nodup_cons.1 (nodup_middle.1 h)).1
  exact ⟨fun hx => this (mem_append_left _ hx), fun hx => this (mem_append_right _ hx)⟩

variable [DecidableEq ι]

/-- The substitution that removes the head of `a` and puts the word `r` in the place of the
head of `c`. -/
def headSlideSubst (a c : ι) (r : List (ι ⊕ ι)) (x : ι ⊕ ι) : List (ι ⊕ ι) :=
  if x = Sum.inr a then [] else if x = Sum.inr c then r else [x]

/-- The substitution does nothing to a word without the heads of `a` and `c`. -/
theorem flatMap_headSlideSubst_of_not_mem {a c : ι} (r : List (ι ⊕ ι)) {l : List (ι ⊕ ι)}
    (ha : Sum.inr a ∉ l) (hc : Sum.inr c ∉ l) : l.flatMap (headSlideSubst a c r) = l := by
  conv_rhs => rw [← flatMap_singleton' l]
  refine flatMap_congr fun x hx => ?_
  have h1 : x ≠ Sum.inr a := fun e => ha (e ▸ hx)
  have h2 : x ≠ Sum.inr c := fun e => hc (e ▸ hx)
  simp [headSlideSubst, h1, h2]

end Words

/-- A product of differences in a ring, not necessarily commutative, expanded as a signed sum
over the sets of factors in which the second term is taken. -/
theorem prod_map_sub_eq_sum {A ι : Type*} [Ring A] [Algebra ℚ A] [DecidableEq ι] (x y : ι → A) :
    ∀ {l : List ι}, l.Nodup → (l.map fun i => x i - y i).prod =
      ∑ s ∈ l.toFinset.powerset,
        ((-1) ^ s.card : ℚ) • (l.map fun i => if i ∈ s then y i else x i).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons i l ih =>
    intro h
    obtain ⟨hi, hl⟩ := nodup_cons.1 h
    have hi' : i ∉ l.toFinset := by simpa using hi
    rw [map_cons, prod_cons, ih hl, toFinset_cons, Finset.sum_powerset_insert hi', sub_mul,
      Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun s hs => ?_) (Finset.sum_congr rfl fun s hs => ?_)
    · have his : i ∉ s := fun h' => hi' (Finset.mem_powerset.1 hs h')
      rw [map_cons, prod_cons, if_neg his, mul_smul_comm]
    · have his : i ∉ s := fun h' => hi' (Finset.mem_powerset.1 hs h')
      have e : (l.map fun j => if j ∈ insert i s then y j else x j) =
          l.map fun j => if j ∈ s then y j else x j := by
        refine map_congr_left fun j hj => ?_
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [hji]
      rw [map_cons, prod_cons, if_pos (Finset.mem_insert_self i s), e,
        Finset.card_insert_of_notMem his, pow_succ, mul_neg_one, neg_smul, mul_smul_comm]

namespace ArrowSpace

section Classes

variable {ι : Type*} [DecidableEq ι]

/-- The class of a concatenation of two valid words with no arrow in common is the product of
their classes. -/
theorem ofWord_append {u v : List (ι ⊕ ι)} (hu : Valid u) (hv : Valid v)
    (h : Disjoint (arrows u) (arrows v)) : ofWord (u ++ v) = ofWord u * ofWord v := by
  have key := WKnot.juxtapose_ofWord hu hv
  rw [ofWord, ofWord, ofWord, of_mul_of, key]
  have hinj : Set.InjOn (Sum.elim id id : ι ⊕ ι → ι)
      (arrows (u.map (Sum.map Sum.inl Sum.inl) ++ v.map (Sum.map Sum.inr Sum.inr))) := by
    rw [arrows_append]
    rintro x hx y hy e
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      obtain ⟨a, ha, rfl⟩ := arrows_map_subset _ _ hx <;>
      obtain ⟨b, hb, rfl⟩ := arrows_map_subset _ _ hy <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id] at e
    · rw [e]
    · exact (Set.disjoint_left.1 h ha (e ▸ hb)).elim
    · exact (Set.disjoint_left.1 h (e ▸ hb) ha).elim
    · rw [e]
  rw [← ArrowDiagram.ofWord_map (Sum.elim id id) _ hinj]
  congr 2
  rw [map_append, map_map, map_map]
  have e1 : (Sum.map (Sum.elim id id) (Sum.elim id id) ∘ Sum.map Sum.inl Sum.inl :
      ι ⊕ ι → ι ⊕ ι) = id := by
    funext x; cases x <;> rfl
  have e2 : (Sum.map (Sum.elim id id) (Sum.elim id id) ∘ Sum.map Sum.inr Sum.inr :
      ι ⊕ ι → ι ⊕ ι) = id := by
    funext x; cases x <;> rfl
  rw [e1, e2, map_id, map_id]

/-- The 6T relation without the two terms that agree by TC: for a triangle `a`, `b`, `c` of a
valid word, deleting `b` or `a`, before and after the exchange of the two remaining
consecutive letters. -/
theorem ofWord_sixTerm_swap {W : List (ι ⊕ ι)} (hW : Valid W) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: W) (h2 : [Sum.inr a, Sum.inl c] <:+: W)
    (h3 : [Sum.inr b, Sum.inr c] <:+: W) :
    ofWord (deleteArrow b W) + ofWord (deleteArrow a W) =
      ofWord (swapLetters (Sum.inr a) (Sum.inl c) (deleteArrow b W)) +
        ofWord (swapLetters (Sum.inr b) (Sum.inr c) (deleteArrow a W)) := by
  have hab : a ≠ b := by
    obtain ⟨s, t, e⟩ := pair_infix_iff.1 h1
    have := (nodup_pair (e ▸ hW.nodup)).2.2.2.2
    exact fun e' => this (by rw [e'])
  have hbc : b ≠ c := by
    obtain ⟨s, t, e⟩ := pair_infix_iff.1 h3
    have := (nodup_pair (e ▸ hW.nodup)).2.2.2.2
    exact fun e' => this (by rw [e'])
  have key := ofWord_sixTerm hW hac h1 h2 h3
  have n3 : (swapLetters (Sum.inr b) (Sum.inr c) W).Nodup :=
    hW.nodup.map (Equiv.swap _ _).injective
  have n2 : (swapLetters (Sum.inr a) (Sum.inl c)
      (swapLetters (Sum.inr b) (Sum.inr c) W)).Nodup := n3.map (Equiv.swap _ _).injective
  have i2 : [Sum.inr a, Sum.inl c] <:+: swapLetters (Sum.inr b) (Sum.inr c) W :=
    pair_infix_swapLetters h2 (by simp [hab]) (by simp [hac]) (by simp) (by simp)
  have i1 : [Sum.inl a, Sum.inl b] <:+:
      swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) W) :=
    pair_infix_swapLetters (pair_infix_swapLetters h1 (by simp) (by simp) (by simp) (by simp))
      (by simp) (by simp [hac]) (by simp) (by simp [hbc])
  have eC : deleteArrow c (triangleSwap a b c W) =
      swapLetters (Sum.inl a) (Sum.inl b) (deleteArrow c W) := by
    unfold deleteArrow triangleSwap
    rw [filter_swapLetters (by simp [arrowOf, hac, hbc]),
      filter_swapLetters_of_pair n3 (Or.inl i2) (by simp [arrowOf]),
      filter_swapLetters_of_pair hW.nodup (Or.inl h3) (by simp [arrowOf])]
  have eB : deleteArrow b (triangleSwap a b c W) =
      swapLetters (Sum.inr a) (Sum.inl c) (deleteArrow b W) := by
    unfold deleteArrow triangleSwap
    rw [filter_swapLetters_of_pair n2 (Or.inl i1) (by simp [arrowOf]),
      filter_swapLetters (by simp [arrowOf, hab, hbc.symm]),
      filter_swapLetters_of_pair hW.nodup (Or.inl h3) (by simp [arrowOf])]
  have eA : deleteArrow a (triangleSwap a b c W) =
      swapLetters (Sum.inr b) (Sum.inr c) (deleteArrow a W) := by
    unfold deleteArrow triangleSwap
    rw [filter_swapLetters_of_pair n2 (Or.inl i1) (by simp [arrowOf]),
      filter_swapLetters_of_pair n3 (Or.inl i2) (by simp [arrowOf]),
      filter_swapLetters (by simp [arrowOf, hab.symm, hac.symm])]
  have iC : [Sum.inl a, Sum.inl b] <:+: deleteArrow c W :=
    pair_infix_filter h1 (by simp [arrowOf, hac]) (by simp [arrowOf, hbc])
  rw [eC, eB, eA, ofWord_swapLetters_tails (hW.deleteArrow c) iC, add_assoc, add_assoc] at key
  exact add_left_cancel key

/-- The head of an arrow `a` standing right before the tail of an arrow `c` may be moved
across this tail, up to the difference of the two words in which the head of `a` stands next
to the head of `c`, on either side (6T and TC). -/
theorem ofWord_headSlide {w : List (ι ⊕ ι)} (hw : Valid w) {a c : ι} (hac : a ≠ c)
    (h : [Sum.inr a, Sum.inl c] <:+: w) :
    ofWord w + ofWord (w.flatMap (headSlideSubst a c [Sum.inr a, Sum.inr c])) =
      ofWord (swapLetters (Sum.inr a) (Sum.inl c) w) +
        ofWord (w.flatMap (headSlideSubst a c [Sum.inr c, Sum.inr a])) := by
  have hca : c ≠ a := hac.symm
  have hra : Sum.inr a ∈ w := h.subset (by simp)
  have hlc : Sum.inl c ∈ w := h.subset (by simp)
  have hla : Sum.inl a ∈ w := hw.inr_mem_iff.1 hra
  have hrc : Sum.inr c ∈ w := hw.inr_mem_iff.2 hlc
  have hW : Valid (w.flatMap (kinkSubst a c)) := valid_flatMap_kinkSubst hw hla hlc
  have h1 : [Sum.inl (some a), Sum.inl none] <:+: w.flatMap (kinkSubst a c) := by
    obtain ⟨p, q, e⟩ := append_of_mem hla
    refine pair_infix_iff.2 ⟨p.flatMap (kinkSubst a c), q.flatMap (kinkSubst a c), ?_⟩
    rw [e]
    simp [flatMap_append, kinkSubst]
  have h2 : [Sum.inr (some a), Sum.inl (some c)] <:+: w.flatMap (kinkSubst a c) := by
    obtain ⟨p, q, e⟩ := pair_infix_iff.1 h
    refine pair_infix_iff.2 ⟨p.flatMap (kinkSubst a c), q.flatMap (kinkSubst a c), ?_⟩
    rw [e]
    simp [flatMap_append, kinkSubst, hac, hca]
  have h3 : [Sum.inr none, Sum.inr (some c)] <:+: w.flatMap (kinkSubst a c) := by
    obtain ⟨p, q, e⟩ := append_of_mem hrc
    refine pair_infix_iff.2 ⟨p.flatMap (kinkSubst a c), q.flatMap (kinkSubst a c), ?_⟩
    rw [e]
    simp [flatMap_append, kinkSubst]
  have key := ofWord_sixTerm_swap hW (a := some a) (b := none) (c := some c)
    (by simpa using hac) h1 h2 h3
  set g : ι → Option ι := fun b => if b = a then none else some b with hg
  have hginj : Function.Injective g := by
    intro b b' e
    simp only [hg] at e
    split_ifs at e with k1 k2 k2
    · rw [k1, k2]
    · exact Option.some_injective _ e
  have eA : deleteArrow (some a) (w.flatMap (kinkSubst a c)) =
      (w.flatMap (headSlideSubst a c [Sum.inr a, Sum.inr c])).map (Sum.map g g) := by
    rw [deleteArrow_flatMap, map_flatMap]
    refine flatMap_congr fun x _ => ?_
    cases x with
    | inl b =>
      by_cases hb : b = a <;> simp [kinkSubst, headSlideSubst, deleteArrow, arrowOf, hb, hg]
    | inr b =>
      by_cases hb : b = c
      · subst hb
        simp [kinkSubst, headSlideSubst, deleteArrow, arrowOf, hca, hg]
      · by_cases hb' : b = a
        · subst hb'
          simp [kinkSubst, headSlideSubst, deleteArrow, arrowOf, hb]
        · simp [kinkSubst, headSlideSubst, deleteArrow, arrowOf, hb, hb', hg]
  have eA' : swapLetters (Sum.inr none) (Sum.inr (some c))
      ((w.flatMap (headSlideSubst a c [Sum.inr a, Sum.inr c])).map (Sum.map g g)) =
      (w.flatMap (headSlideSubst a c [Sum.inr c, Sum.inr a])).map (Sum.map g g) := by
    unfold swapLetters
    rw [map_map, map_flatMap, map_flatMap]
    refine flatMap_congr fun x _ => ?_
    cases x with
    | inl b =>
      simp [headSlideSubst, Equiv.swap_apply_def]
    | inr b =>
      by_cases hb : b = c
      · subst hb
        simp [headSlideSubst, hca, hg]
      · by_cases hb' : b = a
        · subst hb'
          simp [headSlideSubst]
        · simp [headSlideSubst, Equiv.swap_apply_def, hb, hb', hg]
  have eB := swapLetters_map (f := some) (w := w) (Option.some_injective ι).injOn hra hlc
  simp only [Sum.map_inr, Sum.map_inl] at eB
  rw [deleteArrow_none_flatMap_kinkSubst, eA, eA', eB,
    ofWord_map some _ (Option.some_injective ι).injOn,
    ofWord_map some _ (Option.some_injective ι).injOn,
    ofWord_map g _ hginj.injOn, ofWord_map g _ hginj.injOn] at key
  exact key

end Classes

/-! ### The algebra of words -/

/-- The free algebra on the letters: the tails `Sum.inl i` and the heads `Sum.inr i`. -/
abbrev WordAlg : Type := MonoidAlgebra ℚ (FreeMonoid (ℕ ⊕ ℕ))

/-- The basis element of the free algebra given by a word. -/
noncomputable def wordMon (w : List (ℕ ⊕ ℕ)) : WordAlg :=
  MonoidAlgebra.of ℚ (FreeMonoid (ℕ ⊕ ℕ)) (FreeMonoid.ofList w)

open Classical in
/-- The class of a word in the space of arrow diagrams if the word is valid, and zero if it
is not. -/
noncomputable def wordClass (w : List (ℕ ⊕ ℕ)) : ArrowSpace :=
  if Valid w then ofWord w else 0

/-- The value of a valid word is its class. -/
theorem wordClass_of_valid {w : List (ℕ ⊕ ℕ)} (h : Valid w) : wordClass w = ofWord w :=
  if_pos h

/-- The value of a word that is not valid is zero. -/
theorem wordClass_of_not_valid {w : List (ℕ ⊕ ℕ)} (h : ¬ Valid w) : wordClass w = 0 :=
  if_neg h

/-- The linear map from the free algebra on the letters to the space of arrow diagrams taking
a valid word to its class and every other word to zero. -/
noncomputable def wordEval : WordAlg →ₗ[ℚ] ArrowSpace :=
  (Finsupp.linearCombination ℚ fun w : FreeMonoid (ℕ ⊕ ℕ) => wordClass (FreeMonoid.toList w)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The value of a multiple of a basis element of the free algebra. -/
theorem wordEval_single (m : FreeMonoid (ℕ ⊕ ℕ)) (c : ℚ) :
    wordEval (MonoidAlgebra.single m c) = c • wordClass (FreeMonoid.toList m) := by
  simp [wordEval, Finsupp.linearCombination_single]

/-- The value of the basis element of a word. -/
theorem wordEval_wordMon (w : List (ℕ ⊕ ℕ)) : wordEval (wordMon w) = wordClass w := by
  rw [wordMon, MonoidAlgebra.of_apply, wordEval_single, one_smul, FreeMonoid.toList_ofList]

/-- The basis element of a concatenation is the product of the basis elements. -/
theorem wordMon_append (u v : List (ℕ ⊕ ℕ)) : wordMon (u ++ v) = wordMon u * wordMon v := by
  rw [wordMon, wordMon, wordMon, ← map_mul, FreeMonoid.ofList_append]

/-- Every basis element of the free algebra, with a coefficient, comes from a word. -/
theorem single_eq_smul_wordMon (m : FreeMonoid (ℕ ⊕ ℕ)) (c : ℚ) :
    (MonoidAlgebra.single m c : WordAlg) = c • wordMon (FreeMonoid.toList m) := by
  simp [wordMon, MonoidAlgebra.of_apply]

/-- Two elements of the free algebra are congruent when they have the same value in every
context. -/
def slideCon : RingCon WordAlg where
  r f g := ∀ u v, wordEval (u * f * v) = wordEval (u * g * v)
  iseqv := ⟨fun _ _ _ => rfl, fun h u v => (h u v).symm, fun h h' u v => (h u v).trans (h' u v)⟩
  mul' := by
    intro f f' g g' h h' u v
    have e1 := h u (g * v)
    have e2 := h' (u * f') v
    simp only [mul_assoc] at e1 e2 ⊢
    exact e1.trans e2
  add' := by
    intro f f' g g' h h' u v
    simp only [mul_add, add_mul, map_add, h u v, h' u v]

/-- Two elements of the free algebra are congruent as soon as they have the same value
between any two words. -/
theorem slideCon_of_words {f g : WordAlg}
    (h : ∀ u v : List (ℕ ⊕ ℕ), wordEval (wordMon u * f * wordMon v) =
      wordEval (wordMon u * g * wordMon v)) : slideCon f g := by
  refine map_mul_mul_eq_of_single wordEval f g fun m m' => ?_
  have := h (FreeMonoid.toList m) (FreeMonoid.toList m')
  simpa [wordMon, MonoidAlgebra.of_apply] using this

/-- The algebra of words up to the relations valid in every context. -/
abbrev SlideAlg : Type := slideCon.Quotient

/-- The value of a concatenation of two words with no arrow in common is the product of
their values. -/
theorem wordClass_append {u v : List (ℕ ⊕ ℕ)} (h : Disjoint (arrows u) (arrows v)) :
    wordClass (u ++ v) = wordClass u * wordClass v := by
  by_cases huv : Valid (u ++ v)
  · obtain ⟨hu, hv⟩ := (valid_append_iff h).1 huv
    rw [wordClass_of_valid huv, wordClass_of_valid hu, wordClass_of_valid hv, ofWord_append hu hv h]
  · rw [wordClass_of_not_valid huv]
    by_cases hu : Valid u
    · have hv : ¬ Valid v := fun hv => huv ((valid_append_iff h).2 ⟨hu, hv⟩)
      rw [wordClass_of_not_valid hv, mul_zero]
    · rw [wordClass_of_not_valid hu, zero_mul]

namespace SlideAlg

/-- The class of a word in the algebra of words. -/
noncomputable def word (w : List (ℕ ⊕ ℕ)) : SlideAlg := slideCon.mk' (wordMon w)

/-- The class of a tail in the algebra of words. -/
noncomputable def T (i : ℕ) : SlideAlg := word [Sum.inl i]

/-- The class of a head in the algebra of words. -/
noncomputable def H (i : ℕ) : SlideAlg := word [Sum.inr i]

/-- The block `c_{j → i}`: the head of `j` followed by the tail of `i`, minus the two letters
in the other order. -/
noncomputable def C (j i : ℕ) : SlideAlg := H j * T i - T i * H j

/-- The value of an element of the algebra of words in the space of arrow diagrams. -/
noncomputable def eval : SlideAlg →ₗ[ℚ] ArrowSpace where
  toFun := Quotient.lift (fun f => wordEval f) fun f g h => by simpa using h 1 1
  map_add' := by
    rintro ⟨f⟩ ⟨g⟩
    exact map_add wordEval f g
  map_smul' := by
    rintro c ⟨f⟩
    exact map_smul wordEval c f

/-- The value of the class of an element of the free algebra. -/
theorem eval_mk (f : WordAlg) : eval (slideCon.mk' f) = wordEval f :=
  rfl

/-- The value of the class of a word. -/
theorem eval_word (w : List (ℕ ⊕ ℕ)) : eval (word w) = wordClass w :=
  wordEval_wordMon w

/-- The class of the empty word is the unit. -/
theorem word_nil : word [] = 1 :=
  rfl

/-- The class of a concatenation is the product of the classes. -/
theorem word_append (u v : List (ℕ ⊕ ℕ)) : word (u ++ v) = word u * word v := by
  rw [word, word, word, ← map_mul, wordMon_append]

/-- The class of a word is its first letter times the class of the rest. -/
theorem word_cons (x : ℕ ⊕ ℕ) (w : List (ℕ ⊕ ℕ)) : word (x :: w) = word [x] * word w :=
  word_append [x] w

/-- The class of a concatenation of a list of words is the product of their classes. -/
theorem word_flatMap {α : Type*} (f : α → List (ℕ ⊕ ℕ)) (l : List α) :
    word (l.flatMap f) = (l.map fun i => word (f i)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [flatMap_cons, word_append, ih, map_cons, prod_cons]

/-- The class of a word is the product of its letters. -/
theorem word_eq_prod (w : List (ℕ ⊕ ℕ)) : word w = (w.map (Sum.elim T H)).prod := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [word_cons, ih, map_cons, prod_cons]
    cases x <;> rfl

/-- Every element of the algebra of words is a combination of words. -/
theorem induction_on {P : SlideAlg → Prop} (q : SlideAlg) (word : ∀ w, P (word w))
    (add : ∀ p q, P p → P q → P (p + q)) (smul : ∀ (c : ℚ) p, P p → P (c • p)) : P q := by
  obtain ⟨f, rfl⟩ := slideCon.mk'_surjective q
  induction f using MonoidAlgebra.induction_linear with
  | zero =>
    have := smul 0 _ (word [])
    rwa [zero_smul] at this
  | add x y hx hy =>
    rw [map_add]
    exact add _ _ hx hy
  | single m c =>
    rw [single_eq_smul_wordMon]
    exact smul c _ (word _)

/-- Every diagram is the value of its word. -/
theorem of_eq_eval (D : ArrowDiagram) : ArrowSpace.of D = eval (word D.word) := by
  rw [eval_word, wordClass_of_valid (ArrowDiagram.valid_word D), ofWord,
    ArrowDiagram.ofWord_word]

/-- The elements of the algebra of words that are combinations of words with the letters of
a given list, in any order. -/
noncomputable def lettersSpan (L : List (ℕ ⊕ ℕ)) : Submodule ℚ SlideAlg :=
  Submodule.span ℚ (word '' {w | w ~ L})

/-- The combinations of words with given letters do not depend on the order of the letters. -/
theorem lettersSpan_congr {L L' : List (ℕ ⊕ ℕ)} (h : L ~ L') :
    lettersSpan L = lettersSpan L' := by
  unfold lettersSpan
  congr 2
  ext w
  exact ⟨fun hw => hw.trans h, fun hw => hw.trans h.symm⟩

/-- The class of a word is a combination of words with its letters. -/
theorem word_mem_lettersSpan (w : List (ℕ ⊕ ℕ)) : word w ∈ lettersSpan w :=
  Submodule.subset_span ⟨w, Perm.refl w, rfl⟩

/-- The unit is the class of the word without letters. -/
theorem one_mem_lettersSpan : (1 : SlideAlg) ∈ lettersSpan [] :=
  word_mem_lettersSpan []

/-- A tail is a word with one letter. -/
theorem T_mem_lettersSpan (i : ℕ) : T i ∈ lettersSpan [Sum.inl i] :=
  word_mem_lettersSpan _

/-- A head is a word with one letter. -/
theorem H_mem_lettersSpan (i : ℕ) : H i ∈ lettersSpan [Sum.inr i] :=
  word_mem_lettersSpan _

/-- A product of combinations of words with the letters of `L` and of `L'` is a combination
of words with the letters of `L ++ L'`. -/
theorem mul_mem_lettersSpan {L L' : List (ℕ ⊕ ℕ)} {p q : SlideAlg} (hp : p ∈ lettersSpan L)
    (hq : q ∈ lettersSpan L') : p * q ∈ lettersSpan (L ++ L') := by
  have h : lettersSpan L * lettersSpan L' ≤ lettersSpan (L ++ L') := by
    unfold lettersSpan
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    change word u * word v ∈ _
    rw [← word_append]
    exact Submodule.subset_span ⟨u ++ v, Perm.append hu hv, rfl⟩
  exact h (Submodule.mul_mem_mul hp hq)

/-- A block is a combination of the two words in its two letters. -/
theorem C_mem_lettersSpan (j i : ℕ) : C j i ∈ lettersSpan [Sum.inr j, Sum.inl i] := by
  have h1 := mul_mem_lettersSpan (H_mem_lettersSpan j) (T_mem_lettersSpan i)
  have h2 := mul_mem_lettersSpan (T_mem_lettersSpan i) (H_mem_lettersSpan j)
  rw [singleton_append] at h1 h2
  rw [lettersSpan_congr (Perm.swap (Sum.inr j) (Sum.inl i) [])] at h2
  exact sub_mem h1 h2

/-- Combinations of words whose letters do not form a valid word have value zero. -/
theorem eval_eq_zero_of_not_valid {L : List (ℕ ⊕ ℕ)} (hL : ¬ Valid L) {p : SlideAlg}
    (hp : p ∈ lettersSpan L) : eval p = 0 := by
  refine Submodule.span_induction (p := fun p _ => eval p = 0) ?_ (map_zero _) ?_ ?_ hp
  · rintro _ ⟨w, hw, rfl⟩
    rw [eval_word, wordClass_of_not_valid fun h => hL (h.perm hw)]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

/-- The value is multiplicative on elements with disjoint arrows. -/
theorem eval_mul {L L' : List (ℕ ⊕ ℕ)} (h : Disjoint (arrows L) (arrows L'))
    {p q : SlideAlg} (hp : p ∈ lettersSpan L) (hq : q ∈ lettersSpan L') :
    eval (p * q) = eval p * eval q := by
  refine Submodule.span_induction (p := fun p _ => eval (p * q) = eval p * eval q) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u, hu, rfl⟩
    refine Submodule.span_induction (p := fun q _ => eval (word u * q) = eval (word u) * eval q)
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨v, hv, rfl⟩
      rw [← word_append, eval_word, eval_word, eval_word, wordClass_append]
      rwa [arrows_perm hu, arrows_perm hv]
    · rw [mul_zero, map_zero, mul_zero]
    · intro x y _ _ hx hy
      rw [mul_add, map_add, map_add, mul_add, hx, hy]
    · intro c x _ hx
      rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hx]
  · rw [zero_mul, map_zero, zero_mul]
  · intro x y _ _ hx hy
    rw [add_mul, map_add, map_add, add_mul, hx, hy]
  · intro c x _ hx
    rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The value of a kink is the arrow. -/
theorem eval_kink (x : ℕ) : eval (T x * H x) = arrowClass := by
  have hv : Valid ([Sum.inl x, Sum.inr x] : List (ℕ ⊕ ℕ)) :=
    ⟨by simp, by simp⟩
  have e : T x * H x = word [Sum.inl x, Sum.inr x] := (word_append _ _).symm
  rw [e, eval_word, wordClass_of_valid hv, arrowClass]
  exact ofWord_map (fun _ => x) [Sum.inl 0, Sum.inr 0] (by
    intro a ha b hb _
    simp only [arrows, Set.mem_ofPred_eq, mem_cons, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      not_mem_nil, or_false, false_or, or_self] at ha hb
    rw [ha, hb])

/-- The value of a closed chain of blocks is a wheel. -/
theorem eval_wheel {k : ℕ} (a : Fin k → ℕ) (ha : Function.Injective a) :
    eval ((List.finRange k).map fun i => C (a i) (a (finRotate k i))).prod = wheelClass k := by
  have h1 := prod_map_sub_eq_sum (fun i => H (a i) * T (a (finRotate k i)))
    (fun i => T (a (finRotate k i)) * H (a i)) (List.nodup_finRange k)
  have h2 : (fun i => C (a i) (a (finRotate k i))) =
      fun i => H (a i) * T (a (finRotate k i)) - T (a (finRotate k i)) * H (a i) := rfl
  rw [h2, h1, map_sum, wheelClass, List.toFinset_finRange, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hv : Valid (wheelWord k s) := by
    have ht : tails (wheelWord k s) = (List.finRange k).map (finRotate k) := by
      unfold wheelWord
      rw [tails_flatMap, ← List.flatMap_singleton' ((List.finRange k).map (finRotate k)),
        List.flatMap_map]
      refine List.flatMap_congr fun i _ => ?_
      split_ifs <;> rfl
    have hh : heads (wheelWord k s) = List.finRange k := by
      unfold wheelWord
      rw [heads_flatMap]
      conv_rhs => rw [← List.flatMap_singleton' (List.finRange k)]
      refine List.flatMap_congr fun i _ => ?_
      split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · rw [ht]
      exact (List.nodup_finRange k).map (finRotate k).injective
    · rw [ht, hh]
      refine (List.perm_ext_iff_of_nodup (List.nodup_finRange k)
        ((List.nodup_finRange k).map (finRotate k).injective)).2 fun i => ?_
      simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
      exact ⟨(finRotate k).symm i, (finRotate k).apply_symm_apply i⟩
  have e : ((List.finRange k).map fun i => if i ∈ s then T (a (finRotate k i)) * H (a i)
      else H (a i) * T (a (finRotate k i))).prod = word ((wheelWord k s).map (Sum.map a a)) := by
    rw [wheelWord, List.map_flatMap, word_flatMap]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    split_ifs
    · exact (word_append _ _).symm
    · exact (word_append _ _).symm
  rw [map_smul, e, eval_word, wordClass_of_valid (hv.map_injOn ha.injOn),
    ofWord_map a _ ha.injOn]

/-! ### Relations -/

/-- Two elements of the free algebra have the same class in the algebra of words as soon as
they have the same value between any two words. -/
theorem mk_eq_mk {f g : WordAlg}
    (h : ∀ u v : List (ℕ ⊕ ℕ), wordEval (wordMon u * f * wordMon v) =
      wordEval (wordMon u * g * wordMon v)) : slideCon.mk' f = slideCon.mk' g :=
  (RingCon.eq slideCon).2 (slideCon_of_words h)

/-- Two rearrangements of a word have the same class in the algebra of words as soon as they
have the same class in every context that makes them valid. -/
theorem word_eq_word {w w' : List (ℕ ⊕ ℕ)} (hp : w' ~ w)
    (h : ∀ u v, Valid (u ++ w ++ v) → ofWord (u ++ w ++ v) = ofWord (u ++ w' ++ v)) :
    word w = word w' := by
  refine mk_eq_mk fun u v => ?_
  rw [← wordMon_append, ← wordMon_append, ← wordMon_append, ← wordMon_append, wordEval_wordMon,
    wordEval_wordMon]
  by_cases hv : Valid (u ++ w ++ v)
  · have hv' : Valid (u ++ w' ++ v) := hv.perm ((hp.symm.append_left u).append_right v)
    rw [wordClass_of_valid hv, wordClass_of_valid hv', h u v hv]
  · have hv' : ¬ Valid (u ++ w' ++ v) := fun h' =>
      hv (h'.perm ((hp.append_left u).append_right v))
    rw [wordClass_of_not_valid hv, wordClass_of_not_valid hv']

/-- A relation between four rearrangements of a word holds in the algebra of words as soon
as it holds in every context that makes them valid. -/
theorem word_add_word_eq {w₁ w₂ w₃ w₄ : List (ℕ ⊕ ℕ)} (h₂ : w₂ ~ w₁) (h₃ : w₃ ~ w₁)
    (h₄ : w₄ ~ w₁)
    (h : ∀ u v, Valid (u ++ w₁ ++ v) → ofWord (u ++ w₁ ++ v) + ofWord (u ++ w₂ ++ v) =
      ofWord (u ++ w₃ ++ v) + ofWord (u ++ w₄ ++ v)) :
    word w₁ + word w₂ = word w₃ + word w₄ := by
  have e : ∀ x y : List (ℕ ⊕ ℕ), word x + word y = slideCon.mk' (wordMon x + wordMon y) :=
    fun x y => (map_add _ _ _).symm
  rw [e, e]
  refine mk_eq_mk fun u v => ?_
  simp only [mul_add, add_mul, ← wordMon_append, map_add, wordEval_wordMon]
  have hperm : ∀ {x : List (ℕ ⊕ ℕ)}, x ~ w₁ → (u ++ w₁ ++ v) ~ (u ++ x ++ v) := fun hx =>
    (hx.symm.append_left u).append_right v
  by_cases hv : Valid (u ++ w₁ ++ v)
  · rw [wordClass_of_valid hv, wordClass_of_valid (hv.perm (hperm h₂)),
      wordClass_of_valid (hv.perm (hperm h₃)), wordClass_of_valid (hv.perm (hperm h₄)), h u v hv]
  · rw [wordClass_of_not_valid hv,
      wordClass_of_not_valid fun h' => hv (h'.perm (hperm h₂).symm),
      wordClass_of_not_valid fun h' => hv (h'.perm (hperm h₃).symm),
      wordClass_of_not_valid fun h' => hv (h'.perm (hperm h₄).symm)]

/-- (a), TC: tails commute. -/
theorem T_mul_T (a b : ℕ) : T a * T b = T b * T a := by
  have key : word [Sum.inl a, Sum.inl b] = word [Sum.inl b, Sum.inl a] := by
    refine word_eq_word (Perm.swap _ _ _) fun u v hv => ?_
    simp only [append_assoc, cons_append, nil_append] at hv ⊢
    exact ofWord_swap_tails hv
  exact ((word_append _ _).symm.trans key).trans (word_append _ _)

/-- (a), RI: the two ends of an arrow commute. -/
theorem T_mul_H_self (a : ℕ) : T a * H a = H a * T a := by
  have key : word [Sum.inl a, Sum.inr a] = word [Sum.inr a, Sum.inl a] := by
    refine word_eq_word (Perm.swap _ _ _) fun u v hv => ?_
    simp only [append_assoc, cons_append, nil_append] at hv ⊢
    exact ofWord_swap_kink hv
  exact ((word_append _ _).symm.trans key).trans (word_append _ _)

/-- A kink commutes with every tail. -/
theorem kink_mul_T (a y : ℕ) : T a * H a * T y = T y * (T a * H a) := by
  have key : word [Sum.inl a, Sum.inr a, Sum.inl y] = word [Sum.inl y, Sum.inl a, Sum.inr a] := by
    refine word_eq_word ?_ fun u v hv => ?_
    · exact (perm_middle (l₁ := [Sum.inl a, Sum.inr a]) (a := Sum.inl y) (l₂ := [])).symm
    · simp only [append_assoc, cons_append, nil_append] at hv ⊢
      exact ofWord_kink_tail hv
  have e1 : T a * H a * T y = word [Sum.inl a, Sum.inr a, Sum.inl y] := by
    rw [word_cons, word_cons (Sum.inr a), ← mul_assoc]
    rfl
  have e2 : T y * (T a * H a) = word [Sum.inl y, Sum.inl a, Sum.inr a] := by
    rw [word_cons, word_cons (Sum.inl a)]
    rfl
  rw [e1, e2, key]

/-- HS on the left for words: the head of `a` crosses the tail of `c` up to the commutator of
the heads of `a` and `c` at the head of `c`, which stands to the right. -/
theorem headSlide_left_word (a c : ℕ) (M : List (ℕ ⊕ ℕ)) :
    word (Sum.inr a :: Sum.inl c :: (M ++ [Sum.inr c])) +
        word (Sum.inl c :: (M ++ [Sum.inr a, Sum.inr c])) =
      word (Sum.inl c :: Sum.inr a :: (M ++ [Sum.inr c])) +
        word (Sum.inl c :: (M ++ [Sum.inr c, Sum.inr a])) := by
  refine word_add_word_eq ?_ ?_ ?_ fun u v hv => ?_
  · exact ((perm_middle (l₁ := M) (a := Sum.inr a) (l₂ := [Sum.inr c])).cons _).trans
      (Perm.swap _ _ _)
  · exact Perm.swap _ _ _
  · have e : M ++ [Sum.inr c, Sum.inr a] = (M ++ [Sum.inr c]) ++ [Sum.inr a] := by simp
    rw [e]
    exact ((perm_append_singleton _ _).cons _).trans (Perm.swap _ _ _)
  · have e0 : u ++ (Sum.inr a :: Sum.inl c :: (M ++ [Sum.inr c])) ++ v =
        u ++ Sum.inr a :: Sum.inl c :: (M ++ Sum.inr c :: v) := by simp
    rw [e0] at hv
    have hn := hv.nodup
    obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hn
    have hac : a ≠ c := fun e => h3 (by simp [e])
    have hn' : ((u ++ Sum.inr a :: Sum.inl c :: M) ++ Sum.inr c :: v).Nodup := by
      simpa using hn
    obtain ⟨h5, h6⟩ := not_mem_of_nodup_middle hn'
    have key := ofWord_headSlide hv hac (pair_infix_iff.2 ⟨u, _, rfl⟩)
    rw [swapLetters_pair h1 h2 h3 h4] at key
    have f1 : ∀ r, (u ++ Sum.inr a :: Sum.inl c :: (M ++ Sum.inr c :: v)).flatMap
        (headSlideSubst a c r) = u ++ Sum.inl c :: (M ++ r ++ v) := by
      intro r
      rw [flatMap_append, flatMap_cons, flatMap_cons, flatMap_append, flatMap_cons,
        flatMap_headSlideSubst_of_not_mem r h1 fun h => h5 (mem_append_left _ h),
        flatMap_headSlideSubst_of_not_mem r (fun h => h3 (mem_append_left _ h))
          fun h => h5 (mem_append_right _ (by simp [h])),
        flatMap_headSlideSubst_of_not_mem r (fun h => h3 (mem_append_right _ (by simp [h]))) h6]
      simp [headSlideSubst, hac.symm]
    rw [f1, f1] at key
    simpa using key

/-- HS on the right for words: the same with the head of `c` standing to the left. -/
theorem headSlide_right_word (a c : ℕ) (M : List (ℕ ⊕ ℕ)) :
    word (Sum.inr c :: (M ++ [Sum.inr a, Sum.inl c])) +
        word (Sum.inr a :: Sum.inr c :: (M ++ [Sum.inl c])) =
      word (Sum.inr c :: (M ++ [Sum.inl c, Sum.inr a])) +
        word (Sum.inr c :: Sum.inr a :: (M ++ [Sum.inl c])) := by
  refine word_add_word_eq ?_ ?_ ?_ fun u v hv => ?_
  · refine (Perm.swap _ _ _).trans (Perm.cons _ ?_)
    exact (perm_middle (l₁ := M) (a := Sum.inr a) (l₂ := [Sum.inl c])).symm
  · exact Perm.cons _ (Perm.append_left _ (Perm.swap _ _ _))
  · refine Perm.cons _ ?_
    exact (perm_middle (l₁ := M) (a := Sum.inr a) (l₂ := [Sum.inl c])).symm
  · have e0 : u ++ (Sum.inr c :: (M ++ [Sum.inr a, Sum.inl c])) ++ v =
        (u ++ Sum.inr c :: M) ++ Sum.inr a :: Sum.inl c :: v := by simp
    rw [e0] at hv
    have hn := hv.nodup
    obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hn
    have hac : a ≠ c := fun e => h1 (by simp [e])
    have hn' : (u ++ Sum.inr c :: (M ++ Sum.inr a :: Sum.inl c :: v)).Nodup := by
      simpa using hn
    obtain ⟨h5, h6⟩ := not_mem_of_nodup_middle hn'
    have key := ofWord_headSlide hv hac (pair_infix_iff.2 ⟨_, v, rfl⟩)
    rw [swapLetters_pair h1 h2 h3 h4] at key
    have f1 : ∀ r, ((u ++ Sum.inr c :: M) ++ Sum.inr a :: Sum.inl c :: v).flatMap
        (headSlideSubst a c r) = u ++ r ++ M ++ Sum.inl c :: v := by
      intro r
      rw [flatMap_append, flatMap_append, flatMap_cons, flatMap_cons, flatMap_cons,
        flatMap_headSlideSubst_of_not_mem r (fun h => h1 (mem_append_left _ h)) h5,
        flatMap_headSlideSubst_of_not_mem r (fun h => h1 (mem_append_right _ (by simp [h])))
          fun h => h6 (mem_append_left _ h),
        flatMap_headSlideSubst_of_not_mem r h3 fun h => h6 (mem_append_right _ (by simp [h]))]
      simp [headSlideSubst, hac.symm]
    rw [f1, f1] at key
    simpa using key

/-- Two arrows forming a two-cycle may exchange their names. -/
theorem two_cycle (i j : ℕ) : T i * H j * H i * T j = T j * H i * H j * T i := by
  have key : word [Sum.inl i, Sum.inr j, Sum.inr i, Sum.inl j] =
      word [Sum.inl j, Sum.inr i, Sum.inr j, Sum.inl i] := by
    refine word_eq_word (reverse_perm [Sum.inl i, Sum.inr j, Sum.inr i, Sum.inl j])
      fun u v hv => ?_
    have hn := hv.nodup
    rw [append_assoc, nodup_append] at hn
    obtain ⟨-, hn2, hn3⟩ := hn
    rw [nodup_append] at hn2
    obtain ⟨hm, -, hn4⟩ := hn2
    have hij : i ≠ j := fun e => by simp [e] at hm
    have hfix : ∀ l : List (ℕ ⊕ ℕ),
        (∀ x ∈ l, x ∉ [Sum.inl i, Sum.inr j, Sum.inr i, Sum.inl j]) →
        l.map (Sum.map (Equiv.swap i j) (Equiv.swap i j)) = l := by
      intro l hl
      conv_rhs => rw [← map_id l]
      refine map_congr_left fun x hx => ?_
      have hxm := hl x hx
      cases x with
      | inl b =>
        have hbi : b ≠ i := fun e => hxm (by simp [e])
        have hbj : b ≠ j := fun e => hxm (by simp [e])
        simp [Equiv.swap_apply_of_ne_of_ne hbi hbj]
      | inr b =>
        have hbi : b ≠ i := fun e => hxm (by simp [e])
        have hbj : b ≠ j := fun e => hxm (by simp [e])
        simp [Equiv.swap_apply_of_ne_of_ne hbi hbj]
    have hu : u.map (Sum.map (Equiv.swap i j) (Equiv.swap i j)) = u :=
      hfix u fun x hx hx' => hn3 x hx x (mem_append_left _ hx') rfl
    have hv' : v.map (Sum.map (Equiv.swap i j) (Equiv.swap i j)) = v :=
      hfix v fun x hx hx' => hn4 x hx' x hx rfl
    have := ofWord_map (Equiv.swap i j) (u ++ [Sum.inl i, Sum.inr j, Sum.inr i, Sum.inl j] ++ v)
      (Equiv.injective _).injOn
    rw [map_append, map_append, hu, hv'] at this
    rw [← this]
    simp
  have e1 : T i * H j * H i * T j = word [Sum.inl i, Sum.inr j, Sum.inr i, Sum.inl j] := by
    rw [word_cons, word_cons (Sum.inr j), word_cons (Sum.inr i)]
    simp only [mul_assoc]
    rfl
  have e2 : T j * H i * H j * T i = word [Sum.inl j, Sum.inr i, Sum.inr j, Sum.inl i] := by
    rw [word_cons, word_cons (Sum.inr i), word_cons (Sum.inr j)]
    simp only [mul_assoc]
    rfl
  rw [e1, e2, key]

/-- HS on the left: the head of `a` crosses the tail of `c` up to the commutator of the heads
of `a` and `c` at the head of `c`, which stands to the right. -/
theorem headSlide_left (a c : ℕ) (m : SlideAlg) :
    H a * T c * m * H c + T c * m * (H a * H c) =
      T c * H a * m * H c + T c * m * (H c * H a) := by
  induction m using SlideAlg.induction_on with
  | word M =>
    have key := headSlide_left_word a c M
    have e1 : H a * T c * word M * H c = word (Sum.inr a :: Sum.inl c :: (M ++ [Sum.inr c])) := by
      rw [word_cons, word_cons (Sum.inl c), word_append]
      simp only [mul_assoc]
      rfl
    have e2 : T c * word M * (H a * H c) = word (Sum.inl c :: (M ++ [Sum.inr a, Sum.inr c])) := by
      rw [word_cons, word_append, word_cons (Sum.inr a)]
      simp only [mul_assoc]
      rfl
    have e3 : T c * H a * word M * H c = word (Sum.inl c :: Sum.inr a :: (M ++ [Sum.inr c])) := by
      rw [word_cons, word_cons (Sum.inr a), word_append]
      simp only [mul_assoc]
      rfl
    have e4 : T c * word M * (H c * H a) = word (Sum.inl c :: (M ++ [Sum.inr c, Sum.inr a])) := by
      rw [word_cons, word_append, word_cons (Sum.inr c)]
      simp only [mul_assoc]
      rfl
    rw [e1, e2, e3, e4, key]
  | add p q hp hq =>
    simp only [mul_add, add_mul]
    rw [add_add_add_comm, hp, hq, add_add_add_comm]
  | smul r p hp =>
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, hp]

/-- HS on the right: the same with the head of `c` standing to the left. -/
theorem headSlide_right (a c : ℕ) (m : SlideAlg) :
    H c * m * (H a * T c) + H a * H c * m * T c =
      H c * m * (T c * H a) + H c * H a * m * T c := by
  induction m using SlideAlg.induction_on with
  | word M =>
    have key := headSlide_right_word a c M
    have e1 : H c * word M * (H a * T c) = word (Sum.inr c :: (M ++ [Sum.inr a, Sum.inl c])) := by
      rw [word_cons, word_append, word_cons (Sum.inr a)]
      simp only [mul_assoc]
      rfl
    have e2 : H a * H c * word M * T c = word (Sum.inr a :: Sum.inr c :: (M ++ [Sum.inl c])) := by
      rw [word_cons, word_cons (Sum.inr c), word_append]
      simp only [mul_assoc]
      rfl
    have e3 : H c * word M * (T c * H a) = word (Sum.inr c :: (M ++ [Sum.inl c, Sum.inr a])) := by
      rw [word_cons, word_append, word_cons (Sum.inl c)]
      simp only [mul_assoc]
      rfl
    have e4 : H c * H a * word M * T c = word (Sum.inr c :: Sum.inr a :: (M ++ [Sum.inl c])) := by
      rw [word_cons, word_cons (Sum.inr a), word_append]
      simp only [mul_assoc]
      rfl
    rw [e1, e2, e3, e4, key]
  | add p q hp hq =>
    simp only [mul_add, add_mul]
    rw [add_add_add_comm, hp, hq, add_add_add_comm]
  | smul r p hp =>
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, hp]

/-- HS on the left, for a block. -/
theorem C_mul_mul_H (a c : ℕ) (m : SlideAlg) :
    C a c * m * H c = T c * m * (H c * H a - H a * H c) := by
  unfold C
  rw [sub_mul, sub_mul, mul_sub, sub_eq_sub_iff_add_eq_add, headSlide_left, add_comm]

/-- HS on the right, for a block. -/
theorem H_mul_mul_C (a c : ℕ) (m : SlideAlg) :
    H c * m * C a c = (H c * H a - H a * H c) * m * T c := by
  unfold C
  rw [mul_sub, sub_mul, sub_mul, sub_eq_sub_iff_add_eq_add, headSlide_right, add_comm]

/-- An element of the algebra of words is zero as soon as its value between any two words
is zero. -/
theorem eq_zero_of_eval_eq_zero {q : SlideAlg}
    (h : ∀ u v : List (ℕ ⊕ ℕ), eval (word u * q * word v) = 0) : q = 0 := by
  obtain ⟨f, rfl⟩ := slideCon.mk'_surjective q
  rw [← map_zero slideCon.mk']
  refine mk_eq_mk fun u v => ?_
  have := h u v
  rw [word, word, ← map_mul, ← map_mul, eval_mk] at this
  rw [this, mul_zero, zero_mul, map_zero]

/-- A combination of words with the tail but not the head of an arrow `x` is zero as soon as
it is killed by the head of `x` put anywhere to its right or to its left. -/
theorem eq_zero_of_mul_H {L : List (ℕ ⊕ ℕ)} {x : ℕ} (hx : Sum.inl x ∈ L) (hx' : Sum.inr x ∉ L)
    {q : SlideAlg} (hq : q ∈ lettersSpan L) (h1 : ∀ m, q * m * H x = 0)
    (h2 : ∀ m, H x * m * q = 0) : q = 0 := by
  refine eq_zero_of_eval_eq_zero fun u v => ?_
  by_cases hv : Valid (u ++ L ++ v)
  · have hmem : Sum.inr x ∈ u ++ L ++ v := hv.inr_mem_iff.2 (by simp [hx])
    have : Sum.inr x ∈ u ∨ Sum.inr x ∈ v := by simpa [hx'] using hmem
    rcases this with hu | hv'
    · obtain ⟨u₁, u₂, rfl⟩ := append_of_mem hu
      have e : word (u₁ ++ Sum.inr x :: u₂) * q * word v =
          word u₁ * (H x * word u₂ * q) * word v := by
        rw [word_append, word_cons]
        simp only [mul_assoc]
        rfl
      rw [e, h2, mul_zero, zero_mul, map_zero]
    · obtain ⟨v₁, v₂, rfl⟩ := append_of_mem hv'
      have e : word u * q * word (v₁ ++ Sum.inr x :: v₂) =
          word u * (q * word v₁ * H x) * word v₂ := by
        rw [word_append, word_cons]
        simp only [mul_assoc]
        rfl
      rw [e, h1, mul_zero, zero_mul, map_zero]
  · exact eval_eq_zero_of_not_valid hv (mul_mem_lettersSpan (mul_mem_lettersSpan
      (word_mem_lettersSpan u) hq) (word_mem_lettersSpan v))

/-- A kink commutes with every head. -/
theorem kink_mul_H (c a : ℕ) : T c * H c * H a = H a * (T c * H c) := by
  have h := H_mul_mul_C a c 1
  simp only [C, mul_one, mul_sub, sub_mul, ← mul_assoc] at h
  have h' : H c * T c * H a = H a * H c * T c := sub_right_injective h
  rw [T_mul_H_self, h', mul_assoc]

/-- (b): a kink is central. -/
theorem kink_mul (a : ℕ) (q : SlideAlg) : T a * H a * q = q * (T a * H a) := by
  induction q using SlideAlg.induction_on with
  | word w =>
    induction w with
    | nil => rw [word_nil, mul_one, one_mul]
    | cons x w ih =>
      have hx : T a * H a * word [x] = word [x] * (T a * H a) := by
        cases x with
        | inl y => exact kink_mul_T a y
        | inr y => exact kink_mul_H a y
      rw [word_cons, ← mul_assoc, hx, mul_assoc, ih, mul_assoc]
  | add p q hp hq => rw [mul_add, add_mul, hp, hq]
  | smul r p hp => rw [mul_smul_comm, smul_mul_assoc, hp]

/-- (d): a tail kills the blocks starting at its head. -/
theorem T_mul_C_self (x m : ℕ) : T x * C x m = 0 := by
  unfold C
  rw [mul_sub, ← mul_assoc, ← mul_assoc, kink_mul_T, T_mul_T x m, mul_assoc, sub_self]

/-- (c): a tail commutes with a block. -/
theorem T_mul_C (x j i : ℕ) : T x * C j i = C j i * T x := by
  by_cases hxj : x = j
  · subst hxj
    rw [T_mul_C_self]
    unfold C
    rw [sub_mul, mul_assoc, T_mul_T i x, ← mul_assoc, ← T_mul_H_self, kink_mul_T, mul_assoc (T i),
      ← T_mul_H_self, sub_self]
  · have hstar : T x * C j i - C j i * T x = T i * C j x - C j x * T i := by
      simp only [C, mul_sub, sub_mul, ← mul_assoc]
      rw [T_mul_T x i, mul_assoc (H j) (T i) (T x), T_mul_T i x, ← mul_assoc]
      abel
    refine sub_eq_zero.1 (eq_zero_of_mul_H (L := [Sum.inl x, Sum.inr j, Sum.inl i]) (x := x)
      (by simp) (by simp [hxj]) ?_ ?_ ?_)
    · have h1 := mul_mem_lettersSpan (T_mem_lettersSpan x) (C_mem_lettersSpan j i)
      have h2 := mul_mem_lettersSpan (C_mem_lettersSpan j i) (T_mem_lettersSpan x)
      rw [singleton_append] at h1
      rw [lettersSpan_congr (perm_append_singleton (Sum.inl x) [Sum.inr j, Sum.inl i])] at h2
      exact sub_mem h1 h2
    · intro m
      rw [hstar, sub_mul, sub_mul, mul_assoc (T i), mul_assoc (T i), C_mul_mul_H j x m,
        mul_assoc (C j x) (T i) m, C_mul_mul_H j x (T i * m)]
      simp only [← mul_assoc]
      rw [T_mul_T i x, sub_self]
    · intro m
      rw [hstar, mul_sub, ← mul_assoc, ← mul_assoc, mul_assoc (H x) m (T i),
        H_mul_mul_C j x (m * T i), H_mul_mul_C j x m]
      simp only [mul_assoc]
      rw [T_mul_T i x, sub_self]

/-- Blocks commute when the arrow at the tail of the first one has its head in neither. -/
theorem C_mul_C_of_ne {j i l m : ℕ} (hij : i ≠ j) (hil : i ≠ l) :
    C j i * C l m = C l m * C j i := by
  refine sub_eq_zero.1 (eq_zero_of_mul_H (L := [Sum.inr j, Sum.inl i, Sum.inr l, Sum.inl m])
    (x := i) (by simp) (by simp [hij, hil]) ?_ ?_ ?_)
  · have h1 := mul_mem_lettersSpan (C_mem_lettersSpan j i) (C_mem_lettersSpan l m)
    have h2 := mul_mem_lettersSpan (C_mem_lettersSpan l m) (C_mem_lettersSpan j i)
    rw [lettersSpan_congr perm_append_comm] at h2
    rw [cons_append, cons_append, nil_append] at h1 h2
    exact sub_mem h1 h2
  · intro μ
    rw [sub_mul, sub_mul, mul_assoc (C j i), C_mul_mul_H j i (C l m * μ), mul_assoc (C l m),
      mul_assoc (C l m), C_mul_mul_H j i μ]
    simp only [← mul_assoc]
    rw [T_mul_C i l m, sub_self]
  · intro μ
    rw [mul_sub, ← mul_assoc, ← mul_assoc, H_mul_mul_C j i μ, mul_assoc (H i) μ (C l m),
      H_mul_mul_C j i (μ * C l m)]
    simp only [mul_assoc]
    rw [T_mul_C i l m, sub_self]

/-- In the product of the two blocks of a two-cycle, the word with two heads followed by
tails is a product of two isolated arrows. -/
theorem two_cycle_aux₁ (i j : ℕ) : H j * T i * (H i * T j) = T i * H i * (T j * H j) := by
  rw [← mul_assoc, mul_assoc (H j) (T i) (H i), ← kink_mul i (H j), mul_assoc, ← T_mul_H_self j]

/-- In the product of the two blocks of a two-cycle, the word with the two tails in the
middle is a product of two isolated arrows. -/
theorem two_cycle_aux₂ (i j : ℕ) : H j * T i * (T j * H i) = T i * H i * (T j * H j) := by
  rw [← mul_assoc, mul_assoc (H j) (T i) (T j), T_mul_T i j, ← mul_assoc, mul_assoc,
    ← T_mul_H_self j, kink_mul j (T i * H i)]

/-- In the product of the two blocks of a two-cycle, the word with a head followed by its
tail in the middle is a product of two isolated arrows. -/
theorem two_cycle_aux₃ (i j : ℕ) : T i * H j * (T j * H i) = T i * H i * (T j * H j) := by
  rw [← mul_assoc, mul_assoc (T i) (H j) (T j), ← T_mul_H_self j, ← kink_mul j (T i), mul_assoc,
    kink_mul j (T i * H i)]

/-- The two blocks of a two-cycle commute. -/
theorem C_mul_C_two_cycle (i j : ℕ) : C j i * C i j = C i j * C j i := by
  unfold C
  simp only [mul_sub, sub_mul]
  rw [two_cycle_aux₁ i j, two_cycle_aux₂ i j, two_cycle_aux₃ i j, two_cycle_aux₁ j i,
    two_cycle_aux₂ j i, two_cycle_aux₃ j i, kink_mul j (T i * H i)]
  simp only [← mul_assoc]
  rw [two_cycle i j]

/-- The block of an arrow with itself vanishes (RI). -/
theorem C_self (i : ℕ) : C i i = 0 := by
  unfold C
  rw [T_mul_H_self, sub_self]

/-- (e): blocks commute. -/
theorem C_mul_C (j i l m : ℕ) : C j i * C l m = C l m * C j i := by
  by_cases hij : i = j
  · subst hij
    rw [C_self, zero_mul, mul_zero]
  by_cases hlm : m = l
  · subst hlm
    rw [C_self, zero_mul, mul_zero]
  by_cases hil : i = l
  · by_cases hmj : m = j
    · subst hil hmj
      exact C_mul_C_two_cycle i m
    · exact (C_mul_C_of_ne hlm hmj).symm
  · exact C_mul_C_of_ne hij hil

end SlideAlg

end ArrowSpace

end WKnot
