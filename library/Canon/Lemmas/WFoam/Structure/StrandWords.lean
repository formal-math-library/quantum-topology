import Canon.Lemmas.WFoam.StrandMap.Lift

/-!
# Classes of tuples of strand words

To compute in the algebra `𝒜ˢʷ(↑ₙ)` of arrow diagrams on strands it is convenient to allow any
natural numbers as labels of the arrows and to multiply tuples of words strand by strand
without shifting labels. A tuple of words is *complete* when no end occurs twice and every
arrow that occurs has both its ends; the class of such a tuple is the class of the diagram
obtained by numbering its arrows, and the class of every other tuple is zero. Extended linearly
to the monoid algebra of tuples of words, this class map turns the relations TC, RI and 4T into
identities between expressions in an associative algebra.

## Main results

* `WFoamB.StrandWords.wordClass`: the class of a tuple of words.
* `WFoamB.StrandWords.wordClass_eq_of_rename`: any numbering of the arrows gives the class.
* `WFoamB.StrandWords.wordClass_fourT`, `wordClass_tc`, `wordClass_ri`: the relations on a
  complete tuple of words.
* `WFoamB.StrandWords.wordClass_mul`: the product of two tuples without common labels.
-/

namespace WFoamB

open StrandDiagram

namespace StrandWords

variable {n : ℕ}

/-- An arrow end: `Sum.inl a` is the tail, `Sum.inr a` the head of the arrow `a`. -/
abbrev Letter : Type := ℕ ⊕ ℕ

/-- The monoid of tuples of words on `n` strands, multiplied strand by strand. -/
abbrev Words (n : ℕ) : Type := Fin n → FreeMonoid Letter

/-- The list of the letters on each strand of a tuple of words. -/
def toLists (w : Words n) : Fin n → List Letter := fun i => FreeMonoid.toList (w i)

/-- All the letters of a tuple of words. -/
def letters (w : Words n) : List Letter := ArrowWord.ends (toLists w)

/-- A tuple of words is complete when no end occurs twice and every arrow has both ends. -/
def Complete (w : Words n) : Prop :=
  (letters w).Nodup ∧ ∀ a, Sum.inl a ∈ letters w ↔ Sum.inr a ∈ letters w

/-- The labels of the arrows of a tuple of words, in the order of their tails. -/
def labels (w : Words n) : List ℕ := (letters w).filterMap Sum.getLeft?

/-- The number given to a label. -/
def number (w : Words n) (a : ℕ) : ℕ := (labels w).idxOf a

theorem mem_labels {w : Words n} {a : ℕ} : a ∈ labels w ↔ Sum.inl a ∈ letters w := by
  rw [labels, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl b => cases h; exact hx
    | inr b => cases h
  · exact fun h => ⟨_, h, rfl⟩

theorem nodup_labels {w : Words n} (h : Complete w) : (labels w).Nodup := by
  refine List.Nodup.filterMap ?_ h.1
  intro a a' b hb hb'
  cases a <;> cases a' <;> simp_all

theorem Complete.elim_mem {w : Words n} (h : Complete w) {x : Letter} (hx : x ∈ letters w) :
    Sum.elim id id x ∈ labels w := by
  rw [mem_labels]
  cases x with
  | inl a => exact hx
  | inr a => exact (h.2 a).2 hx

theorem letters_rename (σ : ℕ → ℕ) (w : Fin n → List Letter) :
    ArrowWord.ends (ArrowWord.rename σ w) = (ArrowWord.ends w).map (Sum.map σ σ) := by
  unfold ArrowWord.ends ArrowWord.rename
  rw [List.map_flatMap]

/-- Numbering the arrows of a complete tuple gives a valid family of words. -/
theorem isValid_number {w : Words n} (h : Complete w) :
    ArrowWord.IsValid (ArrowWord.rename (number w) (toLists w)) := by
  refine (ArrowWord.isValid_of_perm (d := (labels w).length) ?_).2
  rw [letters_rename]
  refine (List.perm_ext_iff_of_nodup ?_ (ArrowWord.nodup_allEnds _)).2 fun x => ?_
  · refine h.1.map_on ?_
    intro x hx y hy hxy
    have hinj : ∀ a ∈ labels w, ∀ b, number w a = number w b → a = b := by
      intro a ha b hab
      exact (List.idxOf_inj ha).1 hab
    cases x <;> cases y <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hxy ⊢
    · exact hinj _ (h.elim_mem hx) _ hxy
    · exact hinj _ (h.elim_mem hx) _ hxy
  · simp only [List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨number w (Sum.elim id id y), List.idxOf_lt_length_of_mem (h.elim_mem hy), ?_⟩
      cases y <;> simp [number]
    · rintro ⟨a, ha, rfl | rfl⟩
      · refine ⟨Sum.inl (labels w)[a], mem_labels.1 (List.getElem_mem ha), ?_⟩
        simp [number, (nodup_labels h).idxOf_getElem a ha]
      · refine ⟨Sum.inr (labels w)[a], (h.2 _).1 (mem_labels.1 (List.getElem_mem ha)), ?_⟩
        simp [number, (nodup_labels h).idxOf_getElem a ha]

variable (K : Type*) [Field K]

open scoped Classical in
/-- The class of a tuple of words: the class of the diagram obtained by numbering the arrows
when the tuple is complete, and zero otherwise. -/
noncomputable def wordClass (w : Words n) : ArrowAlgebra K n :=
  if Complete w then ArrowAlgebra.of K (ofWord (ArrowWord.rename (number w) (toLists w)))
  else 0

theorem wordClass_of_not_complete {w : Words n} (h : ¬ Complete w) : wordClass K w = 0 :=
  if_neg h

/-- Any numbering of the arrows of a complete tuple of words gives its class. -/
theorem wordClass_eq_of_rename {w : Words n} (h : Complete w) (σ : ℕ → ℕ)
    (hv : ArrowWord.IsValid (ArrowWord.rename σ (toLists w))) :
    wordClass K w = ArrowAlgebra.of K (ofWord (ArrowWord.rename σ (toLists w))) := by
  rw [wordClass, if_pos h]
  refine ArrowAlgebra.of_eq_of_rename' (fun k => σ ((labels w).getD k 0)) ?_
  rw [ofWord_val (isValid_number h), ofWord_val hv]
  funext i
  unfold ArrowWord.rename
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hmem : x ∈ letters w := List.mem_flatMap.2 ⟨i, List.mem_finRange i, hx⟩
  have hl := h.elim_mem hmem
  have key : ∀ a ∈ labels w, σ ((labels w).getD (number w a) 0) = σ a := by
    intro a ha
    have hlt := List.idxOf_lt_length_of_mem ha
    rw [number, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  cases x with
  | inl a => simp only [Function.comp_apply, Sum.map_inl, key a hl]
  | inr a => simp only [Function.comp_apply, Sum.map_inr, key a hl]

/-- The class of the words of a diagram is the class of the diagram. -/
theorem wordClass_diagram (D : StrandDiagram n) :
    wordClass K (fun i => FreeMonoid.ofList (D.1 i)) = ArrowAlgebra.of K D := by
  have hl : toLists (fun i => FreeMonoid.ofList (D.1 i)) = D.1 := rfl
  have hc : Complete (fun i => FreeMonoid.ofList (D.1 i)) := by
    refine ⟨D.2.nodup, fun a => ?_⟩
    change Sum.inl a ∈ ArrowWord.ends D.1 ↔ Sum.inr a ∈ ArrowWord.ends D.1
    rw [D.2.mem_ends, D.2.mem_ends]
    rfl
  have hid : ArrowWord.rename id D.1 = D.1 := by
    funext i
    simp [ArrowWord.rename]
  rw [wordClass_eq_of_rename K hc id (by rw [hl, hid]; exact D.2), hl, hid]
  exact congrArg (ArrowAlgebra.of K) (Subtype.ext (ofWord_val D.2))

/-- Completeness depends only on the letters up to order. -/
theorem complete_iff_of_perm {m : ℕ} {w : Words n} {w' : Words m}
    (h : (letters w).Perm (letters w')) :
    Complete w ↔ Complete w' := by
  unfold Complete
  rw [h.nodup_iff]
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  rw [h.mem_iff, h.mem_iff]

theorem letters_mul_perm (w w' : Words n) : (letters (w * w')).Perm (letters w ++ letters w') :=
  (List.flatMap_append_perm _ _ _).symm

theorem letters_one : letters (1 : Words n) = [] := by
  refine List.flatMap_eq_nil_iff.2 fun i _ => ?_
  rfl

theorem mem_letters_mul {w w' : Words n} {x : Letter} :
    x ∈ letters (w * w') ↔ x ∈ letters w ∨ x ∈ letters w' := by
  rw [(letters_mul_perm w w').mem_iff, List.mem_append]

theorem mem_letters_of_mem {w : Words n} {i : Fin n} {x : Letter} (h : x ∈ toLists w i) :
    x ∈ letters w :=
  List.mem_flatMap.2 ⟨i, List.mem_finRange i, h⟩

/-! ### The relations on a complete tuple of words -/

/-- Move the letter `m` next to the letter `m'` in a tuple of words, below it or above it. -/
def moveTuple (m m' : Letter) (below : Bool) (w : Words n) : Words n :=
  fun i => FreeMonoid.ofList ((toLists w i).flatMap (ArrowWord.move m m' below))

theorem flatMap_move_map {σ : ℕ → ℕ} {l : List Letter} {m m' : Letter}
    (hm : ∀ e ∈ l, Sum.map σ σ e = Sum.map σ σ m → e = m)
    (hm' : ∀ e ∈ l, Sum.map σ σ e = Sum.map σ σ m' → e = m') (below : Bool) :
    (l.map (Sum.map σ σ)).flatMap (ArrowWord.move (Sum.map σ σ m) (Sum.map σ σ m') below) =
      (l.flatMap (ArrowWord.move m m' below)).map (Sum.map σ σ) := by
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  unfold ArrowWord.move
  by_cases h1 : e = m
  · subst h1
    simp
  · rw [if_neg h1, if_neg fun h => h1 (hm e he h)]
    by_cases h2 : e = m'
    · subst h2
      cases below <;> simp
    · rw [if_neg h2, if_neg fun h => h2 (hm' e he h)]
      simp

theorem complete_moveTuple {w : Words n} (h : Complete w) {m m' : Letter} (hm : m ∈ letters w)
    (hm' : m' ∈ letters w) (hne : m ≠ m') (below : Bool) :
    Complete (moveTuple m m' below w) := by
  refine (complete_iff_of_perm ?_).2 h
  have := ArrowWord.flatMap_move_perm h.1 hm hm' hne below
  unfold letters ArrowWord.ends at this ⊢
  rw [List.flatMap_assoc] at this
  exact this

/-- The diagram of a complete tuple of words with an end moved, as the class of the tuple with
the end moved. -/
theorem of_reattach_number {w : Words n} (h : Complete w) {m m' : Letter} (hm : m ∈ letters w)
    (hm' : m' ∈ letters w) (hne : m ≠ m') (below : Bool) :
    ArrowAlgebra.of K ((ofWord (ArrowWord.rename (number w) (toLists w))).reattach
        (Sum.map (number w) (number w) m) (Sum.map (number w) (number w) m') below) =
      wordClass K (moveTuple m m' below w) := by
  have hv := isValid_number h
  have hinj : ∀ x ∈ letters w, ∀ y ∈ letters w,
      Sum.map (number w) (number w) x = Sum.map (number w) (number w) y → x = y := by
    intro x hx y hy hxy
    cases x <;> cases y <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hxy ⊢
    · exact (List.idxOf_inj (h.elim_mem hx)).1 hxy
    · exact (List.idxOf_inj (h.elim_mem hx)).1 hxy
  have hc := complete_moveTuple h hm hm' hne below
  have hval : ArrowWord.rename (number w) (toLists (moveTuple m m' below w)) =
      fun i => (ArrowWord.rename (number w) (toLists w) i).flatMap
        (ArrowWord.move (Sum.map (number w) (number w) m) (Sum.map (number w) (number w) m')
          below) := by
    funext i
    exact (flatMap_move_map (fun e he => hinj e (mem_letters_of_mem he) m hm)
      (fun e he => hinj e (mem_letters_of_mem he) m' hm') below).symm
  have hmem : ∀ x ∈ letters w, Sum.map (number w) (number w) x ∈
      ArrowWord.ends (ArrowWord.rename (number w) (toLists w)) := by
    intro x hx
    rw [letters_rename]
    exact List.mem_map_of_mem hx
  have hne' : Sum.map (number w) (number w) m ≠ Sum.map (number w) (number w) m' :=
    fun e => hne (hinj m hm m' hm' e)
  have hv' : ArrowWord.IsValid
      (ArrowWord.rename (number w) (toLists (moveTuple m m' below w))) := by
    rw [hval]
    exact (ArrowWord.isValid_move hv (hmem m hm) (hmem m' hm') hne' below).2
  rw [wordClass_eq_of_rename K hc _ hv', hval]
  refine congrArg (ArrowAlgebra.of K) ?_
  unfold StrandDiagram.reattach
  rw [ofWord_val hv]
  rfl

theorem degree_number {w : Words n} (h : Complete w) {a : ℕ} (ha : Sum.inl a ∈ letters w) :
    number w a ∈ Finset.range (ofWord (ArrowWord.rename (number w) (toLists w))).degree := by
  rw [Finset.mem_range]
  have hv := isValid_number h
  unfold StrandDiagram.degree
  rw [ofWord_val hv]
  refine (hv.mem_ends (Sum.inl (number w a))).1 ?_
  rw [letters_rename]
  exact List.mem_map.2 ⟨_, ha, rfl⟩

/-- TC on a complete tuple of words. -/
theorem wordClass_tc {w : Words n} (h : Complete w) {a b : ℕ} (hab : a ≠ b)
    (ha : Sum.inl a ∈ letters w) (hb : Sum.inl b ∈ letters w) :
    wordClass K (moveTuple (Sum.inl a) (Sum.inl b) true w) =
      wordClass K (moveTuple (Sum.inl a) (Sum.inl b) false w) := by
  set D := ofWord (ArrowWord.rename (number w) (toLists w)) with hD
  have hne : number w a ≠ number w b :=
    fun e => hab ((List.idxOf_inj (mem_labels.2 ha)).1 e)
  have h0 := ArrowAlgebra.mk_eq_zero_of_mem_arrowRelations
    (r := formalSum K (D.tcTerms (number w a) (number w b)))
    (Or.inl (Or.inr ⟨D, number w a, number w b, degree_number h ha, degree_number h hb, hne,
      Or.inl rfl⟩))
  rw [ArrowAlgebra.mk_formalSum_eq_sumTerms, ArrowAlgebra.sumTerms] at h0
  simp only [tcTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_smul, add_zero, Int.cast_neg, neg_smul] at h0
  have e1 := of_reattach_number K h ha hb (by simpa using hab) true
  have e2 := of_reattach_number K h ha hb (by simpa using hab) false
  rw [← e1, ← e2]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)

/-- RI on a complete tuple of words. -/
theorem wordClass_ri {w : Words n} (h : Complete w) {a : ℕ} (ha : Sum.inl a ∈ letters w) :
    wordClass K (moveTuple (Sum.inr a) (Sum.inl a) true w) =
      wordClass K (moveTuple (Sum.inr a) (Sum.inl a) false w) := by
  set D := ofWord (ArrowWord.rename (number w) (toLists w)) with hD
  have h0 := ArrowAlgebra.mk_eq_zero_of_mem_arrowRelations
    (r := formalSum K (D.riTerms (number w a)))
    (Or.inr ⟨D, number w a, degree_number h ha, rfl⟩)
  rw [ArrowAlgebra.mk_formalSum_eq_sumTerms, ArrowAlgebra.sumTerms] at h0
  simp only [riTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_smul, add_zero, Int.cast_neg, neg_smul] at h0
  have e1 := of_reattach_number K h ((h.2 a).1 ha) ha (by simp) true
  have e2 := of_reattach_number K h ((h.2 a).1 ha) ha (by simp) false
  rw [← e1, ← e2]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)

/-- 4T on a complete tuple of words: the head of `a` moved next to the tail and to the head of
`b`. -/
theorem wordClass_fourT {w : Words n} (h : Complete w) {a b : ℕ} (hab : a ≠ b)
    (ha : Sum.inl a ∈ letters w) (hb : Sum.inl b ∈ letters w) :
    (wordClass K (moveTuple (Sum.inr a) (Sum.inl b) true w) -
        wordClass K (moveTuple (Sum.inr a) (Sum.inl b) false w)) +
      (wordClass K (moveTuple (Sum.inr a) (Sum.inr b) true w) -
        wordClass K (moveTuple (Sum.inr a) (Sum.inr b) false w)) = 0 := by
  set D := ofWord (ArrowWord.rename (number w) (toLists w)) with hD
  have hne : number w a ≠ number w b :=
    fun e => hab ((List.idxOf_inj (mem_labels.2 ha)).1 e)
  have h0 := ArrowAlgebra.mk_eq_zero_of_mem_arrowRelations
    (r := formalSum K (D.fourTTerms (number w a) (number w b)))
    (Or.inl (Or.inr ⟨D, number w a, number w b, degree_number h ha, degree_number h hb, hne,
      Or.inr rfl⟩))
  rw [ArrowAlgebra.mk_formalSum_eq_sumTerms, ArrowAlgebra.sumTerms] at h0
  simp only [fourTTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_smul, add_zero, Int.cast_neg, neg_smul] at h0
  have e1 := of_reattach_number K h ((h.2 a).1 ha) hb (by simp) true
  have e2 := of_reattach_number K h ((h.2 a).1 ha) hb (by simp) false
  have e3 := of_reattach_number K h ((h.2 a).1 ha) ((h.2 b).1 hb) (by simpa using hab) true
  have e4 := of_reattach_number K h ((h.2 a).1 ha) ((h.2 b).1 hb) (by simpa using hab) false
  rw [← e1, ← e2, ← e3, ← e4, ← h0]
  simp only [Sum.map_inl, Sum.map_inr]
  abel

/-- The class of a product of two complete tuples of words without common labels is the
product of their classes. -/
theorem wordClass_mul {w w' : Words n} (h : Complete w) (h' : Complete w')
    (hd : ∀ a, Sum.inl a ∈ letters w → Sum.inl a ∉ letters w') :
    wordClass K (w * w') = wordClass K w * wordClass K w' := by
  have hdisj : ∀ x ∈ letters w, x ∉ letters w' := by
    intro x hx hx'
    cases x with
    | inl a => exact hd a hx hx'
    | inr a => exact hd a ((h.2 a).2 hx) ((h'.2 a).2 hx')
  have hc : Complete (w * w') := by
    refine ⟨(letters_mul_perm w w').nodup_iff.2
      (List.nodup_append.2 ⟨h.1, h'.1, fun x hx y hy e => hdisj x hx (e ▸ hy)⟩), fun a => ?_⟩
    rw [mem_letters_mul, mem_letters_mul, h.2 a, h'.2 a]
  set A : StrandDiagram n := ofWord (ArrowWord.rename (number w) (toLists w)) with hA
  set B : StrandDiagram n := ofWord (ArrowWord.rename (number w') (toLists w')) with hB
  have hAv : A.1 = ArrowWord.rename (number w) (toLists w) := ofWord_val (isValid_number h)
  have hBv : B.1 = ArrowWord.rename (number w') (toLists w') := ofWord_val (isValid_number h')
  let σ : ℕ → ℕ := fun a => if a ∈ labels w then number w a else number w' a + A.degree
  have hval : ArrowWord.rename σ (toLists (w * w')) = (A * B).1 := by
    have hs : (A * B).1 = fun i =>
        A.1 i ++ (B.1 i).map (Sum.map (· + A.degree) (· + A.degree)) := stack_val A B
    rw [hs]
    funext i
    have ht : toLists (w * w') i = toLists w i ++ toLists w' i := rfl
    simp only [ArrowWord.rename, ht, List.map_append, hAv, hBv, List.map_map]
    congr 1
    · refine List.map_congr_left fun x hx => ?_
      have hl := h.elim_mem (mem_letters_of_mem hx)
      cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hl <;>
        simp only [Sum.map_inl, Sum.map_inr, σ] <;> rw [if_pos hl]
    · refine List.map_congr_left fun x hx => ?_
      have hx' := mem_letters_of_mem hx
      have hl : Sum.elim id id x ∉ labels w := by
        intro hl
        exact hd _ (mem_labels.1 hl) (mem_labels.1 (h'.elim_mem hx'))
      cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hl <;>
        simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, σ] <;> rw [if_neg hl]
  rw [wordClass_eq_of_rename K hc σ (by rw [hval]; exact (A * B).2), hval]
  rw [show wordClass K w = ArrowAlgebra.of K A from if_pos h,
    show wordClass K w' = ArrowAlgebra.of K B from if_pos h', ← ArrowAlgebra.of_mul]
  exact congrArg (ArrowAlgebra.of K) (Subtype.ext (ofWord_val (A * B).2))

end StrandWords

end WFoamB
