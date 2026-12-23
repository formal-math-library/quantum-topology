import Canon.WFoam.ArrowAlgebra
import Canon.Lemmas.WKnot.WordAlgebra

/-!
# Arrow diagrams on one strand and arrow diagrams on a long line

The algebra `𝒜ˢʷ(↑₁)` of arrow diagrams on one vertical strand (`WFoamB.ArrowAlgebra ℚ 1`) and
the space `𝒜ˢʷ(↑)` of arrow diagrams on a long line (`WKnot.ArrowSpace`) describe the same
algebra. This file constructs the comparison map: the word read along the strand of a diagram
is the word of an arrow diagram on the line, stacking is juxtaposition, and the relations TC,
RI and 4T on the strand hold on the line, the last by 6T and TC. That the map is a bijection
is proved in `Canon.Lemmas.WFoam.ArrowKnotEquiv`.

## Main results

* `WFoamB.ArrowAlgebra.toKnot`: the algebra homomorphism from `WFoamB.ArrowAlgebra ℚ 1` to
  `WKnot.ArrowSpace`.
* `WFoamB.ArrowAlgebra.toKnot_mem_degreePart`: it respects the degrees.
-/

namespace WFoamB

open List

/-! ### Words on one strand -/

namespace ArrowWord

/-- The tails of the word that lists the two ends of each of the arrows `0, …, d - 1`. -/
theorem tails_allEnds (d : ℕ) :
    WKnot.tails ((List.range d).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]) =
      List.range d := by
  unfold WKnot.tails
  rw [List.filterMap_flatMap]
  exact List.flatMap_singleton' _

/-- The heads of the word that lists the two ends of each of the arrows `0, …, d - 1`. -/
theorem heads_allEnds (d : ℕ) :
    WKnot.heads ((List.range d).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]) =
      List.range d := by
  unfold WKnot.heads
  rw [List.filterMap_flatMap]
  exact List.flatMap_singleton' _

/-- A word is a rearrangement of its tails followed by its heads. -/
theorem perm_tails_append_heads {ι : Type*} (w : List (ι ⊕ ι)) :
    w ~ (WKnot.tails w).map Sum.inl ++ (WKnot.heads w).map Sum.inr := by
  induction w with
  | nil => exact Perm.refl _
  | cons x w ih =>
    cases x with
    | inl a => exact ih.cons _
    | inr a => exact (ih.cons _).trans perm_middle.symm

/-- Moving a letter next to another one in a word in which the second letter does not occur
removes the first letter. -/
theorem flatMap_move_of_not_mem {p : List (ℕ ⊕ ℕ)} {m m' : ℕ ⊕ ℕ} (hp : m' ∉ p)
    (below : Bool) : p.flatMap (move m m' below) = p.filter (· ≠ m) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have he : e ≠ m' := fun h => hp (h ▸ mem_cons_self)
    rw [flatMap_cons, ih fun h => hp (mem_cons_of_mem _ h)]
    by_cases h : e = m
    · simp [move, h]
    · simp [move, h, he]

/-- The word obtained by moving the letter `m` next to the letter `m'`. -/
theorem flatMap_move_eq {p q : List (ℕ ⊕ ℕ)} {m m' : ℕ ⊕ ℕ} (hp : m' ∉ p) (hq : m' ∉ q)
    (hne : m ≠ m') (below : Bool) :
    (p ++ m' :: q).flatMap (move m m' below) =
      p.filter (· ≠ m) ++ (if below then [m, m'] else [m', m]) ++ q.filter (· ≠ m) := by
  rw [flatMap_append, flatMap_cons, flatMap_move_of_not_mem hp, flatMap_move_of_not_mem hq]
  have h : move m m' below m' = if below then [m, m'] else [m', m] := by
    unfold move
    rw [if_neg (Ne.symm hne), if_pos rfl]
  rw [h, append_assoc]

end ArrowWord

namespace StrandDiagram

/-- The word of a diagram on one strand is a rearrangement of the ends of its arrows. -/
theorem word_perm (D : StrandDiagram 1) :
    D.1 0 ~ (List.range D.degree).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a] := by
  have h := D.2
  unfold ArrowWord.IsValid ArrowWord.ends at h
  have e : (List.finRange 1).flatMap D.1 = D.1 0 := by
    rw [show List.finRange 1 = [(0 : Fin 1)] from rfl, flatMap_cons, flatMap_nil, append_nil]
  rw [e] at h
  exact h

/-- The word of a diagram on one strand is valid: every arrow has one tail and one head. -/
theorem valid_word (D : StrandDiagram 1) : WKnot.Valid (D.1 0) := by
  have ht : WKnot.tails (D.1 0) ~ List.range D.degree := by
    rw [← ArrowWord.tails_allEnds]
    exact (word_perm D).filterMap _
  have hh : WKnot.heads (D.1 0) ~ List.range D.degree := by
    rw [← ArrowWord.heads_allEnds]
    exact (word_perm D).filterMap _
  exact ⟨ht.nodup_iff.2 nodup_range, hh.trans ht.symm⟩

/-- The arrows of the word of a diagram on one strand are numbered below its degree. -/
theorem lt_degree_of_mem_arrows (D : StrandDiagram 1) {a : ℕ} (ha : a ∈ WKnot.arrows (D.1 0)) :
    a < D.degree := by
  rcases ha with ha | ha
  · exact ArrowWord.IsValid.lt D.2 ha
  · exact ArrowWord.IsValid.lt D.2 ha

/-- Both ends of an arrow numbered below the degree occur in the word of a diagram on one
strand. -/
theorem mem_ends_of_lt (D : StrandDiagram 1) {x : ℕ ⊕ ℕ} (hx : Sum.elim id id x < D.degree) :
    x ∈ ArrowWord.ends D.1 :=
  (ArrowWord.IsValid.mem_ends D.2 x).2 hx

/-- The word of a stack of two diagrams on one strand gives the product of the classes of
the two words in the space of arrow diagrams on a long line. -/
theorem ofWord_stack (D E : StrandDiagram 1) :
    WKnot.ArrowSpace.ofWord ((stack D E).1 0) =
      WKnot.ArrowSpace.ofWord (D.1 0) * WKnot.ArrowSpace.ofWord (E.1 0) := by
  have hinj : Function.Injective (· + D.degree) := fun a b h => Nat.add_right_cancel h
  have hv : WKnot.Valid ((E.1 0).map (Sum.map (· + D.degree) (· + D.degree))) :=
    (valid_word E).map_injOn hinj.injOn
  have hd : Disjoint (WKnot.arrows (D.1 0))
      (WKnot.arrows ((E.1 0).map (Sum.map (· + D.degree) (· + D.degree)))) := by
    refine Set.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨b, -, rfl⟩ := WKnot.arrows_map_subset _ _ ha'
    have h : b + D.degree < D.degree := lt_degree_of_mem_arrows D ha
    omega
  rw [stack_val, WKnot.ArrowSpace.ofWord_append (valid_word D) hv hd,
    WKnot.ArrowSpace.ofWord_map _ _ hinj.injOn]

/-- Both ends of an arrow numbered below the degree occur in the word of a diagram on one
strand. -/
theorem mem_word_of_lt (D : StrandDiagram 1) {x : ℕ ⊕ ℕ} (hx : Sum.elim id id x < D.degree) :
    x ∈ D.1 0 := by
  rw [(word_perm D).mem_iff]
  cases x <;> simpa using hx

/-- The words of a diagram on one strand in which the end `m` has been moved immediately
below, respectively immediately above, the end `m'`. -/
theorem exists_reattach_word (D : StrandDiagram 1) {m m' : ℕ ⊕ ℕ}
    (hm : Sum.elim id id m < D.degree) (hm' : Sum.elim id id m' < D.degree) (hne : m ≠ m') :
    ∃ u v : List (ℕ ⊕ ℕ), m ∉ u ∧ m ∉ v ∧ m' ∉ u ∧ m' ∉ v ∧
      (D.reattach m m' true).1 0 = u ++ m :: m' :: v ∧
      (D.reattach m m' false).1 0 = u ++ m' :: m :: v := by
  obtain ⟨p, q, e⟩ := append_of_mem (mem_word_of_lt D hm')
  have hn : (p ++ m' :: q).Nodup := e ▸ (valid_word D).nodup
  obtain ⟨hp, hq⟩ := WKnot.not_mem_of_nodup_middle hn
  have hval : ∀ below, (D.reattach m m' below).1 0 =
      (p ++ m' :: q).flatMap (ArrowWord.move m m' below) := by
    intro below
    rw [reattach_val D (mem_ends_of_lt D hm) (mem_ends_of_lt D hm') hne, ← e]
  refine ⟨p.filter (· ≠ m), q.filter (· ≠ m), by simp, by simp,
    fun h => hp (mem_filter.1 h).1, fun h => hq (mem_filter.1 h).1, ?_, ?_⟩
  · rw [hval, ArrowWord.flatMap_move_eq hp hq hne]
    simp
  · rw [hval, ArrowWord.flatMap_move_eq hp hq hne]
    simp

/-- Moving the head of `a` below the tail of `b` and then next to the head of `b` moves the
head of `a` next to the head of `b`. -/
theorem flatMap_move_headSlideSubst (l : List (ℕ ⊕ ℕ)) {a b : ℕ} (hab : a ≠ b) (below : Bool) :
    (l.flatMap (ArrowWord.move (Sum.inr a) (Sum.inl b) true)).flatMap
        (WKnot.headSlideSubst a b
          (if below then [Sum.inr a, Sum.inr b] else [Sum.inr b, Sum.inr a])) =
      l.flatMap (ArrowWord.move (Sum.inr a) (Sum.inr b) below) := by
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun e _ => ?_
  rcases e with e | e
  · by_cases h : e = b
    · subst h
      simp [ArrowWord.move, WKnot.headSlideSubst]
    · simp [ArrowWord.move, WKnot.headSlideSubst, h]
  · by_cases h1 : e = a
    · subst h1
      simp [ArrowWord.move]
    · by_cases h2 : e = b
      · subst h2
        cases below <;> simp [ArrowWord.move, WKnot.headSlideSubst, h1]
      · simp [ArrowWord.move, WKnot.headSlideSubst, h1, h2]

end StrandDiagram

namespace ArrowAlgebra

open StrandDiagram

/-- The class in the space of arrow diagrams on a long line of the word of a diagram on one
strand, as a homomorphism of monoids: stacking goes to juxtaposition. -/
noncomputable def knotClass : StrandDiagram 1 →* WKnot.ArrowSpace where
  toFun D := WKnot.ArrowSpace.ofWord (D.1 0)
  map_one' := by
    change WKnot.ArrowSpace.of (WKnot.ArrowDiagram.ofWord ([] : List (ℕ ⊕ ℕ))) = 1
    rw [WKnot.ArrowSpace.one_eq_of (by decide), ← WKnot.ArrowDiagram.ofWord_word ⟨[], by decide⟩]
  map_mul' D E := ofWord_stack D E

/-- The algebra homomorphism from formal combinations of arrow diagrams on one strand to the
space of arrow diagrams on a long line that sends a diagram to the class of its word. -/
noncomputable def knotHom : MonoidAlgebra ℚ (StrandDiagram 1) →ₐ[ℚ] WKnot.ArrowSpace :=
  MonoidAlgebra.lift ℚ WKnot.ArrowSpace (StrandDiagram 1) knotClass

/-- The value of the comparison homomorphism on a multiple of a diagram. -/
theorem knotHom_single (D : StrandDiagram 1) (c : ℚ) :
    knotHom (MonoidAlgebra.single D c) = c • WKnot.ArrowSpace.ofWord (D.1 0) := by
  unfold knotHom
  rw [MonoidAlgebra.lift_single]
  rfl

/-- The comparison homomorphism vanishes on the relations of arrow diagrams on one strand:
renumbering does not change the diagram of a word, TC and RI are the relations of the same
name on the line, and 4T follows from 6T and TC. -/
theorem knotHom_rel (r : MonoidAlgebra ℚ (StrandDiagram 1)) (hr : r ∈ arrowRelations ℚ 1) :
    knotHom r = 0 := by
  rcases hr with
    (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, ha, hb, hab, rfl | rfl⟩) | ⟨D, a, ha, rfl⟩
  · rw [map_sub, knotHom_single, knotHom_single, one_smul, one_smul, sub_eq_zero]
    have e : D'.1 0 = (D.1 0).map (Sum.map σ σ) := congrFun hσ 0
    have hv := valid_word D'
    rw [e] at hv
    have hn := hv.1
    rw [WKnot.tails_map] at hn
    have hinj : Set.InjOn σ (WKnot.arrows (D.1 0)) := by
      intro x hx y hy hxy
      have hx' : x ∈ WKnot.tails (D.1 0) := by
        rcases hx with hx | hx
        · exact WKnot.mem_tails.2 hx
        · exact WKnot.mem_tails.2 ((valid_word D).inr_mem_iff.1 hx)
      have hy' : y ∈ WKnot.tails (D.1 0) := by
        rcases hy with hy | hy
        · exact WKnot.mem_tails.2 hy
        · exact WKnot.mem_tails.2 ((valid_word D).inr_mem_iff.1 hy)
      exact List.inj_on_of_nodup_map hn hx' hy' hxy
    rw [e, WKnot.ArrowSpace.ofWord_map _ _ hinj]
  · have ha' : a < D.degree := Finset.mem_range.1 ha
    have hb' : b < D.degree := Finset.mem_range.1 hb
    obtain ⟨u, v, -, -, -, -, e1, e2⟩ := exists_reattach_word D (m := Sum.inl a)
      (m' := Sum.inl b) ha' hb' (by simpa using hab)
    have hv := valid_word (D.reattach (Sum.inl a) (Sum.inl b) true)
    rw [e1] at hv
    have key := WKnot.ArrowSpace.ofWord_swap_tails hv
    rw [← e1, ← e2] at key
    simp [formalSum, tcTerms, knotHom_single, key]
  · have ha' : a < D.degree := Finset.mem_range.1 ha
    have hb' : b < D.degree := Finset.mem_range.1 hb
    obtain ⟨u, v, h1, h2, h3, h4, e1, e2⟩ := exists_reattach_word D (m := Sum.inr a)
      (m' := Sum.inl b) ha' hb' (by simp)
    have hv := valid_word (D.reattach (Sum.inr a) (Sum.inl b) true)
    have key := WKnot.ArrowSpace.ofWord_headSlide hv hab (WKnot.pair_infix_iff.2 ⟨u, v, e1⟩)
    have hsw : WKnot.swapLetters (Sum.inr a) (Sum.inl b)
        ((D.reattach (Sum.inr a) (Sum.inl b) true).1 0) =
          (D.reattach (Sum.inr a) (Sum.inl b) false).1 0 := by
      rw [e1, e2, WKnot.swapLetters_pair h1 h3 h2 h4]
    have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := by simpa using hab
    have hf : ∀ below : Bool, ((D.reattach (Sum.inr a) (Sum.inl b) true).1 0).flatMap
        (WKnot.headSlideSubst a b
          (if below then [Sum.inr a, Sum.inr b] else [Sum.inr b, Sum.inr a])) =
        (D.reattach (Sum.inr a) (Sum.inr b) below).1 0 := by
      intro below
      rw [reattach_val D (m := Sum.inr a) (m' := Sum.inl b) (mem_ends_of_lt D ha')
          (mem_ends_of_lt D hb') (by simp),
        reattach_val D (m := Sum.inr a) (m' := Sum.inr b) (mem_ends_of_lt D ha')
          (mem_ends_of_lt D hb') hne]
      exact flatMap_move_headSlideSubst (D.1 0) hab below
    have hf1 := hf true
    have hf2 := hf false
    simp only [if_true, Bool.false_eq_true, if_false] at hf1 hf2
    rw [hsw, hf1, hf2] at key
    have hval : knotHom (formalSum ℚ (D.fourTTerms a b)) =
        (WKnot.ArrowSpace.ofWord ((D.reattach (Sum.inr a) (Sum.inl b) true).1 0) +
          WKnot.ArrowSpace.ofWord ((D.reattach (Sum.inr a) (Sum.inr b) true).1 0)) -
        (WKnot.ArrowSpace.ofWord ((D.reattach (Sum.inr a) (Sum.inl b) false).1 0) +
          WKnot.ArrowSpace.ofWord ((D.reattach (Sum.inr a) (Sum.inr b) false).1 0)) := by
      simp [formalSum, fourTTerms, knotHom_single]
      abel
    rw [hval, key, sub_self]
  · have ha' : a < D.degree := Finset.mem_range.1 ha
    obtain ⟨u, v, -, -, -, -, e1, e2⟩ := exists_reattach_word D (m := Sum.inr a)
      (m' := Sum.inl a) ha' ha' (by simp)
    have hv := valid_word (D.reattach (Sum.inr a) (Sum.inl a) false)
    rw [e2] at hv
    have key := WKnot.ArrowSpace.ofWord_swap_kink hv
    rw [← e1, ← e2] at key
    simp [formalSum, riTerms, knotHom_single, key]

/-- The comparison between arrow diagrams on one strand and arrow diagrams on a long line:
the algebra homomorphism from `𝒜ˢʷ(↑₁)` to `𝒜ˢʷ(↑)` that sends the class of a diagram to the
class of the arrow diagram of its word. -/
noncomputable def toKnot : ArrowAlgebra ℚ 1 →ₐ[ℚ] WKnot.ArrowSpace :=
  Ideal.Quotient.liftₐ _ knotHom fun _ hx =>
    (TwoSidedIdeal.mem_ker _).1
      ((TwoSidedIdeal.span_le.2 fun r hr => (TwoSidedIdeal.mem_ker _).2 (knotHom_rel r hr) :
        TwoSidedIdeal.span (arrowRelations ℚ 1) ≤ TwoSidedIdeal.ker knotHom)
        (TwoSidedIdeal.mem_asIdeal.1 hx))

/-- The comparison map sends the class of a diagram on one strand to the class of the arrow
diagram of its word. -/
theorem toKnot_of (D : StrandDiagram 1) :
    toKnot (ArrowAlgebra.of ℚ D) = WKnot.ArrowSpace.of (WKnot.ArrowDiagram.ofWord (D.1 0)) := by
  change knotHom (MonoidAlgebra.single D 1) = _
  rw [knotHom_single, one_smul]
  rfl

/-- An arrow word is the word of a diagram on one strand. -/
theorem isValid_of_isArrowWord {w : List (ℕ ⊕ ℕ)} (h : WKnot.IsArrowWord w) :
    ArrowWord.IsValid (fun _ : Fin 1 => w) := by
  have hh : WKnot.heads w ~ List.range (WKnot.tails w).length := by
    rw [← h.1]
    exact h.2
  have hp : w ~ (List.range (WKnot.tails w).length).flatMap fun a =>
      [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a] := by
    refine (ArrowWord.perm_tails_append_heads w).trans ?_
    refine Perm.trans ?_ (ArrowWord.perm_tails_append_heads _).symm
    rw [ArrowWord.tails_allEnds, ArrowWord.heads_allEnds]
    exact Perm.append (by rw [← h.1]) (hh.map _)
  have he : ArrowWord.ends (fun _ : Fin 1 => w) = w := by
    unfold ArrowWord.ends
    rw [show List.finRange 1 = [(0 : Fin 1)] from rfl, flatMap_cons, flatMap_nil, append_nil]
  exact (ArrowWord.isValid_of_perm (he.symm ▸ hp)).2

/-- The number of tails of the word of a diagram on one strand is its degree. -/
theorem length_tails_word (D : StrandDiagram 1) : (WKnot.tails (D.1 0)).length = D.degree := by
  have ht : WKnot.tails (D.1 0) ~ List.range D.degree := by
    rw [← ArrowWord.tails_allEnds]
    exact (word_perm D).filterMap _
  rw [ht.length_eq, length_range]

/-- The comparison map respects the degrees: the part of degree `d` of the algebra on one
strand goes into the part of degree `d` of the space of arrow diagrams on a long line. -/
theorem toKnot_mem_degreePart {d : ℕ} {x : ArrowAlgebra ℚ 1}
    (hx : x ∈ ArrowAlgebra.degreePart ℚ 1 d) : toKnot x ∈ WKnot.ArrowSpace.degreePart d := by
  have h : ArrowAlgebra.degreePart ℚ 1 d ≤
      (WKnot.ArrowSpace.degreePart d).comap toKnot.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    change toKnot (ArrowAlgebra.of ℚ D) ∈ WKnot.ArrowSpace.degreePart d
    rw [toKnot_of, ← hD, ← length_tails_word D]
    exact WKnot.ArrowSpace.ofWord_mem_degreePart (valid_word D)
  exact h hx

end ArrowAlgebra

end WFoamB
