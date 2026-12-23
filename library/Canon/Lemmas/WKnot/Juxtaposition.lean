import Canon.WKnot.Juxtaposition
import Canon.Lemmas.WKnot.ArrowDiagram
import Canon.Lemmas.WKnot.ArrowSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Juxtaposition and the relations among arrow diagrams

Lemmas on the juxtaposition of arrow diagrams: it is associative with the empty diagram as
unit and adds the numbers of arrows, the TC, RI and 6T relations hold for arbitrary valid
words (`WKnot.tcPair_ofWord`, `WKnot.riPair_ofWord`, `WKnot.sixComb_mem`) and in every context
(`WKnot.ArrowSpace.contextMap_mem`), so that the relations span a two-sided ideal for
juxtaposition, and they are homogeneous.
-/

namespace WKnot

open ArrowDiagram
open scoped List

variable {ι κ : Type*}

theorem arrowOf_map (f : ι → κ) (x : ι ⊕ ι) : arrowOf (Sum.map f f x) = f (arrowOf x) := by
  cases x <;> rfl

theorem arrows_append (u v : List (ι ⊕ ι)) : arrows (u ++ v) = arrows u ∪ arrows v := by
  ext a
  simp only [arrows, Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
  tauto

theorem sum_map_injective {f : ι → κ} (hf : Function.Injective f) :
    Function.Injective (Sum.map f f) := by
  rintro (a | a) (b | b) e <;> simp_all [hf.eq_iff]

/-- The exchange of letters of a third Reidemeister move commutes with a renaming of the
arrows that is injective on the arrows of the word. -/
theorem triangleSwap_map [DecidableEq ι] [DecidableEq κ] {f : ι → κ} {w : List (ι ⊕ ι)}
    (hw : Valid w) {a b c : ι} (ha : a ∈ tails w) (hb : b ∈ tails w) (hc : c ∈ tails w)
    (hf : Set.InjOn f (arrows w)) :
    triangleSwap (f a) (f b) (f c) (w.map (Sum.map f f)) =
      (triangleSwap a b c w).map (Sum.map f f) := by
  have ha' := mem_tails.1 ha
  have hb' := mem_tails.1 hb
  have hc' := mem_tails.1 hc
  have p1 : swapLetters (Sum.inr b) (Sum.inr c) w ~ w :=
    swapLetters_perm (hw.inr_mem_iff.2 hb') (hw.inr_mem_iff.2 hc') hw.nodup
  have p2 : swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) ~ w :=
    (swapLetters_perm (p1.mem_iff.2 (hw.inr_mem_iff.2 ha')) (p1.mem_iff.2 hc')
      (p1.nodup_iff.2 hw.nodup)).trans p1
  have e1 := swapLetters_map hf (hw.inr_mem_iff.2 hb') (hw.inr_mem_iff.2 hc')
  have e2 := swapLetters_map (arrows_perm p1 ▸ hf) (p1.mem_iff.2 (hw.inr_mem_iff.2 ha'))
    (p1.mem_iff.2 hc')
  have e3 := swapLetters_map (arrows_perm p2 ▸ hf) (p2.mem_iff.2 ha') (p2.mem_iff.2 hb')
  simp only [Sum.map_inl, Sum.map_inr] at e1 e2 e3
  unfold triangleSwap
  rw [e1, e2, e3]

/-! ### The relations for arbitrary valid words -/

section Relations

variable [DecidableEq ι]

/-- The TC relation for an arbitrary valid word: exchanging two consecutive tails gives a
diagram related to the first by TC. -/
theorem tcPair_ofWord {w : List (ι ⊕ ι)} (hw : Valid w) {a b : ι}
    (h : [Sum.inl a, Sum.inl b] <:+: w) :
    TCPair (ofWord w) (ofWord (swapLetters (Sum.inl a) (Sum.inl b) w)) := by
  have ha : Sum.inl a ∈ w := h.subset (by simp)
  have hb : Sum.inl b ∈ w := h.subset (by simp)
  have e := swapLetters_map (renumber_injOn hw) ha hb
  simp only [Sum.map_inl] at e
  refine ⟨(tails w).idxOf a, ?_, (tails w).idxOf b, ?_, ?_, ?_⟩
  · rw [word_ofWord hw, tails_renumber]; exact List.mem_map_of_mem (mem_tails.2 ha)
  · rw [word_ofWord hw, tails_renumber]; exact List.mem_map_of_mem (mem_tails.2 hb)
  · rw [word_ofWord hw, renumber_eq_map]
    exact h.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a)
  · rw [word_ofWord hw, renumber_eq_map, e, ofWord_map]
    rw [arrows_perm (swapLetters_perm ha hb hw.nodup)]
    exact renumber_injOn hw

/-- The RI relation for an arbitrary valid word: reversing an arrow whose tail is immediately
followed by its head gives a diagram related to the first by RI. -/
theorem riPair_ofWord {w : List (ι ⊕ ι)} (hw : Valid w) {a : ι}
    (h : [Sum.inl a, Sum.inr a] <:+: w) :
    RIPair (ofWord w) (ofWord (swapLetters (Sum.inl a) (Sum.inr a) w)) := by
  have ha : Sum.inl a ∈ w := h.subset (by simp)
  have hb : Sum.inr a ∈ w := h.subset (by simp)
  have e := swapLetters_map (renumber_injOn hw) ha hb
  simp only [Sum.map_inl, Sum.map_inr] at e
  refine ⟨(tails w).idxOf a, ?_, ?_, ?_⟩
  · rw [word_ofWord hw, tails_renumber]; exact List.mem_map_of_mem (mem_tails.2 ha)
  · rw [word_ofWord hw, renumber_eq_map]
    exact h.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a)
  · rw [word_ofWord hw, renumber_eq_map, e, ofWord_map]
    rw [arrows_perm (swapLetters_perm ha hb hw.nodup)]
    exact renumber_injOn hw

/-- The six-term combination attached to three arrows of a word over any arrow names, as a
formal combination of diagrams: the three diagrams obtained by removing one of the arrows,
minus the same three after the exchange of letters of a third Reidemeister move. -/
noncomputable def sixComb (w : List (ι ⊕ ι)) (a b c : ι) : ArrowDiagram →₀ ℚ :=
  Finsupp.single (ofWord (deleteArrow c w)) 1 + Finsupp.single (ofWord (deleteArrow b w)) 1 +
    Finsupp.single (ofWord (deleteArrow a w)) 1 -
    Finsupp.single (ofWord (deleteArrow c (triangleSwap a b c w))) 1 -
    Finsupp.single (ofWord (deleteArrow b (triangleSwap a b c w))) 1 -
    Finsupp.single (ofWord (deleteArrow a (triangleSwap a b c w))) 1

theorem sum_sixTerms (w : List (ℕ ⊕ ℕ)) (a b c : ℕ) :
    ((sixTerms w a b c).map fun p => Finsupp.single p.2 (p.1 : ℚ)).sum = sixComb w a b c := by
  simp only [sixTerms, sixComb, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, Finsupp.single_neg]
  abel

theorem ofWord_deleteArrow_renumber {w w' : List (ι ⊕ ι)} (hw : Valid w) (hp : w' ~ w)
    {x : ι} (hx : x ∈ tails w) :
    ofWord (deleteArrow ((tails w).idxOf x)
      (w'.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a))) =
      ofWord (deleteArrow x w') := by
  have hf : Set.InjOn (fun a => (tails w).idxOf a) (arrows w') :=
    arrows_perm hp ▸ renumber_injOn hw
  rw [deleteArrow_map hf (arrows_perm hp ▸ mem_arrows_of_mem_tails hx), ofWord_map]
  exact hf.mono (arrows_filter_subset _ _)

/-- The 6T relation for an arbitrary valid word with a triangle. -/
theorem sixComb_mem {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) : sixComb w a b c ∈ arrowRelations := by
  have ma : a ∈ tails w := mem_tails.2 (h1.subset (by simp))
  have mb : b ∈ tails w := mem_tails.2 (h1.subset (by simp))
  have mc : c ∈ tails w := mem_tails.2 (h2.subset (by simp))
  have hword : (ofWord w).word =
      w.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a) := word_ofWord hw
  refine Or.inr ⟨ofWord w, (tails w).idxOf a, (tails w).idxOf b, (tails w).idxOf c,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun e => hac ((List.idxOf_inj ma).1 e)
  · rw [hword]
    exact h1.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a)
  · rw [hword]
    exact h2.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a)
  · rw [hword]
    exact h3.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a)
  · rw [sum_sixTerms, hword]
    unfold sixComb
    have hp := triangleSwap_perm hw ma mb mc
    rw [triangleSwap_map hw ma mb mc (renumber_injOn hw),
      ofWord_deleteArrow_renumber hw (List.Perm.refl w) mc,
      ofWord_deleteArrow_renumber hw (List.Perm.refl w) mb,
      ofWord_deleteArrow_renumber hw (List.Perm.refl w) ma,
      ofWord_deleteArrow_renumber hw hp mc, ofWord_deleteArrow_renumber hw hp mb,
      ofWord_deleteArrow_renumber hw hp ma]

end Relations

/-! ### Words in a context -/

/-- The word obtained by placing a word between two context words. The arrows of the middle
word are named `Sum.inl _`, those of the context `Sum.inr _`. -/
def inContext (p q : List (κ ⊕ κ)) (u : List (ι ⊕ ι)) : List ((ι ⊕ κ) ⊕ (ι ⊕ κ)) :=
  p.map (Sum.map Sum.inr Sum.inr) ++
    (u.map (Sum.map Sum.inl Sum.inl) ++ q.map (Sum.map Sum.inr Sum.inr))

theorem map_inl_ne_map_inr (x : ι ⊕ ι) (z : κ ⊕ κ) :
    (Sum.map Sum.inl Sum.inl x : (ι ⊕ κ) ⊕ (ι ⊕ κ)) ≠ Sum.map Sum.inr Sum.inr z := by
  cases x <;> cases z <;> simp

/-- The concatenation of two valid words with their arrows kept apart is valid. -/
theorem valid_append_map {u : List (ι ⊕ ι)} {v : List (κ ⊕ κ)} (hu : Valid u) (hv : Valid v) :
    Valid (u.map (Sum.map Sum.inl Sum.inl) ++ v.map (Sum.map Sum.inr Sum.inr)) := by
  refine ⟨?_, ?_⟩
  · rw [tails_append, tails_map, tails_map]
    refine List.Nodup.append (hu.1.map Sum.inl_injective) (hv.1.map Sum.inr_injective) ?_
    intro z hz hz'
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, _, hb⟩ := List.mem_map.1 hz'
    simp at hb
  · rw [tails_append, heads_append, tails_map, tails_map, heads_map, heads_map]
    exact (hu.2.map _).append (hv.2.map _)

/-- A word placed in a context that is itself a valid word is valid. -/
theorem valid_inContext {p q : List (κ ⊕ κ)} {u : List (ι ⊕ ι)} (hpq : Valid (p ++ q))
    (hu : Valid u) : Valid (inContext p q u) := by
  have h := valid_append_map hu hpq
  refine h.perm ?_
  unfold inContext
  rw [List.map_append]
  exact List.perm_append_comm_assoc _ _ _

theorem arrows_inContext_subset (p q : List (κ ⊕ κ)) (u : List (ι ⊕ ι)) :
    arrows (inContext p q u) ⊆ Sum.inl '' arrows u ∪ Set.range Sum.inr := by
  unfold inContext
  rw [arrows_append, arrows_append]
  intro z hz
  simp only [Set.mem_union] at hz
  rcases hz with hz | hz | hz
  · obtain ⟨k, _, rfl⟩ := arrows_map_subset _ _ hz
    exact Or.inr ⟨k, rfl⟩
  · exact Or.inl (arrows_map_subset _ _ hz)
  · obtain ⟨k, _, rfl⟩ := arrows_map_subset _ _ hz
    exact Or.inr ⟨k, rfl⟩

section Context

variable [DecidableEq ι] [DecidableEq κ]

/-- Placing the word of the diagram of a valid word in a context gives the same diagram as
placing the word itself. -/
theorem ofWord_inContext_word (p q : List (κ ⊕ κ)) {u : List (ι ⊕ ι)} (hu : Valid u) :
    ofWord (inContext p q (ofWord u).word) = ofWord (inContext p q u) := by
  rw [word_ofWord hu]
  have e : inContext p q (renumber u) = (inContext p q u).map
      (Sum.map (Sum.map (fun a => (tails u).idxOf a) id)
        (Sum.map (fun a => (tails u).idxOf a) id)) := by
    unfold inContext renumber
    simp only [List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun x _ => ?_) (congrArg₂ _
      (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_)) <;>
    cases x <;> rfl
  rw [e]
  refine ofWord_map _ _ fun x hx y hy h => ?_
  rcases arrows_inContext_subset p q u hx with ⟨a, ha, rfl⟩ | ⟨k, rfl⟩ <;>
  rcases arrows_inContext_subset p q u hy with ⟨b, hb, rfl⟩ | ⟨l, rfl⟩ <;>
  simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, id, reduceCtorEq] at h ⊢
  · exact renumber_injOn hu ha hb h
  · exact h

theorem swapLetters_inContext (p q : List (κ ⊕ κ)) (u : List (ι ⊕ ι)) (x y : ι ⊕ ι) :
    swapLetters (Sum.map Sum.inl Sum.inl x) (Sum.map Sum.inl Sum.inl y) (inContext p q u) =
      inContext p q (swapLetters x y u) := by
  have hL : Function.Injective (Sum.map Sum.inl Sum.inl : ι ⊕ ι → (ι ⊕ κ) ⊕ (ι ⊕ κ)) :=
    sum_map_injective Sum.inl_injective
  have hn : ∀ (r : List (κ ⊕ κ)) (z : ι ⊕ ι),
      (Sum.map Sum.inl Sum.inl z : (ι ⊕ κ) ⊕ (ι ⊕ κ)) ∉ r.map (Sum.map Sum.inr Sum.inr) := by
    intro r z hz
    obtain ⟨t, _, ht⟩ := List.mem_map.1 hz
    exact map_inl_ne_map_inr z t ht.symm
  have hm : swapLetters (Sum.map Sum.inl Sum.inl x) (Sum.map Sum.inl Sum.inl y)
      (u.map (Sum.map Sum.inl Sum.inl : ι ⊕ ι → (ι ⊕ κ) ⊕ (ι ⊕ κ))) =
      (swapLetters x y u).map (Sum.map Sum.inl Sum.inl) := by
    unfold swapLetters
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply]
    exact hL.swap_apply x y z
  unfold inContext
  rw [swapLetters_append, swapLetters_append, swapLetters_of_not_mem (hn p x) (hn p y),
    swapLetters_of_not_mem (hn q x) (hn q y), hm]

theorem deleteArrow_inContext (p q : List (κ ⊕ κ)) (u : List (ι ⊕ ι)) (a : ι) :
    deleteArrow (Sum.inl a) (inContext p q u) = inContext p q (deleteArrow a u) := by
  have hn : ∀ (r : List (κ ⊕ κ)),
      (Sum.inl a : ι ⊕ κ) ∉ arrows (r.map (Sum.map Sum.inr Sum.inr)) := by
    intro r hr
    obtain ⟨k, _, hk⟩ := arrows_map_subset _ _ hr
    simp at hk
  have hm : deleteArrow (Sum.inl a : ι ⊕ κ) (u.map (Sum.map Sum.inl Sum.inl)) =
      (deleteArrow a u).map (Sum.map Sum.inl Sum.inl) := by
    unfold deleteArrow
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp [arrowOf_map]
  unfold inContext
  rw [deleteArrow_append, deleteArrow_append, deleteArrow_of_not_mem (hn p),
    deleteArrow_of_not_mem (hn q), hm]

theorem triangleSwap_inContext (p q : List (κ ⊕ κ)) (u : List (ι ⊕ ι)) (a b c : ι) :
    triangleSwap (Sum.inl a) (Sum.inl b) (Sum.inl c) (inContext p q u) =
      inContext p q (triangleSwap a b c u) := by
  unfold triangleSwap
  rw [← swapLetters_inContext, ← swapLetters_inContext, ← swapLetters_inContext]
  rfl

end Context

theorem infix_inContext (p q : List (κ ⊕ κ)) {u : List (ι ⊕ ι)} {x y : ι ⊕ ι}
    (h : [x, y] <:+: u) :
    [Sum.map Sum.inl Sum.inl x, Sum.map Sum.inl Sum.inl y] <:+: inContext p q u := by
  unfold inContext
  exact ((h.map (Sum.map Sum.inl Sum.inl)).trans (List.infix_append' _ _ _))

/-! ### Juxtaposition -/

/-- The juxtaposition of two diagrams is the first placed before the second as context. -/
theorem juxtapose_eq_inContext (D E : ArrowDiagram) :
    D.juxtapose E = ofWord (inContext [] E.word D.word) := by
  unfold juxtapose inContext
  simp

section Juxtapose

variable [DecidableEq ι] [DecidableEq κ]

/-- Concatenating two words with disjoint names, in terms of a context on the left. -/
theorem ofWord_append_eq_inContext (u : List (ι ⊕ ι)) (v : List (κ ⊕ κ)) :
    ofWord (u.map (Sum.map Sum.inl Sum.inl) ++ v.map (Sum.map Sum.inr Sum.inr)) =
      ofWord (inContext u [] v) := by
  have e : inContext u [] v = (u.map (Sum.map Sum.inl Sum.inl) ++
      v.map (Sum.map Sum.inr Sum.inr)).map (Sum.map Sum.swap Sum.swap) := by
    unfold inContext
    simp only [List.map_append, List.map_map, List.map_nil, List.append_nil]
    refine congrArg₂ _ (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_) <;>
    cases x <;> rfl
  rw [e, ofWord_map _ _ Sum.swap_leftInverse.injective.injOn]

/-- The juxtaposition of the diagrams of two valid words is the diagram of their
concatenation, the arrows of the two words being kept apart. -/
theorem juxtapose_ofWord {u : List (ι ⊕ ι)} {v : List (κ ⊕ κ)} (hu : Valid u) (hv : Valid v) :
    (ofWord u).juxtapose (ofWord v) =
      ofWord (u.map (Sum.map Sum.inl Sum.inl) ++ v.map (Sum.map Sum.inr Sum.inr)) := by
  rw [juxtapose_eq_inContext, ofWord_inContext_word _ _ hu]
  have e : inContext [] (ofWord v).word u = u.map (Sum.map Sum.inl Sum.inl) ++
      (ofWord v).word.map (Sum.map Sum.inr Sum.inr) := by
    unfold inContext; simp
  rw [e, ofWord_append_eq_inContext, ofWord_inContext_word _ _ hv, ofWord_append_eq_inContext]

end Juxtapose

/-- Juxtaposition of arrow diagrams is associative. -/
theorem juxtapose_assoc (D E G : ArrowDiagram) :
    (D.juxtapose E).juxtapose G = D.juxtapose (E.juxtapose G) := by
  have hD := D.valid_word
  have hE := E.valid_word
  have hG := G.valid_word
  have e1 : D.juxtapose E = ofWord (D.word.map (Sum.map Sum.inl Sum.inl) ++
      E.word.map (Sum.map Sum.inr Sum.inr)) := rfl
  have e2 : E.juxtapose G = ofWord (E.word.map (Sum.map Sum.inl Sum.inl) ++
      G.word.map (Sum.map Sum.inr Sum.inr)) := rfl
  rw [e1, e2]
  conv_lhs => rw [← ofWord_word G]
  conv_rhs => rw [← ofWord_word D]
  rw [juxtapose_ofWord (valid_append_map hD hE) hG, juxtapose_ofWord hD (valid_append_map hE hG),
    ← ofWord_map _ _ (Equiv.sumAssoc ℕ ℕ ℕ).injective.injOn]
  congr 1
  simp only [List.map_append, List.map_map]
  rw [List.append_assoc]
  refine congrArg₂ _ (List.map_congr_left fun x _ => ?_) (congrArg₂ _
    (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_)) <;>
  cases x <;> rfl

/-- The empty diagram is a left unit for juxtaposition. -/
theorem nil_juxtapose (D : ArrowDiagram) (h : IsArrowWord []) :
    (ArrowDiagram.mk [] h).juxtapose D = D := by
  unfold juxtapose
  simp only [List.map_nil, List.nil_append]
  rw [ofWord_map _ _ Sum.inr_injective.injOn, ofWord_word]

/-- The empty diagram is a right unit for juxtaposition. -/
theorem juxtapose_nil (D : ArrowDiagram) (h : IsArrowWord []) :
    D.juxtapose (ArrowDiagram.mk [] h) = D := by
  unfold juxtapose
  simp only [List.map_nil, List.append_nil]
  rw [ofWord_map _ _ Sum.inl_injective.injOn, ofWord_word]

/-- The word of a diagram followed by the word of a second diagram, the arrows of the second
renumbered after those of the first, is an arrow word. -/
theorem isArrowWord_append_shift (D E : ArrowDiagram) :
    IsArrowWord (D.word ++ E.word.map (Sum.map (D.degree + ·) (D.degree + ·))) := by
  have hD := D.isArrowWord
  have hE := E.isArrowWord
  have ht : tails (D.word ++ E.word.map (Sum.map (D.degree + ·) (D.degree + ·))) =
      List.range (D.degree + E.degree) := by
    rw [tails_append, tails_map, List.range_add, hE.1]
    exact congrArg₂ _ hD.1 rfl
  refine ⟨?_, ?_⟩
  · rw [ht, List.length_range]
  · rw [tails_append, heads_append, tails_map, heads_map]
    exact hD.2.append (hE.2.map _)

/-- The word of a juxtaposition: the word of the first diagram followed by the word of the
second, whose arrows are renumbered after those of the first. -/
theorem word_juxtapose (D E : ArrowDiagram) :
    (D.juxtapose E).word = D.word ++ E.word.map (Sum.map (D.degree + ·) (D.degree + ·)) := by
  have hv := valid_append_map D.valid_word E.valid_word
  have hinj : Set.InjOn (Sum.elim id (D.degree + ·) : ℕ ⊕ ℕ → ℕ)
      (arrows (D.word.map (Sum.map Sum.inl Sum.inl) ++ E.word.map (Sum.map Sum.inr Sum.inr))) := by
    have hlt : ∀ a ∈ arrows D.word, a < D.degree := by
      intro a ha
      have : a ∈ tails D.word := (D.valid_word.mem_arrows_iff).1 ha
      rw [D.isArrowWord.1] at this
      exact List.mem_range.1 this
    intro x hx y hy hxy
    rw [arrows_append] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    obtain ⟨a, ha, rfl⟩ := arrows_map_subset _ _ hx <;>
    obtain ⟨b, hb, rfl⟩ := arrows_map_subset _ _ hy <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id] at hxy
    · rw [hxy]
    · have := hlt a ha; omega
    · have := hlt b hb; omega
    · congr 1; omega
  have e : (D.word.map (Sum.map Sum.inl Sum.inl) ++ E.word.map (Sum.map Sum.inr Sum.inr)).map
      (Sum.map (Sum.elim id (D.degree + ·)) (Sum.elim id (D.degree + ·))) =
      D.word ++ E.word.map (Sum.map (D.degree + ·) (D.degree + ·)) := by
    simp only [List.map_append, List.map_map]
    refine congrArg₂ _ ?_ (List.map_congr_left fun x _ => ?_)
    · conv_rhs => rw [← List.map_id D.word]
      refine List.map_congr_left fun x _ => ?_
      cases x <;> rfl
    · cases x <;> rfl
  have h := isArrowWord_append_shift D E
  unfold juxtapose
  rw [← ofWord_map _ _ hinj, e, word_ofWord (isArrowWord_renumber_iff.1 ?_),
    renumber_eq_self h.1 h.2]
  rw [renumber_eq_self h.1 h.2]
  exact h

/-- The number of arrows of a juxtaposition is the sum of the numbers of arrows. -/
theorem degree_juxtapose (D E : ArrowDiagram) :
    (D.juxtapose E).degree = D.degree + E.degree := by
  rw [degree, word_juxtapose, tails_append, tails_map, List.length_append, List.length_map]
  rfl

namespace ArrowSpace

/-- Placing every diagram of a formal combination between two context words. -/
noncomputable def contextMap [DecidableEq κ] (p q : List (κ ⊕ κ)) :
    (ArrowDiagram →₀ ℚ) →ₗ[ℚ] (ArrowDiagram →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ fun D => ofWord (inContext p q D.word)

theorem contextMap_single [DecidableEq κ] (p q : List (κ ⊕ κ)) (D : ArrowDiagram) (c : ℚ) :
    contextMap p q (Finsupp.single D c) = Finsupp.single (ofWord (inContext p q D.word)) c := by
  simp [contextMap]

theorem contextMap_sixComb [DecidableEq κ] (p q : List (κ ⊕ κ)) (D : ArrowDiagram) {a b c : ℕ}
    (ha : a ∈ tails D.word) (hb : b ∈ tails D.word) (hc : c ∈ tails D.word) :
    contextMap p q (sixComb D.word a b c) =
      sixComb (inContext p q D.word) (Sum.inl a) (Sum.inl b) (Sum.inl c) := by
  have hD := D.valid_word
  have hT := hD.triangleSwap ha hb hc
  unfold sixComb
  simp only [map_add, map_sub, contextMap_single]
  rw [ofWord_inContext_word _ _ (hD.deleteArrow c), ofWord_inContext_word _ _ (hD.deleteArrow b),
    ofWord_inContext_word _ _ (hD.deleteArrow a), ofWord_inContext_word _ _ (hT.deleteArrow c),
    ofWord_inContext_word _ _ (hT.deleteArrow b), ofWord_inContext_word _ _ (hT.deleteArrow a)]
  simp only [triangleSwap_inContext, deleteArrow_inContext]

/-- The relations among arrow diagrams hold in every context. -/
theorem contextMap_mem [DecidableEq κ] {p q : List (κ ⊕ κ)} (hpq : Valid (p ++ q))
    {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) : contextMap p q r ∈ arrowRelations := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, ⟨hac, h1, h2, h3⟩, rfl⟩
  · refine Or.inl ⟨ofWord (inContext p q D.word), ofWord (inContext p q D'.word), ?_,
      by simp [contextMap_single, map_sub]⟩
    have hW := valid_inContext hpq D.valid_word
    rcases h with ⟨a, _, b, _, hinf, rfl⟩ | ⟨a, _, hinf, rfl⟩
    · left
      have hX := D.valid_word.swapLetters (hinf.subset (by simp) : Sum.inl a ∈ D.word)
        (hinf.subset (by simp) : Sum.inl b ∈ D.word)
      rw [ofWord_inContext_word _ _ hX, ← swapLetters_inContext]
      exact tcPair_ofWord hW (infix_inContext p q hinf)
    · right
      have hX := D.valid_word.swapLetters (hinf.subset (by simp) : Sum.inl a ∈ D.word)
        (hinf.subset (by simp) : Sum.inr a ∈ D.word)
      rw [ofWord_inContext_word _ _ hX, ← swapLetters_inContext]
      exact riPair_ofWord hW (infix_inContext p q hinf)
  · rw [sum_sixTerms, contextMap_sixComb p q D (mem_tails.2 (h1.subset (by simp)))
      (mem_tails.2 (h1.subset (by simp))) (mem_tails.2 (h2.subset (by simp)))]
    exact sixComb_mem (valid_inContext hpq D.valid_word)
      (fun e => hac (Sum.inl_injective e)) (infix_inContext p q h1) (infix_inContext p q h2)
      (infix_inContext p q h3)

theorem freeMul_single_single (D E : ArrowDiagram) (a b : ℚ) :
    freeMul (Finsupp.single D a) (Finsupp.single E b) =
      Finsupp.single (D.juxtapose E) (a * b) := by
  simp [freeMul, Finsupp.smul_single]

theorem freeMul_single_right (x : ArrowDiagram →₀ ℚ) (E : ArrowDiagram) (b : ℚ) :
    freeMul x (Finsupp.single E b) = b • contextMap ([] : List (ℕ ⊕ ℕ)) E.word x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single D a =>
    rw [freeMul_single_single, contextMap_single, juxtapose_eq_inContext, Finsupp.smul_single,
      smul_eq_mul, mul_comm]

theorem freeMul_single_left (E : ArrowDiagram) (b : ℚ) (y : ArrowDiagram →₀ ℚ) :
    freeMul (Finsupp.single E b) y = b • contextMap E.word ([] : List (ℕ ⊕ ℕ)) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single D a =>
    rw [freeMul_single_single, contextMap_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    exact ofWord_append_eq_inContext E.word D.word

/-- The relations among arrow diagrams form a right ideal for juxtaposition. -/
theorem freeMul_mem_span_left {r : ArrowDiagram →₀ ℚ}
    (hr : r ∈ Submodule.span ℚ arrowRelations) (y : ArrowDiagram →₀ ℚ) :
    freeMul r y ∈ Submodule.span ℚ arrowRelations := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single E b =>
    rw [freeMul_single_right]
    refine Submodule.smul_mem _ _ ?_
    induction hr using Submodule.span_induction with
    | mem r hr =>
      exact Submodule.subset_span (contextMap_mem (by simpa using E.valid_word) hr)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The relations among arrow diagrams form a left ideal for juxtaposition. -/
theorem freeMul_mem_span_right (x : ArrowDiagram →₀ ℚ) {r : ArrowDiagram →₀ ℚ}
    (hr : r ∈ Submodule.span ℚ arrowRelations) :
    freeMul x r ∈ Submodule.span ℚ arrowRelations := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  | single E b =>
    rw [freeMul_single_left]
    refine Submodule.smul_mem _ _ ?_
    induction hr using Submodule.span_induction with
    | mem r hr =>
      exact Submodule.subset_span (contextMap_mem (by simpa using E.valid_word) hr)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Juxtaposition of formal combinations of arrow diagrams is associative. -/
theorem freeMul_assoc (x y z : ArrowDiagram →₀ ℚ) :
    freeMul (freeMul x y) z = freeMul x (freeMul y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single D a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single E b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | single G c => simp only [freeMul_single_single, juxtapose_assoc, mul_assoc]

/-- The empty diagram is a left unit for the juxtaposition of formal combinations. -/
theorem single_nil_freeMul (h : IsArrowWord []) (x : ArrowDiagram →₀ ℚ) :
    freeMul (Finsupp.single ⟨[], h⟩ 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | single D a => rw [freeMul_single_single, nil_juxtapose, one_mul]

/-- The empty diagram is a right unit for the juxtaposition of formal combinations. -/
theorem freeMul_single_nil (h : IsArrowWord []) (x : ArrowDiagram →₀ ℚ) :
    freeMul x (Finsupp.single ⟨[], h⟩ 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single D a => rw [freeMul_single_single, juxtapose_nil, mul_one]

theorem coe_freeComponent_single (m : ℕ) (D : ArrowDiagram) (c : ℚ) :
    ((freeComponent m (Finsupp.single D c) : degreePart m) : ArrowSpace) =
      if D.degree = m then c • of D else 0 := by
  unfold freeComponent
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs with h <;> simp

theorem mk_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    (Submodule.Quotient.mk r : ArrowSpace) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)

/-- The relations among arrow diagrams are homogeneous: each of their homogeneous parts
vanishes in the space of arrow diagrams. -/
theorem freeComponent_eq_zero_of_mem (m : ℕ) {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    freeComponent m r = 0 := by
  have hr0 := mk_eq_zero_of_mem hr
  apply Subtype.ext
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, ⟨hac, h1, h2, h3⟩, rfl⟩
  · have hdeg : D'.degree = D.degree := by
      rcases h with ⟨a, _, b, _, hinf, rfl⟩ | ⟨a, _, hinf, rfl⟩
      · exact degree_ofWord_swapLetters D (hinf.subset (by simp) : Sum.inl a ∈ D.word)
          (hinf.subset (by simp) : Sum.inl b ∈ D.word)
      · exact degree_ofWord_swapLetters D (hinf.subset (by simp) : Sum.inl a ∈ D.word)
          (hinf.subset (by simp) : Sum.inr a ∈ D.word)
    rw [map_sub, Submodule.coe_sub, coe_freeComponent_single, coe_freeComponent_single, hdeg]
    simp only [one_smul]
    split_ifs
    · rw [Submodule.Quotient.mk_sub] at hr0
      exact hr0
    · simp
  · rw [sum_sixTerms] at hr0 ⊢
    have hD := D.valid_word
    have ma : a ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
    have mb : b ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
    have mc : c ∈ tails D.word := mem_tails.2 (h2.subset (by simp))
    have hp := triangleSwap_perm hD ma mb mc
    have hT := hD.triangleSwap ma mb mc
    have hl : (tails (triangleSwap a b c D.word)).length = (tails D.word).length :=
      (Perm.tails hp).length_eq
    have d1 := degree_ofWord_deleteArrow hD mc
    have d2 := degree_ofWord_deleteArrow hD mb
    have d3 := degree_ofWord_deleteArrow hD ma
    have d4 := degree_ofWord_deleteArrow hT ((Perm.tails hp).mem_iff.2 mc)
    have d5 := degree_ofWord_deleteArrow hT ((Perm.tails hp).mem_iff.2 mb)
    have d6 := degree_ofWord_deleteArrow hT ((Perm.tails hp).mem_iff.2 ma)
    rw [hl] at d4 d5 d6
    have e2 : (ofWord (deleteArrow b D.word)).degree = (ofWord (deleteArrow c D.word)).degree := by
      omega
    have e3 : (ofWord (deleteArrow a D.word)).degree = (ofWord (deleteArrow c D.word)).degree := by
      omega
    have e4 : (ofWord (deleteArrow c (triangleSwap a b c D.word))).degree =
        (ofWord (deleteArrow c D.word)).degree := by omega
    have e5 : (ofWord (deleteArrow b (triangleSwap a b c D.word))).degree =
        (ofWord (deleteArrow c D.word)).degree := by omega
    have e6 : (ofWord (deleteArrow a (triangleSwap a b c D.word))).degree =
        (ofWord (deleteArrow c D.word)).degree := by omega
    unfold sixComb at hr0 ⊢
    simp only [map_add, map_sub, Submodule.coe_add, Submodule.coe_sub, coe_freeComponent_single,
      e2, e3, e4, e5, e6, one_smul]
    split_ifs
    · simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add] at hr0
      exact hr0
    · simp

theorem span_le_ker_freeComponent (m : ℕ) :
    Submodule.span ℚ arrowRelations ≤ LinearMap.ker (freeComponent m) :=
  Submodule.span_le.2 fun _ hr => freeComponent_eq_zero_of_mem m hr

theorem span_le_ker_freeMul :
    Submodule.span ℚ arrowRelations ≤
      LinearMap.ker (freeMul.compr₂ (Submodule.mkQ (Submodule.span ℚ arrowRelations))) := by
  intro r hr
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun y => ?_
  simpa using freeMul_mem_span_left hr y

theorem span_le_ker_freeMul_flip :
    Submodule.span ℚ arrowRelations ≤
      LinearMap.ker (freeMul.compr₂ (Submodule.mkQ (Submodule.span ℚ arrowRelations))).flip := by
  intro r hr
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun x => ?_
  simpa using freeMul_mem_span_right x hr

end ArrowSpace

end WKnot
