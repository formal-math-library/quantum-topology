import Canon.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.ArrowDiagram
import Canon.Lemmas.WKnot.Juxtaposition
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The Gauss diagram of a signed word

The Gauss diagram `LongGaussDiagram.ofWord w` is defined on valid signed words by
renumbering, does not depend on the names of the arrows, and gives back every Gauss diagram
from its own word.
-/

namespace WKnot

open List

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The renumbering of a signed word is a Gauss word exactly when the word is valid. -/
theorem isGaussWord_renumberSigned_iff {w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} :
    IsGaussWord (renumberSigned w) ↔ Valid w :=
  renumberSigned_isGaussWord_iff

namespace LongGaussDiagram

theorem ext_word {G G' : LongGaussDiagram} (h : G.word = G'.word) : G = G' := by
  cases G; cases G'; simp only [mk.injEq]; exact h

theorem word_ofWord {w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (h : Valid w) :
    (ofWord w).word = renumberSigned w := by
  simp [ofWord, isGaussWord_renumberSigned_iff.2 h]

theorem ofWord_of_not_valid {w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (h : ¬ Valid w) :
    ofWord w = ⟨[], by decide⟩ := by
  simp [ofWord, isGaussWord_renumberSigned_iff, h]

/-- The Gauss diagram of a signed word does not depend on the names of the arrows. -/
theorem ofWord_map (f : ι × ℤˣ → κ × ℤˣ) (hs : ∀ a, (f a).2 = a.2)
    (w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) (hf : Set.InjOn f (arrows w)) :
    ofWord (w.map (Sum.map f f)) = ofWord w := by
  unfold ofWord
  simp only [renumberSigned_map f hs w hf]

theorem valid_word (G : LongGaussDiagram) : Valid G.word :=
  valid_of_map_fst_eq_range G.isGaussWord.1 G.isGaussWord.2

theorem renumberSigned_word (G : LongGaussDiagram) : renumberSigned G.word = G.word :=
  renumberSigned_eq_self G.isGaussWord.1 G.isGaussWord.2

/-- Every Gauss diagram is the Gauss diagram of its own word. -/
theorem ofWord_word (G : LongGaussDiagram) : ofWord G.word = G :=
  ext_word (by rw [word_ofWord G.valid_word, renumberSigned_word])

/-- Making no crossing virtual changes nothing. -/
theorem erase_empty (G : LongGaussDiagram) : G.erase ∅ = G := by
  unfold erase
  simp only [Finset.notMem_empty, not_false_eq_true, decide_true, filter_true]
  exact ofWord_word G

/-- Only the crossings of a diagram carry a sign. -/
theorem fst_injOn_tails_word (G : LongGaussDiagram) :
    ∀ a ∈ tails G.word, ∀ b ∈ tails G.word, a.1 = b.1 → a = b := by
  have h : ((tails G.word).map Prod.fst).Nodup := by
    rw [G.isGaussWord.1]
    exact nodup_range
  exact fun a ha b hb e => inj_on_of_nodup_map h ha hb e

theorem tails_filter_mem (G : LongGaussDiagram) (M : Finset ℕ) :
    tails (G.word.filter fun x => decide ((arrowOf x).1 ∈ M)) =
      (tails G.word).filter fun a => decide (a.1 ∈ M) :=
  tails_filter_arrowOf (fun a => decide (a.1 ∈ M)) G.word

/-- The passages through the crossings in `M`, without their signs, form a valid word. -/
theorem valid_filter_map_fst (G : LongGaussDiagram) (M : Finset ℕ) :
    Valid ((G.word.filter fun x => decide ((arrowOf x).1 ∈ M)).map
      (Sum.map Prod.fst Prod.fst)) := by
  refine (G.valid_word.filter fun a => decide (a.1 ∈ M)).map fun a ha b hb e => ?_
  rw [G.tails_filter_mem M] at ha hb
  exact G.fst_injOn_tails_word a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 e

theorem length_filter_range_mem {M : Finset ℕ} {n : ℕ} (h : M ⊆ Finset.range n) :
    ((List.range n).filter fun i => decide (i ∈ M)).length = M.card := by
  have hnd : ((List.range n).filter fun i => decide (i ∈ M)).Nodup := nodup_range.filter _
  rw [← toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp only [mem_toFinset, mem_filter, mem_range, decide_eq_true_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨Finset.mem_range.1 (h h'), h'⟩⟩

/-- The word of the passages through the crossings in a set `M` of crossings has one arrow
for each element of `M`. -/
theorem length_tails_filter_map_fst (G : LongGaussDiagram) {M : Finset ℕ}
    (h : M ⊆ Finset.range G.crossings) :
    (tails ((G.word.filter fun x => decide ((arrowOf x).1 ∈ M)).map
      (Sum.map Prod.fst Prod.fst))).length = M.card := by
  rw [tails_map, G.tails_filter_mem M, ← length_filter_range_mem h, crossings,
    ← G.isGaussWord.1, filter_map]
  rfl

/-- The sum of the signs of the crossings of a diagram. -/
def signSum (G : LongGaussDiagram) : ℤ :=
  ((tails G.word).map fun a => ((a.2 : ℤˣ) : ℤ)).sum

theorem signSum_ofWord {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))} (h : Valid w) :
    signSum (ofWord w) = ((tails w).map fun a => ((a.2 : ℤˣ) : ℤ)).sum := by
  rw [signSum, word_ofWord h, tails_renumberSigned, map_map]
  rfl

theorem sum_map_filter_ne {α : Type*} [DecidableEq α] (f : α → ℤ) {l : List α} (hl : l.Nodup)
    {a : α} (ha : a ∈ l) :
    ((l.filter fun x => decide (x ≠ a)).map f).sum = (l.map f).sum - f a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      have : (l.filter fun y => decide (y ≠ x)) = l :=
        filter_eq_self.2 fun y hy => by
          have hyx : y ≠ x := fun e => hl.1 (e ▸ hy)
          simpa using hyx
      rw [filter_cons, if_neg (by simp), this, map_cons, sum_cons]
      omega
    · have ha' : a ∈ l := (mem_cons.1 ha).resolve_left fun e => hx e.symm
      simp only [filter_cons, ne_eq, hx, not_false_eq_true, decide_true, if_true, map_cons,
        sum_cons, ih hl.2 ha']
      omega

/-- The sum of the signs of the crossings is unchanged by every move. -/
theorem signSum_eq_of_wMove {G G' : LongGaussDiagram} (h : WMove G G') :
    signSum G = signSum G' := by
  have hv : Valid G.word := G.valid_word
  have perm_case : ∀ w' : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)), w' ~ G.word →
      signSum G = signSum (ofWord w') := fun w' hp => by
    rw [signSum_ofWord (hv.perm hp.symm), signSum]
    exact ((Perm.tails hp).map _).sum_eq.symm
  rcases h with ⟨a, ha, -, rfl⟩ | ⟨a, ha, b, hb, hab, -, -, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, -, -, -, -, -, -, rfl⟩ | ⟨a, ha, b, hb, -, rfl⟩
  · exact perm_case _ (swapLetters_perm (mem_tails.1 ha)
      (hv.inr_mem_iff.2 (mem_tails.1 ha)) hv.nodup)
  · rw [signSum_ofWord ((hv.deleteArrow a).deleteArrow b), signSum, tails_deleteArrow,
      tails_deleteArrow]
    have hab' : ((b.2 : ℤˣ) : ℤ) = -((a.2 : ℤˣ) : ℤ) := by rw [hab]; simp
    have hne : b ≠ a := by
      rintro rfl
      rcases Int.units_eq_one_or b.2 with h | h <;> rw [h] at hab' <;> simp at hab'
    have hb' : b ∈ (tails G.word).filter fun x => decide (x ≠ a) :=
      mem_filter.2 ⟨hb, by simpa using hne⟩
    rw [sum_map_filter_ne _ (hv.1.filter _) hb', sum_map_filter_ne _ hv.1 ha]
    omega
  · exact perm_case _ (triangleSwap_perm hv ha hb hc)
  · exact perm_case _ (swapLetters_perm (mem_tails.1 ha) (mem_tails.1 hb) hv.nodup)

/-- The sum of the signs of the crossings is an invariant of long w-knots. -/
theorem signSum_eq_of_mk_eq {G G' : LongGaussDiagram} (h : LongWKnot.mk G = LongWKnot.mk G') :
    signSum G = signSum G' :=
  congrArg (Quot.lift signSum fun _ _ => signSum_eq_of_wMove) h

end LongGaussDiagram

/-- Every long w-knot has a diagram. -/
theorem LongWKnot.exists_mk_eq (K : LongWKnot) : ∃ G, LongWKnot.mk G = K :=
  Quot.exists_rep K

/-! ### The moves on valid signed words over any names -/

/-- An injective map preserves and reflects consecutive pairs of letters. -/
theorem pair_infix_map_iff {α β : Type*} {f : α → β} {w : List α} {p q : α}
    (hf : ∀ y ∈ w, ∀ z ∈ w, f y = f z → y = z) (hp : p ∈ w) (hq : q ∈ w) :
    [f p, f q] <:+: w.map f ↔ [p, q] <:+: w := by
  constructor
  · intro h
    obtain ⟨u', v', e⟩ := pair_infix_iff.1 h
    obtain ⟨u, m, rfl, -, hm⟩ := map_eq_append_iff.1 e
    obtain ⟨p', m', rfl, hp', hm'⟩ := map_eq_cons_iff.1 hm
    obtain ⟨q', v, rfl, hq', -⟩ := map_eq_cons_iff.1 hm'
    have e1 : p' = p := hf p' (by simp) p hp hp'
    have e2 : q' = q := hf q' (by simp) q hq hq'
    subst e1 e2
    exact pair_infix_iff.2 ⟨u, v, rfl⟩
  · intro h
    simpa using h.map f

theorem adjacent_map {f : ι → κ} {w : List (ι ⊕ ι)} {p q : ι ⊕ ι}
    (h : Adjacent w p q) : Adjacent (w.map (Sum.map f f)) (Sum.map f f p) (Sum.map f f q) := by
  rcases h with h | h
  · exact Or.inl (by simpa using h.map (Sum.map f f))
  · exact Or.inr (by simpa using h.map (Sum.map f f))

theorem orderSign_map {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w))
    {p q : ι ⊕ ι} (hp : p ∈ w) (hq : q ∈ w) :
    orderSign (w.map (Sum.map f f)) (Sum.map f f p) (Sum.map f f q) = orderSign w p q := by
  unfold orderSign
  exact if_congr (pair_infix_map_iff (fun y hy z hz e => map_letter_injOn hf hy hz e) hp hq)
    rfl rfl

theorem arrows_swapLetters {w : List (ι ⊕ ι)} {x y : ι ⊕ ι} (hx : x ∈ w) (hy : y ∈ w)
    (hw : w.Nodup) : arrows (swapLetters x y w) = arrows w :=
  arrows_perm (swapLetters_perm hx hy hw)

namespace LongGaussDiagram

/-- The word of the diagram of a valid signed word, as the image of the word under the
renumbering of its arrows. -/
theorem word_ofWord_eq_map {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x) :
    (ofWord x).word = x.map (Sum.map (fun a => ((tails x).idxOf a, a.2))
      fun a => ((tails x).idxOf a, a.2)) := by
  rw [word_ofWord hv, renumberSigned_eq_map]

end LongGaussDiagram

section Moves

variable {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}

/-- Overcrossings commute, for a valid signed word over any names. -/
theorem ocMove_ofWord (hv : Valid x) {a b : ι × ℤˣ} (h : [Sum.inl a, Sum.inl b] <:+: x) :
    OCMove (LongGaussDiagram.ofWord x)
      (LongGaussDiagram.ofWord (swapLetters (Sum.inl a) (Sum.inl b) x)) := by
  have ha : Sum.inl a ∈ x := h.subset (by simp)
  have hb : Sum.inl b ∈ x := h.subset (by simp)
  have hinj := renumberSigned_injOn hv
  refine ⟨((tails x).idxOf a, a.2), ?_, ((tails x).idxOf b, b.2), ?_, ?_, ?_⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv, tails_map]
    exact mem_map.2 ⟨a, mem_tails.2 ha, rfl⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv, tails_map]
    exact mem_map.2 ⟨b, mem_tails.2 hb, rfl⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv]
    simpa using h.map (Sum.map (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2))
      fun a => ((tails x).idxOf a, a.2))
  · rw [LongGaussDiagram.word_ofWord_eq_map hv]
    have e := swapLetters_map hinj ha hb
    simp only [Sum.map_inl] at e
    rw [e]
    refine (LongGaussDiagram.ofWord_map (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2)) (fun _ => rfl) _ ?_).symm
    rw [arrows_swapLetters ha hb hv.nodup]
    exact hinj

/-- The spun first Reidemeister move, for a valid signed word over any names. -/
theorem r1sMove_ofWord (hv : Valid x) {a : ι × ℤˣ} (h : Adjacent x (Sum.inl a) (Sum.inr a)) :
    R1sMove (LongGaussDiagram.ofWord x)
      (LongGaussDiagram.ofWord (swapLetters (Sum.inl a) (Sum.inr a) x)) := by
  have ha : Sum.inl a ∈ x := by
    rcases h with h | h <;> exact h.subset (by simp)
  have ha' : Sum.inr a ∈ x := hv.inr_mem_iff.2 ha
  have hinj := renumberSigned_injOn hv
  refine ⟨((tails x).idxOf a, a.2), ?_, ?_, ?_⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv, tails_map]
    exact mem_map.2 ⟨a, mem_tails.2 ha, rfl⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv]
    exact adjacent_map h
  · rw [LongGaussDiagram.word_ofWord_eq_map hv]
    have e := swapLetters_map hinj ha ha'
    simp only [Sum.map_inl, Sum.map_inr] at e
    rw [e]
    refine (LongGaussDiagram.ofWord_map (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2)) (fun _ => rfl) _ ?_).symm
    rw [arrows_swapLetters ha ha' hv.nodup]
    exact hinj

/-- The second Reidemeister move, for a valid signed word over any names. -/
theorem r2Move_ofWord (hv : Valid x) {a b : ι × ℤˣ} (hab : b.2 = -a.2)
    (h1 : Adjacent x (Sum.inl a) (Sum.inl b)) (h2 : Adjacent x (Sum.inr a) (Sum.inr b)) :
    R2Move (LongGaussDiagram.ofWord x)
      (LongGaussDiagram.ofWord (deleteArrow b (deleteArrow a x))) := by
  have ha : Sum.inl a ∈ x := by
    rcases h1 with h | h <;> exact h.subset (by simp)
  have hb : Sum.inl b ∈ x := by
    rcases h1 with h | h <;> exact h.subset (by simp)
  have hinj := renumberSigned_injOn hv
  refine ⟨((tails x).idxOf a, a.2), ?_, ((tails x).idxOf b, b.2), ?_, hab, ?_, ?_, ?_⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv, tails_map]
    exact mem_map.2 ⟨a, mem_tails.2 ha, rfl⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv, tails_map]
    exact mem_map.2 ⟨b, mem_tails.2 hb, rfl⟩
  · rw [LongGaussDiagram.word_ofWord_eq_map hv]
    exact adjacent_map h1
  · rw [LongGaussDiagram.word_ofWord_eq_map hv]
    exact adjacent_map h2
  · rw [LongGaussDiagram.word_ofWord_eq_map hv]
    have e1 := deleteArrow_map hinj (Or.inl ha)
    have hinj' : Set.InjOn (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2)) (arrows (deleteArrow a x)) :=
      hinj.mono (arrows_filter_subset _ _)
    have hb' : b ∈ arrows (deleteArrow a x) := by
      refine Or.inl (mem_filter.2 ⟨hb, ?_⟩)
      have hne : b ≠ a := by
        rintro rfl
        have : (b.2 : ℤˣ) = -b.2 := hab
        rcases Int.units_eq_one_or b.2 with h | h <;> rw [h] at this <;> exact absurd this (by decide)
      exact decide_eq_true hne
    have e2 := deleteArrow_map hinj' hb'
    rw [e1, e2]
    exact (LongGaussDiagram.ofWord_map (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2)) (fun _ => rfl) _
      (hinj'.mono (arrows_filter_subset _ _))).symm

/-- The third Reidemeister move, for a valid signed word over any names. -/
theorem r3Move_ofWord (hv : Valid x) {a b c : ι × ℤˣ} (hac : a ≠ c)
    (h1 : Adjacent x (Sum.inl a) (Sum.inl b)) (h2 : Adjacent x (Sum.inr a) (Sum.inl c))
    (h3 : Adjacent x (Sum.inr b) (Sum.inr c))
    (s1 : a.2 * b.2 = orderSign x (Sum.inr a) (Sum.inl c) * orderSign x (Sum.inr b) (Sum.inr c))
    (s2 : b.2 * c.2 = orderSign x (Sum.inl a) (Sum.inl b) * orderSign x (Sum.inr a) (Sum.inl c)) :
    R3Move (LongGaussDiagram.ofWord x) (LongGaussDiagram.ofWord (triangleSwap a b c x)) := by
  have ha : Sum.inl a ∈ x := by
    rcases h1 with h | h <;> exact h.subset (by simp)
  have hb : Sum.inl b ∈ x := by
    rcases h1 with h | h <;> exact h.subset (by simp)
  have hc : Sum.inl c ∈ x := by
    rcases h2 with h | h <;> exact h.subset (by simp)
  have ha' : Sum.inr a ∈ x := hv.inr_mem_iff.2 ha
  have hb' : Sum.inr b ∈ x := hv.inr_mem_iff.2 hb
  have hc' : Sum.inr c ∈ x := hv.inr_mem_iff.2 hc
  have hinj := renumberSigned_injOn hv
  have hw := LongGaussDiagram.word_ofWord_eq_map hv
  refine ⟨((tails x).idxOf a, a.2), ?_, ((tails x).idxOf b, b.2), ?_, ((tails x).idxOf c, c.2), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, tails_map]
    exact mem_map.2 ⟨a, mem_tails.2 ha, rfl⟩
  · rw [hw, tails_map]
    exact mem_map.2 ⟨b, mem_tails.2 hb, rfl⟩
  · rw [hw, tails_map]
    exact mem_map.2 ⟨c, mem_tails.2 hc, rfl⟩
  · exact fun e => hac (hinj (Or.inl ha) (Or.inl hc) e)
  · rw [hw]; exact adjacent_map h1
  · rw [hw]; exact adjacent_map h2
  · rw [hw]; exact adjacent_map h3
  · rw [hw]
    have o1 := orderSign_map hinj ha' hc
    have o2 := orderSign_map hinj hb' hc'
    simp only [Sum.map_inl, Sum.map_inr] at o1 o2
    rw [o1, o2]
    exact s1
  · rw [hw]
    have o1 := orderSign_map hinj ha hb
    have o2 := orderSign_map hinj ha' hc
    simp only [Sum.map_inl, Sum.map_inr] at o1 o2
    rw [o1, o2]
    exact s2
  · rw [hw, triangleSwap_map hv (mem_tails.2 ha) (mem_tails.2 hb) (mem_tails.2 hc) hinj]
    refine (LongGaussDiagram.ofWord_map (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2)) (fun _ => rfl) _ ?_).symm
    rw [arrows_perm (triangleSwap_perm hv (mem_tails.2 ha) (mem_tails.2 hb) (mem_tails.2 hc))]
    exact hinj

end Moves

/-! ### Filters, exchanges of consecutive letters -/

theorem pair_infix_filter {α : Type*} {f : α → Bool} {p q : α} {w : List α}
    (h : [p, q] <:+: w) (hp : f p = true) (hq : f q = true) : [p, q] <:+: w.filter f := by
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
  exact pair_infix_iff.2 ⟨u.filter f, v.filter f, by simp [hp, hq]⟩

theorem swapLetters_comm (p q : ι ⊕ ι) (w : List (ι ⊕ ι)) :
    swapLetters p q w = swapLetters q p w := by
  unfold swapLetters
  rw [Equiv.swap_comm]

theorem filter_swapLetters {f : ι ⊕ ι → Bool} {p q : ι ⊕ ι} (h : f p = f q) (w : List (ι ⊕ ι)) :
    (swapLetters p q w).filter f = swapLetters p q (w.filter f) := by
  unfold swapLetters
  rw [filter_map]
  congr 1
  refine filter_congr fun z _ => ?_
  simp only [Function.comp_apply]
  by_cases hzp : z = p
  · subst hzp; simp [h]
  by_cases hzq : z = q
  · subst hzq; simp [h]
  rw [Equiv.swap_apply_of_ne_of_ne hzp hzq]

/-- Exchanging two consecutive letters changes nothing once one of them is removed. -/
theorem filter_swapLetters_of_pair {f : ι ⊕ ι → Bool} {p q : ι ⊕ ι} {w : List (ι ⊕ ι)}
    (hw : w.Nodup) (h : [p, q] <:+: w ∨ [q, p] <:+: w) (hf : ¬ (f p = true ∧ f q = true)) :
    (swapLetters p q w).filter f = w.filter f := by
  have key : ∀ {p q : ι ⊕ ι}, [p, q] <:+: w → ¬ (f p = true ∧ f q = true) →
      (swapLetters p q w).filter f = w.filter f := by
    intro p q h hf
    obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
    obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hw
    rw [swapLetters_pair h1 h2 h3 h4]
    cases hp : f p <;> cases hq : f q <;> simp_all
  rcases h with h | h
  · exact key h hf
  · rw [swapLetters_comm]
    exact key h fun ⟨a, b⟩ => hf ⟨b, a⟩

theorem not_pair_infix_symm {α : Type*} [DecidableEq α] {p q : α} {w : List α} (hw : w.Nodup)
    (h : [q, p] <:+: w) : ¬ [p, q] <:+: w := by
  intro h'
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
  obtain ⟨u', v', e⟩ := pair_infix_iff.1 h'
  obtain ⟨h1, h2, -, -, hne⟩ := nodup_pair hw
  have hw' := hw
  rw [e] at hw'
  obtain ⟨h1', h2', -, -, -⟩ := nodup_pair hw'
  have i1 : (u ++ q :: p :: v).idxOf q = u.length := by
    rw [idxOf_append_of_notMem h1]; simp
  have i2 : (u ++ q :: p :: v).idxOf p = u.length + 1 := by
    rw [idxOf_append_of_notMem h2, idxOf_cons_ne _ hne]; simp
  have i3 : (u' ++ p :: q :: v').idxOf p = u'.length := by
    rw [idxOf_append_of_notMem h1']; simp
  have i4 : (u' ++ p :: q :: v').idxOf q = u'.length + 1 := by
    rw [idxOf_append_of_notMem h2', idxOf_cons_ne _ (Ne.symm hne)]; simp
  rw [e] at i1 i2
  omega

theorem orderSign_filter {f : ι ⊕ ι → Bool} {p q : ι ⊕ ι} {w : List (ι ⊕ ι)} (hw : w.Nodup)
    (h : Adjacent w p q) (hp : f p = true) (hq : f q = true) :
    orderSign (w.filter f) p q = orderSign w p q := by
  unfold orderSign
  rcases h with h | h
  · rw [if_pos h, if_pos (pair_infix_filter h hp hq)]
  · rw [if_neg (not_pair_infix_symm hw h),
      if_neg (not_pair_infix_symm (hw.filter f) (pair_infix_filter h hq hp))]

theorem adjacent_filter {f : ι ⊕ ι → Bool} {p q : ι ⊕ ι} {w : List (ι ⊕ ι)}
    (h : Adjacent w p q) (hp : f p = true) (hq : f q = true) : Adjacent (w.filter f) p q :=
  h.imp (fun h => pair_infix_filter h hp hq) fun h => pair_infix_filter h hq hp

theorem pair_infix_swapLetters {p q r s : ι ⊕ ι} {w : List (ι ⊕ ι)} (h : [p, q] <:+: w)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    [p, q] <:+: swapLetters r s w := by
  have := h.map (Equiv.swap r s)
  unfold swapLetters
  simpa [Equiv.swap_apply_of_ne_of_ne hpr hps, Equiv.swap_apply_of_ne_of_ne hqr hqs] using this

/-- Remove from a word the arrows in `T`. -/
def eraseArrows (T : Finset ι) (w : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  w.filter fun l => decide (arrowOf l ∉ T)

theorem eraseArrows_empty (w : List (ι ⊕ ι)) : eraseArrows ∅ w = w := by
  simp [eraseArrows]

theorem Valid.eraseArrows {w : List (ι ⊕ ι)} (h : Valid w) (T : Finset ι) :
    Valid (eraseArrows T w) :=
  h.filter fun a => decide (a ∉ T)

theorem eraseArrows_insert (a : ι) (T : Finset ι) (w : List (ι ⊕ ι)) :
    eraseArrows (insert a T) w = eraseArrows T (deleteArrow a w) := by
  unfold eraseArrows deleteArrow
  rw [filter_filter]
  refine filter_congr fun l _ => ?_
  simp only [Finset.mem_insert, not_or, Bool.decide_and, Bool.and_comm]

theorem deleteArrow_eraseArrows (a : ι) (T : Finset ι) (w : List (ι ⊕ ι)) :
    deleteArrow a (eraseArrows T w) = eraseArrows T (deleteArrow a w) := by
  unfold eraseArrows deleteArrow
  rw [filter_filter, filter_filter]
  refine filter_congr fun l _ => ?_
  rw [Bool.and_comm]

theorem tails_eraseArrows (T : Finset ι) (w : List (ι ⊕ ι)) :
    tails (eraseArrows T w) = (tails w).filter fun a => decide (a ∉ T) :=
  tails_filter_arrowOf (fun a => decide (a ∉ T)) w

theorem arrows_eraseArrows_subset (T : Finset ι) (w : List (ι ⊕ ι)) :
    arrows (eraseArrows T w) ⊆ arrows w :=
  arrows_filter_subset _ _

/-! ### Resolutions of signed words with semi-virtual arrows -/

/-- The sign of a signed arrow, as a rational number. -/
def sgn (a : ι × ℤˣ) : ℚ :=
  ((a.2 : ℤˣ) : ℤ)

omit [DecidableEq ι] in
theorem sgn_mul_self (a : ι × ℤˣ) : sgn a * sgn a = 1 := by
  unfold sgn
  rcases Int.units_eq_one_or a.2 with h | h <;> rw [h] <;> norm_num

/-- The resolution of a signed word in which the arrows in `M` are semi-virtual: the sum over
the sets `S` of semi-virtual arrows that are kept, the others being removed; a kept arrow
contributes its sign and a removed one the opposite of its sign. -/
noncomputable def resW (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) (M : Finset (ι × ℤˣ)) : LongWKnot →₀ ℚ :=
  ∑ S ∈ M.powerset, ((∏ a ∈ S, sgn a) * ∏ a ∈ M \ S, (-sgn a)) •
    Finsupp.single (LongWKnot.mk (LongGaussDiagram.ofWord (eraseArrows (M \ S) x))) 1

/-- Making one more arrow semi-virtual: the difference of the word and the word without that
arrow, times the sign of the arrow. -/
theorem resW_insert {a : ι × ℤˣ} {M : Finset (ι × ℤˣ)} (ha : a ∉ M)
    (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    resW x (insert a M) = sgn a • (resW x M - resW (deleteArrow a x) M) := by
  unfold resW
  rw [Finset.sum_powerset_insert ha, smul_sub, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hS' : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha, Finset.prod_insert hS',
      smul_smul]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hS' : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
    have ha' : a ∉ M \ S := fun h => ha (Finset.mem_sdiff.1 h).1
    rw [Finset.insert_sdiff_of_notMem _ hS', Finset.prod_insert ha', eraseArrows_insert,
      smul_smul, ← neg_smul]
    congr 1
    ring

theorem eraseArrows_map {f : ι → κ} {w : List (ι ⊕ ι)} {T : Finset ι}
    (hf : Set.InjOn f (arrows w ∪ ↑T)) :
    eraseArrows (T.image f) (w.map (Sum.map f f)) = (eraseArrows T w).map (Sum.map f f) := by
  unfold eraseArrows
  rw [filter_map]
  congr 1
  refine filter_congr fun l hl => ?_
  have e : arrowOf (Sum.map f f l) = f (arrowOf l) := by cases l <;> rfl
  simp only [Function.comp_apply, e, Finset.mem_image, decide_eq_decide, not_iff_not]
  constructor
  · rintro ⟨b, hb, hbe⟩
    rwa [← hf (Or.inr hb) (Or.inl (arrowOf_mem_arrows hl)) hbe]
  · exact fun h => ⟨_, h, rfl⟩

/-- The resolution does not depend on the names of the arrows. -/
theorem resW_map (f : ι × ℤˣ → κ × ℤˣ) (hs : ∀ a, (f a).2 = a.2)
    {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {M : Finset (ι × ℤˣ)} (hf : Set.InjOn f (arrows x ∪ ↑M)) :
    resW (x.map (Sum.map f f)) (M.image f) = resW x M := by
  have hfM : Set.InjOn f (↑M : Set (ι × ℤˣ)) := hf.mono Set.subset_union_right
  have hsgn : ∀ a, sgn (f a) = sgn a := fun a => by unfold sgn; rw [hs]
  unfold resW
  rw [Finset.powerset_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hSM : S ⊆ M := Finset.mem_powerset.1 hS
    rw [← Finset.image_sdiff_of_injOn hfM hSM, Finset.prod_image (fun a ha b hb e => hfM (hSM ha) (hSM hb) e),
      Finset.prod_image (fun a ha b hb e =>
        hfM (Finset.sdiff_subset ha) (Finset.sdiff_subset hb) e),
      eraseArrows_map (hf.mono (Set.union_subset_union_right _ (by simp))),
      LongGaussDiagram.ofWord_map f hs _
        (hf.mono ((arrows_eraseArrows_subset _ _).trans Set.subset_union_left))]
    simp only [hsgn]
  · intro S hS S' hS' e
    have hSM : S ⊆ M := Finset.mem_powerset.1 hS
    have hSM' : S' ⊆ M := Finset.mem_powerset.1 hS'
    have e : S.image f = S'.image f := e
    ext a
    constructor
    · intro ha
      have : f a ∈ S'.image f := by rw [← e]; exact Finset.mem_image_of_mem f ha
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 this
      rwa [← hfM (hSM' hb) (hSM ha) hbe]
    · intro ha
      have : f a ∈ S.image f := by rw [e]; exact Finset.mem_image_of_mem f ha
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 this
      rwa [← hfM (hSM hb) (hSM' ha) hbe]

namespace LongGaussDiagram

/-- The sign of the crossing with a given number. -/
theorem sign_fst (G : LongGaussDiagram) {a : ℕ × ℤˣ} (ha : a ∈ tails G.word) :
    G.sign a.1 = ((a.2 : ℤˣ) : ℤ) := by
  obtain ⟨l₁, l₂, e⟩ := append_of_mem ha
  have hnd : (tails G.word).Nodup := G.valid_word.1
  have h : (tails G.word).lookup a.1 = some a.2 := by
    refine lookup_eq_some_iff.2 ⟨l₁, l₂, e, fun p hp => ?_⟩
    have hp' : p ∈ tails G.word := by rw [e]; exact mem_append_left _ hp
    have hne : p ≠ a := by
      rintro rfl
      rw [e] at hnd
      exact (nodup_append.1 hnd).2.2 p hp p mem_cons_self rfl
    simpa using fun h' : a.1 = p.1 => hne (G.fst_injOn_tails_word p hp' a ha h'.symm)
  unfold sign
  rw [h]
  rfl

theorem lookup_fst (G : LongGaussDiagram) {a : ℕ × ℤˣ} (ha : a ∈ tails G.word) :
    (tails G.word).lookup a.1 = some a.2 := by
  obtain ⟨l₁, l₂, e⟩ := append_of_mem ha
  have hnd : (tails G.word).Nodup := G.valid_word.1
  refine lookup_eq_some_iff.2 ⟨l₁, l₂, e, fun p hp => ?_⟩
  have hp' : p ∈ tails G.word := by rw [e]; exact mem_append_left _ hp
  have hne : p ≠ a := by
    rintro rfl
    rw [e] at hnd
    exact (nodup_append.1 hnd).2.2 p hp p mem_cons_self rfl
  simpa using fun h' : a.1 = p.1 => hne (G.fst_injOn_tails_word p hp' a ha h'.symm)

/-- The arrows of the crossings with numbers in `M`. -/
def arrowSet (G : LongGaussDiagram) (M : Finset ℕ) : Finset (ℕ × ℤˣ) :=
  (tails G.word).toFinset.filter fun a => a.1 ∈ M

theorem mem_arrowSet {G : LongGaussDiagram} {M : Finset ℕ} {a : ℕ × ℤˣ} :
    a ∈ G.arrowSet M ↔ a ∈ tails G.word ∧ a.1 ∈ M := by
  simp [arrowSet]

/-- The arrow of the crossing with number `i`; its sign is `1` if there is no such crossing. -/
def arrowAt (G : LongGaussDiagram) (i : ℕ) : ℕ × ℤˣ :=
  (i, ((tails G.word).lookup i).getD 1)

theorem arrowAt_fst (G : LongGaussDiagram) {a : ℕ × ℤˣ} (ha : a ∈ tails G.word) :
    G.arrowAt a.1 = a := by
  unfold arrowAt
  rw [G.lookup_fst ha]
  rfl

theorem arrowAt_mem (G : LongGaussDiagram) {i : ℕ} (hi : i < G.crossings) :
    G.arrowAt i ∈ tails G.word := by
  have h : i ∈ (tails G.word).map Prod.fst := by
    rw [G.isGaussWord.1]
    exact mem_range.2 hi
  obtain ⟨a, ha, rfl⟩ := mem_map.1 h
  rwa [G.arrowAt_fst ha]

theorem arrowAt_injective (G : LongGaussDiagram) : Function.Injective G.arrowAt :=
  fun _ _ h => congrArg Prod.fst h

theorem arrowSet_eq_image (G : LongGaussDiagram) {M : Finset ℕ}
    (hM : M ⊆ Finset.range G.crossings) : G.arrowSet M = M.image G.arrowAt := by
  ext a
  rw [mem_arrowSet, Finset.mem_image]
  constructor
  · rintro ⟨ha, haM⟩
    exact ⟨a.1, haM, G.arrowAt_fst ha⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨G.arrowAt_mem (Finset.mem_range.1 (hM hi)), hi⟩

/-- The resolution of the word of a diagram, with the semi-virtual crossings given by
their numbers. -/
theorem resW_arrowSet (G : LongGaussDiagram) {M : Finset ℕ}
    (hM : M ⊆ Finset.range G.crossings) :
    resW G.word (G.arrowSet M) =
      ∑ S ∈ M.powerset, ((∏ i ∈ S, (G.sign i : ℚ)) * ∏ i ∈ M \ S, (-(G.sign i : ℚ))) •
        Finsupp.single (LongWKnot.mk (G.erase (M \ S))) 1 := by
  have hsgn : ∀ i ∈ M, sgn (G.arrowAt i) = (G.sign i : ℚ) := fun i hi => by
    have h := G.sign_fst (G.arrowAt_mem (Finset.mem_range.1 (hM hi)))
    unfold sgn
    rw [← h]
    rfl
  rw [G.arrowSet_eq_image hM]
  unfold resW
  rw [Finset.powerset_image, Finset.sum_image
    (fun S _ S' _ e => Finset.image_injective G.arrowAt_injective e)]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSM : S ⊆ M := Finset.mem_powerset.1 hS
  rw [← Finset.image_sdiff _ _ G.arrowAt_injective,
    Finset.prod_image (fun a _ b _ e => G.arrowAt_injective e),
    Finset.prod_image (fun a _ b _ e => G.arrowAt_injective e),
    Finset.prod_congr rfl fun i hi => hsgn i (hSM hi),
    Finset.prod_congr rfl fun i hi => congrArg Neg.neg (hsgn i (Finset.sdiff_subset hi))]
  congr 4
  refine filter_congr fun l hl => ?_
  have hl' : arrowOf l ∈ tails G.word :=
    G.valid_word.mem_arrows_iff.1 (arrowOf_mem_arrows hl)
  simp only [Finset.mem_image, decide_eq_decide, not_iff_not]
  constructor
  · rintro ⟨i, hi, e⟩
    rw [← e]
    exact hi
  · exact fun h => ⟨_, h, G.arrowAt_fst hl'⟩

end LongGaussDiagram

/-- The resolution of a valid signed word is the resolution of its diagram, with the
semi-virtual arrows given by the ranks of their tails. -/
theorem resW_eq_sum {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x) {M : Finset (ι × ℤˣ)}
    (hM : ∀ a ∈ M, a ∈ tails x) :
    M.image (fun a => (tails x).idxOf a) ⊆ Finset.range (LongGaussDiagram.ofWord x).crossings ∧
      (M.image fun a => (tails x).idxOf a).card = M.card ∧
      resW x M = ∑ S ∈ (M.image fun a => (tails x).idxOf a).powerset,
        ((∏ i ∈ S, ((LongGaussDiagram.ofWord x).sign i : ℚ)) *
          ∏ i ∈ (M.image fun a => (tails x).idxOf a) \ S,
            (-((LongGaussDiagram.ofWord x).sign i : ℚ))) •
          Finsupp.single (LongWKnot.mk ((LongGaussDiagram.ofWord x).erase
            ((M.image fun a => (tails x).idxOf a) \ S))) 1 := by
  have hw := LongGaussDiagram.word_ofWord_eq_map hv
  have hinj := renumberSigned_injOn hv
  have hMa : (↑M : Set (ι × ℤˣ)) ⊆ arrows x := fun a ha => mem_arrows_of_mem_tails (hM a ha)
  have hsub : M.image (fun a => (tails x).idxOf a) ⊆
      Finset.range (LongGaussDiagram.ofWord x).crossings := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_range, LongGaussDiagram.crossings, hw, tails_map, length_map]
    exact idxOf_lt_length_of_mem (hM a ha)
  refine ⟨hsub, ?_, ?_⟩
  · refine Finset.card_image_of_injOn fun a ha b hb e => ?_
    exact (idxOf_inj (hM a ha)).1 e
  · rw [← LongGaussDiagram.resW_arrowSet _ hsub, hw,
      ← resW_map (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2)) (fun _ => rfl)
        (hinj.mono (Set.union_subset subset_rfl hMa))]
    congr 1
    ext a'
    rw [LongGaussDiagram.mem_arrowSet, hw, tails_map, Finset.mem_image, mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, hM a ha, rfl⟩, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩
    · rintro ⟨⟨b, hb, rfl⟩, hi⟩
      obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hi
      have : a = b := (idxOf_inj (hM a ha)).1 e
      exact ⟨b, this ▸ ha, rfl⟩

/-! ### The resolution and the moves -/

section ResMoves

theorem LongWKnot.mk_eq_of_wMove {G G' : LongGaussDiagram} (h : WMove G G') :
    LongWKnot.mk G = LongWKnot.mk G' :=
  Quot.sound h

variable {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}

theorem mk_eraseArrows_swapLetters (hv : Valid x) {p q : (ι × ℤˣ) ⊕ (ι × ℤˣ)}
    (h : [p, q] <:+: x ∨ [q, p] <:+: x) (T : Finset (ι × ℤˣ))
    (hmove : arrowOf p ∉ T → arrowOf q ∉ T →
      LongWKnot.mk (LongGaussDiagram.ofWord (eraseArrows T x)) =
        LongWKnot.mk (LongGaussDiagram.ofWord (swapLetters p q (eraseArrows T x)))) :
    LongWKnot.mk (LongGaussDiagram.ofWord (eraseArrows T (swapLetters p q x))) =
      LongWKnot.mk (LongGaussDiagram.ofWord (eraseArrows T x)) := by
  by_cases hk : arrowOf p ∉ T ∧ arrowOf q ∉ T
  · unfold eraseArrows
    rw [filter_swapLetters (by simp [hk.1, hk.2])]
    exact (hmove hk.1 hk.2).symm
  · unfold eraseArrows
    rw [filter_swapLetters_of_pair hv.nodup h (by simpa using hk)]

theorem resW_congr {x y : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {M : Finset (ι × ℤˣ)}
    (h : ∀ T ⊆ M, LongWKnot.mk (LongGaussDiagram.ofWord (eraseArrows T x)) =
      LongWKnot.mk (LongGaussDiagram.ofWord (eraseArrows T y))) : resW x M = resW y M := by
  unfold resW
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [h _ Finset.sdiff_subset]

/-- Exchanging two consecutive tails does not change the resolution. -/
theorem resW_swapLetters_inl (hv : Valid x) {a b : ι × ℤˣ} (h : [Sum.inl a, Sum.inl b] <:+: x)
    (M : Finset (ι × ℤˣ)) : resW (swapLetters (Sum.inl a) (Sum.inl b) x) M = resW x M :=
  resW_congr fun T _ => mk_eraseArrows_swapLetters hv (Or.inl h) T fun ha hb =>
    LongWKnot.mk_eq_of_wMove (Or.inr (Or.inr (Or.inr (ocMove_ofWord (hv.eraseArrows T)
      (pair_infix_filter h (decide_eq_true ha) (decide_eq_true hb))))))

/-- Turning a kink over does not change the resolution. -/
theorem resW_swapLetters_kink (hv : Valid x) {a : ι × ℤˣ}
    (h : Adjacent x (Sum.inl a) (Sum.inr a)) (M : Finset (ι × ℤˣ)) :
    resW (swapLetters (Sum.inl a) (Sum.inr a) x) M = resW x M :=
  resW_congr fun T _ => mk_eraseArrows_swapLetters hv h T fun ha hb =>
    LongWKnot.mk_eq_of_wMove (Or.inl (r1sMove_ofWord (hv.eraseArrows T)
      (adjacent_filter h (decide_eq_true ha) (decide_eq_true hb))))

/-- Removing two parallel arrows of opposite signs that are not semi-virtual does not change
the resolution. -/
theorem resW_deleteArrow_pair (hv : Valid x) {a b : ι × ℤˣ} (hab : b.2 = -a.2)
    (h1 : Adjacent x (Sum.inl a) (Sum.inl b)) (h2 : Adjacent x (Sum.inr a) (Sum.inr b))
    {M : Finset (ι × ℤˣ)} (ha : a ∉ M) (hb : b ∉ M) :
    resW (deleteArrow b (deleteArrow a x)) M = resW x M := by
  refine resW_congr fun T hT => ?_
  have haT : a ∉ T := fun h => ha (hT h)
  have hbT : b ∉ T := fun h => hb (hT h)
  rw [← deleteArrow_eraseArrows, ← deleteArrow_eraseArrows]
  exact (LongWKnot.mk_eq_of_wMove (Or.inr (Or.inl (r2Move_ofWord (hv.eraseArrows T) hab
    (adjacent_filter h1 (decide_eq_true haT) (decide_eq_true hbT))
    (adjacent_filter h2 (decide_eq_true haT) (decide_eq_true hbT)))))).symm

/-- A third Reidemeister move among arrows that are not semi-virtual does not change the
resolution. -/
theorem resW_triangleSwap (hv : Valid x) {a b c : ι × ℤˣ} (hac : a ≠ c)
    (h1 : Adjacent x (Sum.inl a) (Sum.inl b)) (h2 : Adjacent x (Sum.inr a) (Sum.inl c))
    (h3 : Adjacent x (Sum.inr b) (Sum.inr c))
    (s1 : a.2 * b.2 = orderSign x (Sum.inr a) (Sum.inl c) * orderSign x (Sum.inr b) (Sum.inr c))
    (s2 : b.2 * c.2 = orderSign x (Sum.inl a) (Sum.inl b) * orderSign x (Sum.inr a) (Sum.inl c))
    {M : Finset (ι × ℤˣ)} (ha : a ∉ M) (hb : b ∉ M) (hc : c ∉ M) :
    resW (triangleSwap a b c x) M = resW x M := by
  refine resW_congr fun T hT => ?_
  have haT : a ∉ T := fun h => ha (hT h)
  have hbT : b ∉ T := fun h => hb (hT h)
  have hcT : c ∉ T := fun h => hc (hT h)
  have ka : decide (arrowOf (Sum.inl a : (ι × ℤˣ) ⊕ (ι × ℤˣ)) ∉ T) = true :=
    decide_eq_true haT
  have ka' : decide (arrowOf (Sum.inr a : (ι × ℤˣ) ⊕ (ι × ℤˣ)) ∉ T) = true :=
    decide_eq_true haT
  have kb : decide (arrowOf (Sum.inl b : (ι × ℤˣ) ⊕ (ι × ℤˣ)) ∉ T) = true :=
    decide_eq_true hbT
  have kb' : decide (arrowOf (Sum.inr b : (ι × ℤˣ) ⊕ (ι × ℤˣ)) ∉ T) = true :=
    decide_eq_true hbT
  have kc : decide (arrowOf (Sum.inl c : (ι × ℤˣ) ⊕ (ι × ℤˣ)) ∉ T) = true :=
    decide_eq_true hcT
  have kc' : decide (arrowOf (Sum.inr c : (ι × ℤˣ) ⊕ (ι × ℤˣ)) ∉ T) = true :=
    decide_eq_true hcT
  have e : eraseArrows T (triangleSwap a b c x) = triangleSwap a b c (eraseArrows T x) := by
    unfold eraseArrows triangleSwap
    rw [filter_swapLetters (ka.trans kb.symm), filter_swapLetters (ka'.trans kc.symm),
      filter_swapLetters (kb'.trans kc'.symm)]
  rw [e]
  refine (LongWKnot.mk_eq_of_wMove (Or.inr (Or.inr (Or.inl (r3Move_ofWord (hv.eraseArrows T) hac
    (adjacent_filter h1 ka kb) (adjacent_filter h2 ka' kc) (adjacent_filter h3 kb' kc')
    ?_ ?_))))).symm
  · unfold eraseArrows
    rw [orderSign_filter hv.nodup h2 ka' kc, orderSign_filter hv.nodup h3 kb' kc']
    exact s1
  · unfold eraseArrows
    rw [orderSign_filter hv.nodup h1 ka kb, orderSign_filter hv.nodup h2 ka' kc]
    exact s2

end ResMoves

end WKnot
