import Canon.Lemmas.WFoam.ArrowCoproductOps
import Canon.Lemmas.WFoam.ArrowOneChord
import Canon.Lemmas.WFoam.ArrowPlace
import Canon.Lemmas.WFoam.Renumber
import Canon.Lemmas.WFoam.WenCancel

/-!
# The coproduct of arrow diagrams vanishes on the relations

The part of the coproduct of arrow diagrams with `p` arrows in the first factor, read in the
tensor square of the space of arrow diagrams (`WFoamB.ArrowSpace.splitLin`), sends every
relation of arrow diagrams to zero (`WFoamB.ArrowSpace.splitLin_rel`). For a relation in which
an arrow end moves, the terms of the coproduct that remove the arrow of this end cancel, and
the terms that keep it form the same relation on a diagram with fewer arrows.
-/

namespace WFoamB

open Diagram TensorProduct

/-! ### Words restricted to a set of arrows, after a mark is moved -/

namespace Mark

/-- Restricting a word after a surviving mark `m` is moved next to a surviving mark `m'`
moves the image of `m` next to the image of `m'` in the restricted word, when no other
surviving mark of the word has the image of `m` or of `m'`. -/
theorem restrict_flatMap_reF (cs : List ℕ) (f : ℕ → ℕ) {m m' : Mark} (b : Bool)
    (hm : survives cs m = true) (hm' : survives cs m' = true) :
    ∀ w : List Mark, (∀ x ∈ w, survives cs x = true →
        (Mark.map f x = Mark.map f m → x = m) ∧ (Mark.map f x = Mark.map f m' → x = m')) →
      restrict cs f (w.flatMap (ArrowFlow.reF m m' b)) =
        (restrict cs f w).flatMap (ArrowFlow.reF (Mark.map f m) (Mark.map f m') b)
  | [], _ => rfl
  | x :: t, h => by
    have ih := restrict_flatMap_reF cs f b hm hm' t fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, restrict_append, ih]
    by_cases hx : survives cs x = true
    · obtain ⟨h1, h2⟩ := h x List.mem_cons_self hx
      rw [restrict_cons_of_survives cs f hx, List.flatMap_cons]
      congr 1
      unfold ArrowFlow.reF
      by_cases e1 : x = m
      · subst e1
        rw [if_pos rfl, if_pos rfl]
        rfl
      · rw [if_neg e1, if_neg fun e => e1 (h1 e)]
        by_cases e2 : x = m'
        · subst e2
          rw [if_pos rfl, if_pos rfl]
          cases b
          · rw [if_neg (by simp), if_neg (by simp), restrict_cons_of_survives cs f hx,
              restrict_cons_of_survives cs f hm, restrict_nil]
          · rw [if_pos rfl, if_pos rfl, restrict_cons_of_survives cs f hm,
              restrict_cons_of_survives cs f hx, restrict_nil]
        · rw [if_neg e2, if_neg fun e => e2 (h2 e), restrict_cons_of_survives cs f hx,
            restrict_nil]
    · have e1 : x ≠ m := fun e => hx (e ▸ hm)
      have e2 : x ≠ m' := fun e => hx (e ▸ hm')
      rw [restrict_cons_of_not_survives cs f hx]
      unfold ArrowFlow.reF
      rw [if_neg e1, if_neg e2, restrict_cons_of_not_survives cs f hx, restrict_nil,
        List.nil_append]

/-- Restricting a word after a mark that does not survive is moved gives the restricted
word. -/
theorem restrict_flatMap_reF_of_not_survives (cs : List ℕ) (f : ℕ → ℕ) {m : Mark} (m' : Mark)
    (b : Bool) (hm : ¬ survives cs m = true) :
    ∀ w : List Mark, restrict cs f (w.flatMap (ArrowFlow.reF m m' b)) = restrict cs f w
  | [] => rfl
  | x :: t => by
    have ih := restrict_flatMap_reF_of_not_survives cs f m' b hm t
    have hc : restrict cs f (x :: t) = restrict cs f [x] ++ restrict cs f t :=
      restrict_append cs f [x] t
    rw [List.flatMap_cons, restrict_append, ih, hc]
    congr 1
    unfold ArrowFlow.reF
    by_cases e1 : x = m
    · subst e1
      rw [if_pos rfl, restrict_cons_of_not_survives cs f hm]
    · rw [if_neg e1]
      by_cases e2 : x = m'
      · subst e2
        rw [if_pos rfl]
        cases b
        · rw [if_neg (by simp)]
          exact (restrict_append cs f [x] [m]).trans (by
            rw [restrict_cons_of_not_survives cs f hm, restrict_nil, List.append_nil])
        · rw [if_pos rfl, restrict_cons_of_not_survives cs f hm]
      · rw [if_neg e2]

/-- Restricting a word after a mark is moved next to a mark that does not survive gives the
same word whether the mark is put before it or after it. -/
theorem restrict_flatMap_reF_comm (cs : List ℕ) (f : ℕ → ℕ) (m : Mark) {m' : Mark}
    (hm' : ¬ survives cs m' = true) :
    ∀ w : List Mark, restrict cs f (w.flatMap (ArrowFlow.reF m m' true)) =
      restrict cs f (w.flatMap (ArrowFlow.reF m m' false))
  | [] => rfl
  | x :: t => by
    have ih := restrict_flatMap_reF_comm cs f m hm' t
    rw [List.flatMap_cons, List.flatMap_cons, restrict_append, restrict_append, ih]
    congr 1
    unfold ArrowFlow.reF
    by_cases e1 : x = m
    · rw [if_pos e1, if_pos e1]
    · rw [if_neg e1, if_neg e1]
      by_cases e2 : x = m'
      · subst e2
        rw [if_pos rfl, if_pos rfl, if_pos rfl, if_neg (by simp),
          restrict_cons_of_not_survives cs f hm' [m]]
        exact (restrict_append cs f [m] [x]).trans (by
          rw [restrict_cons_of_not_survives cs f hm', restrict_nil, List.append_nil])
      · rw [if_neg e2, if_neg e2]

/-- Restricting a word after a surviving mark `m` is removed removes the image of `m` from the
restricted word, when no other surviving mark of the word has the image of `m`. -/
theorem restrict_flatMap_rmF (cs : List ℕ) (f : ℕ → ℕ) {m : Mark}
    (hm : survives cs m = true) :
    ∀ w : List Mark, (∀ x ∈ w, survives cs x = true → Mark.map f x = Mark.map f m → x = m) →
      restrict cs f (w.flatMap (ArrowFlow.rmF m)) =
        (restrict cs f w).flatMap (ArrowFlow.rmF (Mark.map f m))
  | [], _ => rfl
  | x :: t, h => by
    have ih := restrict_flatMap_rmF cs f hm t fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, restrict_append, ih]
    by_cases hx : survives cs x = true
    · have h1 := h x List.mem_cons_self hx
      rw [restrict_cons_of_survives cs f hx, List.flatMap_cons]
      congr 1
      unfold ArrowFlow.rmF
      by_cases e1 : x = m
      · subst e1
        rw [if_pos rfl, if_pos rfl]
        rfl
      · rw [if_neg e1, if_neg fun e => e1 (h1 e), restrict_cons_of_survives cs f hx,
          restrict_nil]
    · have e1 : x ≠ m := fun e => hx (e ▸ hm)
      rw [restrict_cons_of_not_survives cs f hx]
      unfold ArrowFlow.rmF
      rw [if_neg e1, restrict_cons_of_not_survives cs f hx, restrict_nil, List.nil_append]

/-- Restricting a word after a mark that does not survive is removed gives the restricted
word. -/
theorem restrict_flatMap_rmF_of_not_survives (cs : List ℕ) (f : ℕ → ℕ) {m : Mark}
    (hm : ¬ survives cs m = true) :
    ∀ w : List Mark, restrict cs f (w.flatMap (ArrowFlow.rmF m)) = restrict cs f w
  | [] => rfl
  | x :: t => by
    have ih := restrict_flatMap_rmF_of_not_survives cs f hm t
    have hc : restrict cs f (x :: t) = restrict cs f [x] ++ restrict cs f t :=
      restrict_append cs f [x] t
    rw [List.flatMap_cons, restrict_append, ih, hc]
    congr 1
    unfold ArrowFlow.rmF
    by_cases e1 : x = m
    · subst e1
      rw [if_pos rfl, restrict_cons_of_not_survives cs f hm]
    · rw [if_neg e1]

/-- An end of the arrow `a` survives the removal of the arrows of a list exactly when `a` is
not in the list. -/
theorem survives_iff_of_chord {m : Mark} {a : ℕ} (h : m.chord = some a) (cs : List ℕ) :
    survives cs m = true ↔ a ∉ cs := by
  unfold survives
  rw [decide_eq_true_iff, h]
  exact ⟨fun h1 ha => h1 a ha rfl, fun h1 c hc e => h1 (by cases e; exact hc)⟩

/-- Restriction carries a rotation of a word to a rotation of the restricted word. -/
theorem restrict_isRotated (cs : List ℕ) (f : ℕ → ℕ) {l l' : List Mark} (h : l ~r l') :
    restrict cs f l ~r restrict cs f l' := by
  obtain ⟨n, rfl⟩ := h
  have h1 : restrict cs f l = restrict cs f (l.take (n % l.length)) ++
      restrict cs f (l.drop (n % l.length)) := by
    rw [← restrict_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take_mod, restrict_append, h1]
  exact List.isRotated_append

/-- Renaming the arrows twice. -/
theorem map_map (f g : ℕ → ℕ) (x : Mark) : Mark.map f (Mark.map g x) = Mark.map (f ∘ g) x := by
  rcases x with (c | c) | u <;> rfl

/-- The exchange of two neighbouring letters `x`, `y` after a word that does not hold `y`. -/
theorem swapAdj_append_of_not_mem {x y : Mark} : ∀ p : List Mark, y ∉ p → ∀ r : List Mark,
    swapAdj x y (p ++ x :: y :: r) = p ++ y :: x :: r
  | [], _, r => by simp [swapAdj]
  | [a], h, r => by
    have ha : a ≠ y := fun e => h (by simp [e])
    have hxy : ¬ (a = x ∧ x = y) := fun e => ha (e.1.trans e.2)
    change swapAdj x y (a :: x :: y :: r) = a :: y :: x :: r
    unfold swapAdj
    rw [if_neg hxy]
    simp [swapAdj]
  | a :: b :: p, h, r => by
    have hb : b ≠ y := fun e => h (by simp [e])
    have ih := swapAdj_append_of_not_mem (x := x) (b :: p)
      (fun hm => h (List.mem_cons_of_mem _ hm)) r
    change swapAdj x y (a :: b :: (p ++ x :: y :: r)) = a :: (b :: p ++ y :: x :: r)
    unfold swapAdj
    rw [if_neg fun e => hb e.2]
    exact congrArg _ ih

/-- Exchanging a letter with a neighbour that does not survive is not seen by a restriction. -/
theorem restrict_swapAdj_of_not_survives (cs : List ℕ) (f : ℕ → ℕ) (x : Mark) {y : Mark}
    (hy : ¬ survives cs y = true) (w : List Mark) :
    restrict cs f (swapAdj x y w) = restrict cs f w := by
  rcases OneArrow.swapAdj_cases x y w with ⟨-, e⟩ | ⟨p, r, hw, e⟩
  · rw [e]
  · rw [e, hw, restrict_append, restrict_append, restrict_cons_of_not_survives cs f hy]
    exact congrArg _ ((restrict_append cs f [x] (y :: r)).trans (by
      rw [restrict_cons_of_not_survives cs f hy]
      exact (restrict_append cs f [x] r).symm)).symm

/-- Exchanging a wen with a surviving arrow end that follows it commutes with a restriction,
for a word that holds the arrow end at most once and only after a wen, and no other surviving
mark with the same image. -/
theorem restrict_swapAdj_wen (cs : List ℕ) (f : ℕ → ℕ) {y : Mark} (hyw : y ≠ Mark.wen)
    (hy : survives cs y = true) {w : List Mark} (hcount : w.count y ≤ 1)
    (hinj : ∀ z ∈ w, survives cs z = true → Mark.map f z = Mark.map f y → z = y)
    (hbef : y ∈ w → [Mark.wen, y] <:+: w) :
    restrict cs f (swapAdj Mark.wen y w) = swapAdj Mark.wen (Mark.map f y) (restrict cs f w) := by
  have hnot : ∀ p : List Mark, (∀ z ∈ p, z ∈ w) → y ∉ p → Mark.map f y ∉ restrict cs f p := by
    intro p hp hyp hmem
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hmem
    obtain ⟨hz1, hz2⟩ := List.mem_filter.1 hz
    exact hyp (hinj z (hp z hz1) hz2 e ▸ hz1)
  rcases OneArrow.swapAdj_cases Mark.wen y w with ⟨hn, e⟩ | ⟨p, r, hw, e⟩
  · rw [e, ArrowFlow.swapAdj_of_not_mem _ _ _ (hnot w (fun z hz => hz) fun h => hn (hbef h))]
  · have hyp : y ∉ p := by
      intro h
      rw [hw, List.count_append, List.count_cons_of_ne (Ne.symm hyw), List.count_cons_self]
        at hcount
      have := List.count_pos_iff.2 h
      omega
    rw [e, hw, restrict_append, restrict_append, restrict_cons_of_survives cs f hy,
      restrict_cons_wen, restrict_cons_wen, restrict_cons_of_survives cs f hy,
      swapAdj_append_of_not_mem _ (hnot p (fun z hz => by
        rw [hw]
        exact List.mem_append_left _ hz) hyp)]

/-- The word `w` in which every run of neighbouring wens is replaced by one wen when the run
has an odd number of wens and is removed otherwise; `pending` tells that an odd number of
wens stands before `w`. -/
def cancelWensAux : Bool → List Mark → List Mark
  | pending, [] => if pending then [Mark.wen] else []
  | pending, x :: t =>
    if x = Mark.wen then cancelWensAux (!pending) t
    else if pending then Mark.wen :: x :: cancelWensAux false t
    else x :: cancelWensAux false t

/-- The word `w` in which every run of neighbouring wens is replaced by one wen when the run
has an odd number of wens and is removed otherwise. -/
def cancelWens (w : List Mark) : List Mark :=
  cancelWensAux false w

/-- The cancellation of the wens of a word that starts with a wen. -/
theorem cancelWensAux_cons_wen (pending : Bool) (t : List Mark) :
    cancelWensAux pending (Mark.wen :: t) = cancelWensAux (!pending) t := by
  rw [cancelWensAux, if_pos rfl]

/-- The cancellation of the wens of a word that starts with an arrow end. -/
theorem cancelWensAux_cons_of_ne {x : Mark} (hx : x ≠ Mark.wen) (pending : Bool)
    (t : List Mark) :
    cancelWensAux pending (x :: t) =
      if pending then Mark.wen :: x :: cancelWensAux false t else x :: cancelWensAux false t := by
  rw [cancelWensAux, if_neg hx]

/-- Two neighbouring wens anywhere in a word do not change the word with its wens
cancelled. -/
theorem cancelWensAux_append_wen_wen : ∀ (u : List Mark) (pending : Bool) (v : List Mark),
    cancelWensAux pending (u ++ Mark.wen :: Mark.wen :: v) = cancelWensAux pending (u ++ v)
  | [], pending, v => by
    rw [List.nil_append, List.nil_append, cancelWensAux_cons_wen, cancelWensAux_cons_wen,
      Bool.not_not]
  | x :: u, pending, v => by
    rw [List.cons_append, List.cons_append]
    by_cases hx : x = Mark.wen
    · rw [hx, cancelWensAux_cons_wen, cancelWensAux_cons_wen, cancelWensAux_append_wen_wen u]
    · rw [cancelWensAux_cons_of_ne hx, cancelWensAux_cons_of_ne hx,
        cancelWensAux_append_wen_wen u]

/-- A word without two neighbouring wens is not changed by the cancellation of its wens. -/
theorem cancelWensAux_of_dropWens_eq : ∀ w : List Mark, dropWens w = w →
    cancelWensAux false w = w ∧
      (w.head? ≠ some Mark.wen → cancelWensAux true w = Mark.wen :: w)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | [a], _ => by
    refine ⟨?_, fun h => ?_⟩
    · by_cases ha : a = Mark.wen
      · rw [ha, cancelWensAux_cons_wen]
        rfl
      · rw [cancelWensAux_cons_of_ne ha]
        rfl
    · have ha : a ≠ Mark.wen := fun e => h (by rw [e]; rfl)
      rw [cancelWensAux_cons_of_ne ha]
      rfl
  | a :: b :: t, h => by
    have hab : ¬ (a = Mark.wen ∧ b = Mark.wen) := by
      intro hab
      have h1 := congrArg List.length h
      unfold dropWens at h1
      rw [if_pos hab] at h1
      simp only [List.length_cons] at h1
      omega
    have h2 : dropWens (b :: t) = b :: t := by
      unfold dropWens at h
      rw [if_neg hab] at h
      exact (List.cons.inj h).2
    obtain ⟨ih1, ih2⟩ := cancelWensAux_of_dropWens_eq (b :: t) h2
    refine ⟨?_, fun hh => ?_⟩
    · by_cases ha : a = Mark.wen
      · have hb : b ≠ Mark.wen := fun e => hab ⟨ha, e⟩
        rw [ha, cancelWensAux_cons_wen, Bool.not_false, ih2 (fun e => hb (by simpa using e))]
      · rw [cancelWensAux_cons_of_ne ha, ih1]
        rfl
    · have ha : a ≠ Mark.wen := fun e => hh (by rw [e]; rfl)
      rw [cancelWensAux_cons_of_ne ha, ih1]
      rfl

/-- Removing two neighbouring wens again and again gives the word with its wens cancelled. -/
theorem iterate_dropWens : ∀ (k : ℕ) (w : List Mark), w.length ≤ k →
    dropWens^[k] w = cancelWens w
  | 0, w, h => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
    rfl
  | k + 1, w, h => by
    rw [Function.iterate_succ_apply]
    rcases OneArrow.dropWens_cases w with e | ⟨p, r, hw, e⟩
    · rw [e, Function.iterate_fixed e]
      exact (cancelWensAux_of_dropWens_eq w e).1.symm
    · rw [e, iterate_dropWens k (p ++ r) (by
        rw [hw] at h
        simp only [List.length_append, List.length_cons] at h ⊢
        omega), hw]
      exact (cancelWensAux_append_wen_wen p false r).symm

/-- Removing the first two neighbouring wens of a word does not change the restricted word
with its wens cancelled. -/
theorem cancelWens_restrict_dropWens (cs : List ℕ) (f : ℕ → ℕ) (w : List Mark) :
    cancelWens (restrict cs f (dropWens w)) = cancelWens (restrict cs f w) := by
  rcases OneArrow.dropWens_cases w with e | ⟨p, r, hw, e⟩
  · rw [e]
  · rw [e, hw, restrict_append, restrict_append, restrict_cons_wen, restrict_cons_wen]
    exact (cancelWensAux_append_wen_wen _ false _).symm

/-- The restriction of a word that starts with a wen starts with a wen. -/
theorem head?_restrict_of_wen (cs : List ℕ) (f : ℕ → ℕ) {w : List Mark}
    (h : w.head? = some Mark.wen) : (restrict cs f w).head? = some Mark.wen := by
  cases w with
  | nil => simp at h
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [h, restrict_cons_wen]
    rfl

/-- Removing the wen at the start of a word commutes with a restriction. -/
theorem restrict_tail_of_wen (cs : List ℕ) (f : ℕ → ℕ) {w : List Mark}
    (h : w.head? = some Mark.wen) : restrict cs f w.tail = (restrict cs f w).tail := by
  cases w with
  | nil => simp at h
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [h, restrict_cons_wen]
    rfl

/-- A word that ends with a wen is a word followed by a wen. -/
theorem exists_eq_append_wen {w : List Mark} (h : w.getLast? = some Mark.wen) :
    ∃ t, w = t ++ [Mark.wen] := by
  rcases List.eq_nil_or_concat w with rfl | ⟨t, x, rfl⟩
  · simp at h
  · rw [List.concat_eq_append, List.getLast?_append] at h
    simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at h
    exact ⟨t, by rw [List.concat_eq_append, h]⟩

/-- The restriction of a word that ends with a wen ends with a wen. -/
theorem getLast?_restrict_of_wen (cs : List ℕ) (f : ℕ → ℕ) {w : List Mark}
    (h : w.getLast? = some Mark.wen) : (restrict cs f w).getLast? = some Mark.wen := by
  obtain ⟨t, rfl⟩ := exists_eq_append_wen h
  rw [restrict_append, restrict_cons_wen, restrict_nil]
  simp

/-- Removing the wen at the end of a word commutes with a restriction. -/
theorem restrict_dropLast_of_wen (cs : List ℕ) (f : ℕ → ℕ) {w : List Mark}
    (h : w.getLast? = some Mark.wen) :
    restrict cs f w.dropLast = (restrict cs f w).dropLast := by
  obtain ⟨t, rfl⟩ := exists_eq_append_wen h
  rw [restrict_append, restrict_cons_wen, restrict_nil, List.dropLast_concat,
    List.dropLast_concat]

end Mark

namespace Diagram

variable {σ τ υ : Type}

/-- Replacing every mark by a word is a change of the words. -/
theorem bindMarks_eq_reword (g : Mark → List Mark) (d : Diagram σ) :
    d.bindMarks g = d.reword (fun w => w.flatMap g) d.chords := rfl

/-- Two successive changes of the words are one change of the words. -/
theorem reword_reword (φ ψ : List Mark → List Mark) (cs : List τ) (cs' : List υ)
    (d : Diagram σ) : (d.reword ψ cs).reword φ cs' = d.reword (fun w => φ (ψ w)) cs' := by
  simp [reword, List.map_map, Function.comp_def]

/-- Two maps of words that agree on the words of a diagram change it in the same way. -/
theorem reword_congr {φ ψ : List Mark → List Mark} {d : Diagram σ}
    (h : ∀ w ∈ d.words, φ w = ψ w) (cs : List τ) : d.reword φ cs = d.reword ψ cs := by
  rw [reword_eq, reword_eq, mapWords_congr h]

/-- The words of a diagram whose words have been changed. -/
theorem words_reword (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ) :
    (d.reword φ cs).words = d.words.map φ := by
  simp [words, reword, List.map_map, Function.comp_def]

/-- Changing the words keeps the ends of the strands. -/
theorem strandEnds_reword (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ) :
    (d.reword φ cs).strandEnds = d.strandEnds := by
  simp [strandEnds, reword, List.flatMap_map]

/-- The image of a surviving mark of a diagram is a mark of the restricted diagram. -/
theorem mem_marks_reword_restrict {d : Diagram σ} {cs : List ℕ} {f : ℕ → ℕ} {cs' : List τ}
    {x : Mark} (hx : x ∈ d.marks) (hs : Mark.survives cs x = true) :
    Mark.map f x ∈ (d.reword (Mark.restrict cs f) cs').marks := by
  rw [marks_reword_restrict]
  exact List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hs⟩)

/-- A valid diagram with as many arrows as a valid diagram `d` is restricted to a valid
diagram by every restriction that makes `d` valid. -/
theorem valid_reword_restrict {d T : Diagram Unit} (hd : d.Valid) (hT : T.Valid)
    (hn : T.chords.length = d.chords.length) {cs : List ℕ} {f : ℕ → ℕ} {cs' : List Unit}
    (hv : (d.reword (Mark.restrict cs f) cs').Valid) :
    (T.reword (Mark.restrict cs f) cs').Valid := by
  refine ⟨?_, ?_⟩
  · rw [strandEnds_reword]
    exact hT.1
  · have h1 := hv.2
    have h2 : (T.marks.filter fun x => x ≠ Mark.wen).Perm (d.marks.filter fun x => x ≠ Mark.wen) :=
      hT.2.trans (hn ▸ hd.2.symm)
    rw [marks_reword_restrict] at h1 ⊢
    unfold Mark.restrict at h1 ⊢
    rw [filter_ne_wen_map, List.filter_comm] at h1 ⊢
    exact ((h2.filter _).map _).trans h1

/-- Two surviving marks of a diagram with the same image in a valid restriction are equal. -/
theorem restrict_inj {d : Diagram Unit} {cs : List ℕ} {f : ℕ → ℕ} {cs' : List Unit}
    (hv : (d.reword (Mark.restrict cs f) cs').Valid) {x y : Mark} (hx : x ∈ d.marks)
    (hy : y ∈ d.marks) (hxs : Mark.survives cs x = true) (hys : Mark.survives cs y = true)
    (h : Mark.map f x = Mark.map f y) : x = y := by
  by_cases hxw : x = Mark.wen
  · rw [hxw] at h ⊢
    exact ((Mark.map_eq_wen_iff f y).1 h.symm).symm
  · have hyw : y ≠ Mark.wen := fun e => hxw ((Mark.map_eq_wen_iff f x).1 (by rw [h, e]; rfl))
    have hnd : (((d.marks.filter (Mark.survives cs)).filter fun x => x ≠ Mark.wen).map
        (Mark.map f)).Nodup := by
      rw [← filter_ne_wen_map]
      have h1 := hv.2
      rw [marks_reword_restrict] at h1
      exact h1.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
    exact List.inj_on_of_nodup_map hnd
      (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hx, hxs⟩, decide_eq_true hxw⟩)
      (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hy, hys⟩, decide_eq_true hyw⟩) h

/-- Every valid diagram has a valid restriction to the arrows outside a given list. -/
theorem exists_valid_reword_restrict {d : Diagram Unit} (hd : d.Valid) (cs : List ℕ) :
    ∃ (f : ℕ → ℕ) (cs' : List Unit), (d.reword (Mark.restrict cs f) cs').Valid := by
  obtain ⟨f, hf⟩ := removeChords_eq cs d
  refine ⟨f, (removeChords cs d).chords, ?_⟩
  rw [reword_eq, ← hf]
  exact ArrowFlow.valid_removeChords hd cs

/-- Moving a surviving arrow end next to a surviving arrow end commutes with a valid
restriction. -/
theorem reattach_reword_restrict {d : Diagram Unit} {cs : List ℕ} {f : ℕ → ℕ} {cs' : List Unit}
    (hv : (d.reword (Mark.restrict cs f) cs').Valid) {m m' : Mark} (h1 : m ∈ d.marks)
    (h2 : m' ∈ d.marks) (hs : Mark.survives cs m = true) (hs' : Mark.survives cs m' = true)
    (b : Bool) :
    (ArrowRel.reattach d m m' b).reword (Mark.restrict cs f) cs' =
      ArrowRel.reattach (d.reword (Mark.restrict cs f) cs') (Mark.map f m) (Mark.map f m') b := by
  rw [ArrowFlow.reattach_eq, ArrowFlow.reattach_eq, bindMarks_eq_reword, bindMarks_eq_reword,
    reword_reword, reword_reword, chords_reword]
  refine reword_congr (fun w hw => ?_) cs'
  exact Mark.restrict_flatMap_reF cs f b hs hs' w fun x hx hxs =>
    ⟨fun e => restrict_inj hv (mem_marks_of_mem_words hw hx) h1 hxs hs e,
      fun e => restrict_inj hv (mem_marks_of_mem_words hw hx) h2 hxs hs' e⟩

/-- Putting a mark next to an end commutes with a change of the words that turns the mark,
at either end of a word, into one mark. -/
theorem insertAt_reword {φ : List Mark → List Mark} {x y : Mark}
    (h1 : ∀ w, φ (x :: w) = y :: φ w) (h2 : ∀ w, φ (w ++ [x]) = φ w ++ [y]) (ε : End)
    (cs : List τ) (d : Diagram σ) :
    (insertAt ε x d).reword φ cs = insertAt ε y (d.reword φ cs) := by
  have h : ((d.strands.map fun s : Strand =>
      if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s).map
        fun s : Strand => (s.1, φ s.2.1, s.2.2)) =
      (d.strands.map fun s : Strand => (s.1, φ s.2.1, s.2.2)).map fun s : Strand =>
        if s.1 = ε then (s.1, y :: s.2.1, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1 ++ [y], s.2.2) else s := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    split_ifs
    · rw [h1]
    · rw [h2]
    · rfl
  unfold insertAt reword setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [h]

/-- Putting a mark next to an end is undone by a change of the words that forgets the mark at
either end of a word. -/
theorem insertAt_reword_of_forget {φ : List Mark → List Mark} {x : Mark}
    (h1 : ∀ w, φ (x :: w) = φ w) (h2 : ∀ w, φ (w ++ [x]) = φ w) (ε : End)
    (cs : List τ) (d : Diagram σ) : (insertAt ε x d).reword φ cs = d.reword φ cs := by
  have h : ((d.strands.map fun s : Strand =>
      if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s).map
        fun s : Strand => (s.1, φ s.2.1, s.2.2)) =
      d.strands.map fun s : Strand => (s.1, φ s.2.1, s.2.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    split_ifs
    · rw [h1]
    · rw [h2]
    · rfl
  unfold insertAt reword setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk]
  rw [h]

/-- Taking a surviving arrow end from its place and putting it next to an end of the skeleton
commutes with a valid restriction. -/
theorem insertAt_rmF_reword_restrict {d : Diagram Unit} {cs : List ℕ} {f : ℕ → ℕ}
    {cs' : List Unit} (hv : (d.reword (Mark.restrict cs f) cs').Valid) {m : Mark}
    (hm : m ∈ d.marks) (hs : Mark.survives cs m = true) (ε : End) :
    (insertAt ε m (d.bindMarks (ArrowFlow.rmF m))).reword (Mark.restrict cs f) cs' =
      insertAt ε (Mark.map f m)
        ((d.reword (Mark.restrict cs f) cs').bindMarks (ArrowFlow.rmF (Mark.map f m))) := by
  rw [insertAt_reword (y := Mark.map f m) (fun w => Mark.restrict_cons_of_survives cs f hs w)
    (fun w => by
      rw [Mark.restrict_append, Mark.restrict_cons_of_survives cs f hs, Mark.restrict_nil]),
    bindMarks_eq_reword, bindMarks_eq_reword, reword_reword, reword_reword, chords_reword]
  refine congrArg (insertAt ε (Mark.map f m)) (reword_congr (fun w hw => ?_) cs')
  exact Mark.restrict_flatMap_rmF cs f hs w fun x hx hxs e =>
    restrict_inj hv (mem_marks_of_mem_words hw hx) hm hxs hs e

/-- Taking an arrow end that does not survive from its place and putting it next to an end of
the skeleton is not seen by a restriction. -/
theorem insertAt_rmF_reword_restrict_of_not_survives {d : Diagram Unit} (cs : List ℕ)
    (f : ℕ → ℕ) (cs' : List Unit) {m : Mark} (hs : ¬ Mark.survives cs m = true) (ε : End) :
    (insertAt ε m (d.bindMarks (ArrowFlow.rmF m))).reword (Mark.restrict cs f) cs' =
      d.reword (Mark.restrict cs f) cs' := by
  rw [insertAt_reword_of_forget (fun w => Mark.restrict_cons_of_not_survives cs f hs w)
    (fun w => by
      rw [Mark.restrict_append, Mark.restrict_cons_of_not_survives cs f hs, Mark.restrict_nil,
        List.append_nil]),
    bindMarks_eq_reword, reword_reword]
  exact reword_congr (fun w _ => Mark.restrict_flatMap_rmF_of_not_survives cs f hs w) cs'

/-- Changing every mark is a change of the words. -/
theorem mapMarks_eq_reword (g : Mark → Mark) (d : Diagram σ) :
    d.mapMarks g = d.reword (fun w => w.map g) d.chords := rfl

/-- The cyclic words of the restrictions of a list of words are the images of their cyclic
words under one map of cyclic words. -/
theorem cycles_map_restrict (cs : List ℕ) (f : ℕ → ℕ) (L : List (List Mark)) :
    List.map (fun (w : Cycle Mark) => w)
        ((L.map (Mark.restrict cs f)) >>= fun a => pure (a : Cycle Mark)) =
      (List.map (fun (w : Cycle Mark) => w) (L >>= fun a => pure (a : Cycle Mark))).map
        (Quotient.map (sa := List.IsRotated.setoid Mark) (sb := List.IsRotated.setoid Mark)
          (Mark.restrict cs f) fun _ _ h => Mark.restrict_isRotated cs f h) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.map_cons]
    change (Mark.restrict cs f w : Cycle Mark) :: _ = (Mark.restrict cs f w : Cycle Mark) :: _
    exact congrArg _ ih

/-- Two diagrams that are equal as diagrams on a skeleton have restrictions that are equal as
diagrams on a skeleton. -/
theorem Same.reword_restrict {d d' : Diagram σ} (h : Same d d') (cs : List ℕ) (f : ℕ → ℕ)
    (cs' : List τ) :
    Same (d.reword (Mark.restrict cs f) cs') (d'.reword (Mark.restrict cs f) cs') := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  refine ⟨h1, h2, h3, rfl, h5.map _, ?_⟩
  rw [loops_reword, loops_reword]
  exact (List.Perm.of_eq (cycles_map_restrict cs f d'.loops)).trans
    ((h6.map _).trans (List.Perm.of_eq (cycles_map_restrict cs f d.loops).symm))

/-- Changing the words is a change of the words that keeps the chords. -/
theorem mapWords_eq_reword (φ : List Mark → List Mark) (d : Diagram σ) :
    d.mapWords φ = d.reword φ d.chords := rfl

/-- A map of words that fixes the words of a diagram does not change the diagram. -/
theorem mapWords_eq_self {φ : List Mark → List Mark} {d : Diagram σ}
    (h : ∀ w ∈ d.words, φ w = w) : d.mapWords φ = d := by
  rw [mapWords_congr (ψ := id) h]
  unfold mapWords setStrands setLoops
  simp only [id, Prod.mk.eta, List.map_id', List.map_id]
  rfl

/-- In a valid diagram an arrow end lies on one word only. -/
theorem Valid.eq_of_mem_words {d : Diagram σ} (hd : d.Valid) {w w' : List Mark}
    (hw : w ∈ d.words) (hw' : w' ∈ d.words) {x : Mark} (hx : x ≠ Mark.wen) (h : x ∈ w)
    (h' : x ∈ w') : w = w' := by
  by_contra hne
  have hnd : (d.marks.filter fun x => x ≠ Mark.wen).Nodup :=
    hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  unfold marks at hnd
  rw [List.filter_flatten] at hnd
  have hp := (List.nodup_flatten.1 hnd).2
  rw [List.pairwise_map] at hp
  have : Std.Symm (fun a b : List Mark => List.Disjoint (a.filter fun x => x ≠ Mark.wen)
      (b.filter fun x => x ≠ Mark.wen)) := ⟨fun _ _ hab => hab.symm⟩
  exact hp.forall hw hw' hne (List.mem_filter.2 ⟨h, decide_eq_true hx⟩)
    (List.mem_filter.2 ⟨h', decide_eq_true hx⟩)

/-- In a valid diagram an arrow end occurs at most once on a word. -/
theorem Valid.count_le_one {d : Diagram Unit} (hd : d.Valid) {w : List Mark}
    (hw : w ∈ d.words) {x : Mark} (hx : x ≠ Mark.wen) : w.count x ≤ 1 := by
  have h1 : w.count x ≤ d.marks.count x := (List.sublist_flatten_of_mem hw).count_le x
  by_cases hm : x ∈ d.marks
  · rw [ArrowFlow.count_marks_of_valid hd hx hm] at h1
    exact h1
  · rw [List.count_eq_zero.2 hm] at h1
    omega

/-- Moving a wen across a surviving arrow end that follows it commutes with a valid
restriction, and the wen still stands before the arrow end in the restricted diagram. -/
theorem mapWords_swapAdj_reword_restrict {d : Diagram Unit} (hd : d.Valid) {cs : List ℕ}
    {f : ℕ → ℕ} {cs' : List Unit} (hv : (d.reword (Mark.restrict cs f) cs').Valid) {y : Mark}
    (hyw : y ≠ Mark.wen) (hs : Mark.survives cs y = true) (hb : Before Mark.wen y d) :
    (d.mapWords (swapAdj Mark.wen y)).reword (Mark.restrict cs f) cs' =
        (d.reword (Mark.restrict cs f) cs').mapWords (swapAdj Mark.wen (Mark.map f y)) ∧
      Before Mark.wen (Mark.map f y) (d.reword (Mark.restrict cs f) cs') := by
  obtain ⟨w₀, hw₀, hin⟩ := hb
  have hy₀ : y ∈ w₀ := hin.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hym : y ∈ d.marks := mem_marks_of_mem_words hw₀ hy₀
  refine ⟨?_, Mark.restrict cs f w₀, ?_, ?_⟩
  · rw [mapWords_eq_reword, mapWords_eq_reword, reword_reword, reword_reword, chords_reword]
    refine reword_congr (fun w hw => ?_) cs'
    exact Mark.restrict_swapAdj_wen cs f hyw hs (hd.count_le_one hw hyw)
      (fun z hz hzs e => restrict_inj hv (mem_marks_of_mem_words hw hz) hym hzs hs e)
      (fun h => by rw [hd.eq_of_mem_words hw hw₀ hyw h hy₀]; exact hin)
  · rw [words_reword]
    exact List.mem_map_of_mem hw₀
  · obtain ⟨u, t, rfl⟩ := hin
    refine ⟨Mark.restrict cs f u, Mark.restrict cs f t, ?_⟩
    rw [Mark.restrict_append, Mark.restrict_append, Mark.restrict_cons_wen,
      Mark.restrict_cons_of_survives cs f hs, Mark.restrict_nil]

/-- Moving a letter across a neighbour that does not survive is not seen by a restriction. -/
theorem mapWords_swapAdj_reword_restrict_of_not_survives (d : Diagram σ) (cs : List ℕ)
    (f : ℕ → ℕ) (cs' : List τ) (x : Mark) {y : Mark} (hs : ¬ Mark.survives cs y = true) :
    (d.mapWords (swapAdj x y)).reword (Mark.restrict cs f) cs' =
      d.reword (Mark.restrict cs f) cs' := by
  rw [mapWords_eq_reword, reword_reword]
  exact reword_congr (fun w _ => Mark.restrict_swapAdj_of_not_survives cs f x hs w) cs'

/-- Removing a wen that is the mark nearest to an end commutes with a restriction, and the
restricted diagram has a wen nearest to this end. -/
theorem dropAt_reword_restrict {d : Diagram σ} (hnd : d.strandEnds.Nodup) {ε : End}
    (h : NextTo Mark.wen ε d) (cs : List ℕ) (f : ℕ → ℕ) (cs' : List τ) :
    (dropAt ε d).reword (Mark.restrict cs f) cs' = dropAt ε (d.reword (Mark.restrict cs f) cs') ∧
      NextTo Mark.wen ε (d.reword (Mark.restrict cs f) cs') := by
  obtain ⟨s, hs, h'⟩ := h
  have hne := ends_ne_of_nodup hnd hs
  refine ⟨?_, (s.1, Mark.restrict cs f s.2.1, s.2.2),
    List.mem_map_of_mem (f := fun s : Strand => (s.1, Mark.restrict cs f s.2.1, s.2.2)) hs, ?_⟩
  · have e : ((d.strands.map fun s : Strand =>
        if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s).map
          fun s : Strand => (s.1, Mark.restrict cs f s.2.1, s.2.2)) =
        (d.strands.map fun s : Strand => (s.1, Mark.restrict cs f s.2.1, s.2.2)).map
          fun s : Strand => if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
            else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply]
      by_cases h1 : t.1 = ε
      · have hts : t = s := eq_of_common_end hnd ht hs (Or.inl h1) (h'.imp And.left And.left)
        subst hts
        have hw : t.2.1.head? = some Mark.wen := by
          rcases h' with h' | h'
          · exact h'.2
          · exact absurd (h1.trans h'.1.symm) hne
        rw [if_pos h1, if_pos h1, Mark.restrict_tail_of_wen cs f hw]
      · by_cases h2 : t.2.2 = ε
        · have hts : t = s := eq_of_common_end hnd ht hs (Or.inr h2) (h'.imp And.left And.left)
          subst hts
          have hw : t.2.1.getLast? = some Mark.wen := by
            rcases h' with h' | h'
            · exact absurd h'.1 h1
            · exact h'.2
          rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, Mark.restrict_dropLast_of_wen cs f hw]
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
    unfold dropAt reword setStrands
    simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
    rw [e]
  · rcases h' with h' | h'
    · exact Or.inl ⟨h'.1, Mark.head?_restrict_of_wen cs f h'.2⟩
    · exact Or.inr ⟨h'.1, Mark.getLast?_restrict_of_wen cs f h'.2⟩

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The class of a valid diagram `T` from which arrows are removed is the class of its
restriction by any restriction that makes valid a valid diagram with as many arrows. -/
theorem of_removeChords_eq {d T : Diagram Unit} (hd : d.Valid) (hT : T.Valid)
    (hn : T.chords.length = d.chords.length) {cs : List ℕ} {f : ℕ → ℕ} {cs' : List Unit}
    (hv : (d.reword (Mark.restrict cs f) cs').Valid) :
    of K o (removeChords cs T) = of K o (T.reword (Mark.restrict cs f) cs') :=
  (of_reword_restrict o hT cs f cs' (valid_reword_restrict hd hT hn hv)).symm

end ArrowSpace

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-! ### Sums of terms of the coproduct -/

/-- A signed sum of tensor products with a common second factor. -/
theorem sum_map_smul_tmul_left {ι : Type*} (L : List ι) (c : ι → K) (A : ι → Raw K o)
    (X : Raw K o) :
    (L.map fun t => c t • (A t ⊗ₜ[K] X)).sum = (L.map fun t => c t • A t).sum ⊗ₜ[K] X := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, TensorProduct.add_tmul,
      TensorProduct.smul_tmul']

/-- A signed sum of tensor products with a common first factor. -/
theorem sum_map_smul_tmul_right {ι : Type*} (L : List ι) (c : ι → K) (X : Raw K o)
    (B : ι → Raw K o) :
    (L.map fun t => c t • (X ⊗ₜ[K] B t)).sum = X ⊗ₜ[K] (L.map fun t => c t • B t).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, TensorProduct.tmul_add,
      TensorProduct.tmul_smul]

/-- The coproduct of a signed sum of valid diagrams with the same number `n` of arrows, as a
sum over the sets of arrows. -/
theorem splitLin_formalSum_eq_sum (p : ℕ) {ts : List (ℤ × Diagram Unit)} {n : ℕ}
    (hv : ∀ t ∈ ts, t.2.Valid) (hn : ∀ t ∈ ts, t.2.chords.length = n) :
    splitLin K o p (ArrowRel.formalSum K ts) =
      ∑ S ∈ (Finset.range n).powersetCard p, (ts.map fun t => (t.1 : K) •
        (of K o (removeChords ((List.range n).filter fun c => c ∉ S) t.2) ⊗ₜ[K]
          of K o (removeChords ((List.range n).filter fun c => c ∈ S) t.2))).sum := by
  rw [splitLin_formalSum K o p hv]
  induction ts with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun t' ht' => hv t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hn t' (List.mem_cons_of_mem _ ht')), hn t List.mem_cons_self,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [List.map_cons, List.sum_cons]
    unfold splitTerm
    rw [hn t List.mem_cons_self]

/-- A signed sum of valid diagrams with the same number of arrows is sent to zero by the
coproduct when there is an arrow `a` such that the diagrams have the same class once `a` is
removed with any other arrows, and such that the signed sum of their classes vanishes when
any arrows other than `a` are removed. -/
theorem splitLin_formalSum_eq_zero (p : ℕ) {ts : List (ℤ × Diagram Unit)} {n a : ℕ}
    (hv : ∀ t ∈ ts, t.2.Valid) (hn : ∀ t ∈ ts, t.2.chords.length = n) (ha : a < n)
    (h0 : ∀ cs : List ℕ, a ∉ cs →
      (ts.map fun t => (t.1 : K) • of K o (removeChords cs t.2)).sum = 0)
    (h1 : ∀ cs : List ℕ, a ∈ cs → ∀ t ∈ ts, ∀ t' ∈ ts,
      of K o (removeChords cs t.2) = of K o (removeChords cs t'.2)) :
    splitLin K o p (ArrowRel.formalSum K ts) = 0 := by
  rw [splitLin_formalSum_eq_sum K o p hv hn]
  refine Finset.sum_eq_zero fun S _ => ?_
  rcases ts with _ | ⟨t₀, L⟩
  · simp
  · by_cases haS : a ∈ S
    · have hin : a ∈ (List.range n).filter fun c => c ∈ S :=
        List.mem_filter.2 ⟨List.mem_range.2 ha, decide_eq_true haS⟩
      have hout : a ∉ (List.range n).filter fun c => c ∉ S := fun h =>
        (of_decide_eq_true (List.mem_filter.1 h).2) haS
      rw [List.map_congr_left (g := fun t : ℤ × Diagram Unit => (t.1 : K) •
        (of K o (removeChords ((List.range n).filter fun c => c ∉ S) t.2) ⊗ₜ[K]
          of K o (removeChords ((List.range n).filter fun c => c ∈ S) t₀.2)))
        (fun t ht => by rw [h1 _ hin t ht t₀ List.mem_cons_self]),
        sum_map_smul_tmul_left K o _ (fun t : ℤ × Diagram Unit => (t.1 : K))
          (fun t : ℤ × Diagram Unit =>
            of K o (removeChords ((List.range n).filter fun c => c ∉ S) t.2)),
        h0 _ hout, TensorProduct.zero_tmul]
    · have hout : a ∈ (List.range n).filter fun c => c ∉ S :=
        List.mem_filter.2 ⟨List.mem_range.2 ha, decide_eq_true haS⟩
      have hin : a ∉ (List.range n).filter fun c => c ∈ S := fun h =>
        haS (of_decide_eq_true (List.mem_filter.1 h).2)
      rw [List.map_congr_left (g := fun t : ℤ × Diagram Unit => (t.1 : K) •
        (of K o (removeChords ((List.range n).filter fun c => c ∉ S) t₀.2) ⊗ₜ[K]
          of K o (removeChords ((List.range n).filter fun c => c ∈ S) t.2)))
        (fun t ht => by rw [h1 _ hout t ht t₀ List.mem_cons_self]),
        sum_map_smul_tmul_right K o _ (fun t : ℤ × Diagram Unit => (t.1 : K)) _
          (fun t : ℤ × Diagram Unit =>
            of K o (removeChords ((List.range n).filter fun c => c ∈ S) t.2)),
        h0 _ hin, TensorProduct.tmul_zero]

/-- The difference of two valid diagrams with the same number of arrows is sent to zero by the
coproduct when the two diagrams have the same class after the removal of any arrows. -/
theorem splitLin_sub_eq_zero (p : ℕ) {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (hn : d'.chords.length = d.chords.length)
    (h : ∀ cs : List ℕ, of K o (removeChords cs d) = of K o (removeChords cs d')) :
    splitLin K o p (Finsupp.single d 1 - Finsupp.single d' 1) = 0 := by
  rw [map_sub, splitLin_single_of_valid K o p hd, splitLin_single_of_valid K o p hd', hn,
    sub_eq_zero]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold splitTerm
  rw [hn, h, h]

/-- A valid diagram is sent to zero by the coproduct when it has an arrow `a` such that its
class vanishes after the removal of any arrows other than `a`. -/
theorem splitLin_single_eq_zero (p : ℕ) {d : Diagram Unit} (hd : d.Valid) {a : ℕ}
    (h : ∀ cs : List ℕ, a ∉ cs → of K o (removeChords cs d) = 0) :
    splitLin K o p (Finsupp.single d 1) = 0 := by
  rw [splitLin_single_of_valid K o p hd]
  refine Finset.sum_eq_zero fun S _ => ?_
  unfold splitTerm
  by_cases haS : a ∈ S
  · rw [h _ fun hmem => (of_decide_eq_true (List.mem_filter.1 hmem).2) haS,
      TensorProduct.zero_tmul]
  · rw [h ((List.range d.chords.length).filter fun c => c ∈ S)
      fun hmem => haS (of_decide_eq_true (List.mem_filter.1 hmem).2), TensorProduct.tmul_zero]

/-- The sum of two valid diagrams with the same number of arrows is sent to zero by the
coproduct when there is an arrow `c` such that the two diagrams have the same class once `c`
is removed with any other arrows, and opposite classes when any arrows other than `c` are
removed. -/
theorem splitLin_add_eq_zero (p : ℕ) {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (hn : d'.chords.length = d.chords.length) {c : ℕ} (hc : c < d.chords.length)
    (h1 : ∀ cs : List ℕ, c ∈ cs → of K o (removeChords cs d) = of K o (removeChords cs d'))
    (h0 : ∀ cs : List ℕ, c ∉ cs →
      of K o (removeChords cs d) + of K o (removeChords cs d') = 0) :
    splitLin K o p (Finsupp.single d 1 + Finsupp.single d' 1) = 0 := by
  rw [map_add, splitLin_single_of_valid K o p hd, splitLin_single_of_valid K o p hd', hn,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S _ => ?_
  unfold splitTerm
  rw [hn]
  by_cases hcS : c ∈ S
  · have hin : c ∈ (List.range d.chords.length).filter fun c => c ∈ S :=
      List.mem_filter.2 ⟨List.mem_range.2 hc, decide_eq_true hcS⟩
    have hout : c ∉ (List.range d.chords.length).filter fun c => c ∉ S := fun h =>
      (of_decide_eq_true (List.mem_filter.1 h).2) hcS
    rw [← h1 _ hin, ← TensorProduct.add_tmul, h0 _ hout, TensorProduct.zero_tmul]
  · have hout : c ∈ (List.range d.chords.length).filter fun c => c ∉ S :=
      List.mem_filter.2 ⟨List.mem_range.2 hc, decide_eq_true hcS⟩
    have hin : c ∉ (List.range d.chords.length).filter fun c => c ∈ S := fun h =>
      hcS (of_decide_eq_true (List.mem_filter.1 h).2)
    rw [← h1 _ hout, ← TensorProduct.tmul_add, h0 _ hin, TensorProduct.tmul_zero]

/-! ### The relations in the space of arrow diagrams -/

/-- A relation of arrow diagrams is zero in the space of arrow diagrams. -/
theorem mk_eq_zero_of_mem_rel {r : Diagram Unit →₀ K} (h : r ∈ ArrowRel K o) : mk K o r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (subset_ideal K o h)

/-- The relation TC in the space of arrow diagrams. -/
theorem sum_tcTerms {d : Diagram Unit} {a b : ℕ} (hd : d.Valid) (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hab : a ≠ b) :
    ((ArrowRel.tcTerms d a b).map fun t => (t.1 : K) • of K o t.2).sum = 0 := by
  rw [← mk_formalSum]
  exact mk_eq_zero_of_mem_rel K o (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨d, a, b, hd, Finset.mem_range.2 ha, Finset.mem_range.2 hb, hab, Or.inl rfl⟩))))))

/-- The relation 4T in the space of arrow diagrams. -/
theorem sum_fourTTerms {d : Diagram Unit} {a b : ℕ} (hd : d.Valid) (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hab : a ≠ b) :
    ((ArrowRel.fourTTerms d a b).map fun t => (t.1 : K) • of K o t.2).sum = 0 := by
  rw [← mk_formalSum]
  exact mk_eq_zero_of_mem_rel K o (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨d, a, b, hd, Finset.mem_range.2 ha, Finset.mem_range.2 hb, hab, Or.inr rfl⟩))))))

/-- The relation RI in the space of arrow diagrams. -/
theorem sum_riTerms {d : Diagram Unit} {a : ℕ} (hd : d.Valid) (ha : a < d.chords.length) :
    ((ArrowRel.riTerms d a).map fun t => (t.1 : K) • of K o t.2).sum = 0 := by
  rw [← mk_formalSum]
  exact mk_eq_zero_of_mem_rel K o (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨rfl, d, a, hd, Finset.mem_range.2 ha, rfl⟩)))))

/-- The relation VI in the space of arrow diagrams. -/
theorem sum_viTerms {d : Diagram Unit} {v : ℕ} {m : Mark} (hd : d.Valid)
    (hv : v < d.vertices.length) (hm : m ∈ d.marks) (hw : m ≠ Mark.wen) :
    ((ArrowRel.viTerms d v m).map fun t => (t.1 : K) • of K o t.2).sum = 0 := by
  rw [← mk_formalSum]
  exact mk_eq_zero_of_mem_rel K o (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨d, v, m, hd, Finset.mem_range.2 hv, hm, hw, rfl⟩))))

/-- The relation CP in the space of arrow diagrams. -/
theorem of_cpTerm {d : Diagram Unit} {k a : ℕ} (hd : d.Valid) (hk : k < d.caps)
    (ha : a < d.chords.length) : of K o (ArrowRel.cpTerm d k a) = 0 :=
  mk_eq_zero_of_mem_rel K o (Or.inl (Or.inl (Or.inr
    ⟨d, k, a, hd, Finset.mem_range.2 hk, Finset.mem_range.2 ha, rfl⟩)))

/-- Two valid diagrams that differ by a wen relation that keeps the sign have the same class
in the space of arrow diagrams on skeleta with wens. -/
theorem of_eq_of_mem_wenMoves {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : d' ∈ ArrowRel.wenMoves d) : of K false d = of K false d' :=
  (Submodule.Quotient.eq _).2 (subset_ideal K false
    (Or.inl (Or.inr ⟨rfl, d, d', hd, hd', h, rfl⟩)))

/-- Two diagrams that differ by the relation FR for a tail have opposite classes in the space
of arrow diagrams on skeleta with wens. -/
theorem of_add_of_mem_wenTailMoves {d d' : Diagram Unit} (hd : d.Valid)
    (h : d' ∈ ArrowRel.wenTailMoves d) : of K false d + of K false d' = 0 := by
  have h0 := mk_eq_zero_of_mem_rel K false (r := Finsupp.single d 1 + Finsupp.single d' 1)
    (Or.inr ⟨rfl, d, d', hd, h, rfl⟩)
  rwa [map_add] at h0

/-! ### Moving an arrow end next to another one, and removing arrows -/

variable {K}

/-- In a valid restriction of a valid diagram, the image of a surviving arrow is an arrow. -/
theorem lt_of_valid_restrict {d : Diagram Unit} (hd : d.Valid) {cs : List ℕ} {f : ℕ → ℕ}
    {cs' : List Unit} (hv : (d.reword (Mark.restrict cs f) cs').Valid) {a : ℕ}
    (ha : a < d.chords.length) (hs : a ∉ cs) : f a < cs'.length :=
  hv.chord_lt (x := Mark.over (f a)) (mem_marks_reword_restrict (f := f)
    (ArrowFlow.over_mem_marks hd ha) (by simpa using hs)) rfl

/-- In a valid restriction of a valid diagram, two surviving arrows have different images. -/
theorem ne_of_valid_restrict {d : Diagram Unit} (hd : d.Valid) {cs : List ℕ} {f : ℕ → ℕ}
    {cs' : List Unit} (hv : (d.reword (Mark.restrict cs f) cs').Valid) {a b : ℕ}
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hsa : a ∉ cs) (hsb : b ∉ cs)
    (hab : a ≠ b) : f a ≠ f b := fun e =>
  hab (Sum.inl.inj (Sum.inl.inj (restrict_inj hv (x := Mark.over a) (y := Mark.over b)
    (ArrowFlow.over_mem_marks hd ha) (ArrowFlow.over_mem_marks hd hb) (by simpa using hsa)
    (by simpa using hsb) (congrArg Mark.over e))))

/-- Removing the arrow of an end that has been moved gives the class of the diagram with
this arrow removed. -/
theorem of_removeChords_reattach_of_not_survives {d : Diagram Unit} (hd : d.Valid)
    {m m' : Mark} (hne : m ≠ m') (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (h1 : m ∈ d.marks)
    (h2 : m' ∈ d.marks) (b : Bool) {cs : List ℕ} (hs : ¬ Mark.survives cs m = true) :
    of K o (removeChords cs (ArrowRel.reattach d m m' b)) = of K o (removeChords cs d) := by
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
  rw [of_removeChords_eq K o hd (ArrowFlow.valid_reattach hd hne hm hm' h1 h2 b) rfl hv,
    ← of_reword_restrict o hd cs f cs' hv, ArrowFlow.reattach_eq, bindMarks_eq_reword,
    reword_reword]
  exact congrArg (of K o) (reword_congr
    (fun w _ => Mark.restrict_flatMap_reF_of_not_survives cs f m' b hs w) cs')

/-- When the arrow of the mark next to which an end is moved is removed, the class does not
depend on the side on which the end is put. -/
theorem of_removeChords_reattach_comm {d : Diagram Unit} (hd : d.Valid)
    {m m' : Mark} (hne : m ≠ m') (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (h1 : m ∈ d.marks)
    (h2 : m' ∈ d.marks) {cs : List ℕ} (hs : ¬ Mark.survives cs m' = true) :
    of K o (removeChords cs (ArrowRel.reattach d m m' true)) =
      of K o (removeChords cs (ArrowRel.reattach d m m' false)) := by
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
  rw [of_removeChords_eq K o hd (ArrowFlow.valid_reattach hd hne hm hm' h1 h2 true) rfl hv,
    of_removeChords_eq K o hd (ArrowFlow.valid_reattach hd hne hm hm' h1 h2 false) rfl hv,
    ArrowFlow.reattach_eq, ArrowFlow.reattach_eq, bindMarks_eq_reword, bindMarks_eq_reword,
    reword_reword, reword_reword]
  exact congrArg (of K o) (reword_congr
    (fun w _ => Mark.restrict_flatMap_reF_comm cs f m hs w) cs')

/-- When the arrows of an end that is moved and of the mark next to which it is moved are
kept, removing arrows commutes with the move. -/
theorem of_removeChords_reattach {d : Diagram Unit} (hd : d.Valid)
    {m m' : Mark} (hne : m ≠ m') (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (h1 : m ∈ d.marks)
    (h2 : m' ∈ d.marks) (b : Bool) {cs : List ℕ} {f : ℕ → ℕ} {cs' : List Unit}
    (hv : (d.reword (Mark.restrict cs f) cs').Valid) (hs : Mark.survives cs m = true)
    (hs' : Mark.survives cs m' = true) :
    of K o (removeChords cs (ArrowRel.reattach d m m' b)) =
      of K o (ArrowRel.reattach (d.reword (Mark.restrict cs f) cs') (Mark.map f m)
        (Mark.map f m') b) := by
  rw [of_removeChords_eq K o hd (ArrowFlow.valid_reattach hd hne hm hm' h1 h2 b) rfl hv,
    reattach_reword_restrict hv h1 h2 hs hs' b]

variable (K)

/-- The coproduct vanishes on the relation TC. -/
theorem splitLin_tcTerms (p : ℕ) {d : Diagram Unit} {a b : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    splitLin K o p (ArrowRel.formalSum K (ArrowRel.tcTerms d a b)) = 0 := by
  have hne : Mark.over a ≠ Mark.over b := fun h => hab (Sum.inl.inj (Sum.inl.inj h))
  have hma := ArrowFlow.over_mem_marks hd ha
  have hmb := ArrowFlow.over_mem_marks hd hb
  refine splitLin_formalSum_eq_zero K o p (n := d.chords.length) (a := a) ?_ ?_ ha ?_ ?_
  · intro t ht
    simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      exact ArrowFlow.valid_reattach hd hne (over_ne_wen a) (over_ne_wen b) hma hmb _
  · intro t ht
    simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro cs hacs
    simp only [ArrowRel.tcTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]
    by_cases hbcs : b ∈ cs
    · rw [of_removeChords_reattach_comm o hd hne (over_ne_wen a) (over_ne_wen b) hma hmb
        (by simpa using hbcs)]
      exact add_neg_cancel _
    · obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
      rw [of_removeChords_reattach o hd hne (over_ne_wen a) (over_ne_wen b) hma hmb true hv
          (by simpa using hacs) (by simpa using hbcs),
        of_removeChords_reattach o hd hne (over_ne_wen a) (over_ne_wen b) hma hmb false hv
          (by simpa using hacs) (by simpa using hbcs)]
      have h := sum_tcTerms K o hv (lt_of_valid_restrict hd hv ha hacs)
        (lt_of_valid_restrict hd hv hb hbcs) (ne_of_valid_restrict hd hv ha hb hacs hbcs hab)
      simp only [ArrowRel.tcTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero] at h
      exact h
  · intro cs hacs t ht t' ht'
    have key : ∀ t ∈ ArrowRel.tcTerms d a b,
        of K o (removeChords cs t.2) = of K o (removeChords cs d) := by
      intro t ht
      simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact of_removeChords_reattach_of_not_survives o hd hne (over_ne_wen a) (over_ne_wen b)
          hma hmb _ (by simpa using hacs)
    rw [key t ht, key t' ht']

/-- The coproduct vanishes on the relation 4T. -/
theorem splitLin_fourTTerms (p : ℕ) {d : Diagram Unit} {a b : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    splitLin K o p (ArrowRel.formalSum K (ArrowRel.fourTTerms d a b)) = 0 := by
  have hne : Mark.under a ≠ Mark.over b := (ArrowFlow.over_ne_under b a).symm
  have hne' : Mark.under a ≠ Mark.under b := fun h => hab (Sum.inr.inj (Sum.inl.inj h))
  have hma := ArrowFlow.under_mem_marks hd ha
  have hmb := ArrowFlow.over_mem_marks hd hb
  have hmb' := ArrowFlow.under_mem_marks hd hb
  refine splitLin_formalSum_eq_zero K o p (n := d.chords.length) (a := a) ?_ ?_ ha ?_ ?_
  · intro t ht
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ArrowFlow.valid_reattach hd hne (under_ne_wen a) (over_ne_wen b) hma hmb _
    · exact ArrowFlow.valid_reattach hd hne (under_ne_wen a) (over_ne_wen b) hma hmb _
    · exact ArrowFlow.valid_reattach hd hne' (under_ne_wen a) (under_ne_wen b) hma hmb' _
    · exact ArrowFlow.valid_reattach hd hne' (under_ne_wen a) (under_ne_wen b) hma hmb' _
  · intro t ht
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rfl
  · intro cs hacs
    simp only [ArrowRel.fourTTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]
    by_cases hbcs : b ∈ cs
    · rw [of_removeChords_reattach_comm o hd hne (under_ne_wen a) (over_ne_wen b) hma hmb
          (by simpa using hbcs),
        of_removeChords_reattach_comm o hd hne' (under_ne_wen a) (under_ne_wen b) hma hmb'
          (by simpa using hbcs)]
      rw [add_neg_cancel, add_zero, add_neg_cancel]
    · obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
      rw [of_removeChords_reattach o hd hne (under_ne_wen a) (over_ne_wen b) hma hmb true hv
          (by simpa using hacs) (by simpa using hbcs),
        of_removeChords_reattach o hd hne (under_ne_wen a) (over_ne_wen b) hma hmb false hv
          (by simpa using hacs) (by simpa using hbcs),
        of_removeChords_reattach o hd hne' (under_ne_wen a) (under_ne_wen b) hma hmb' true hv
          (by simpa using hacs) (by simpa using hbcs),
        of_removeChords_reattach o hd hne' (under_ne_wen a) (under_ne_wen b) hma hmb' false hv
          (by simpa using hacs) (by simpa using hbcs)]
      have h := sum_fourTTerms K o hv (lt_of_valid_restrict hd hv ha hacs)
        (lt_of_valid_restrict hd hv hb hbcs) (ne_of_valid_restrict hd hv ha hb hacs hbcs hab)
      simp only [ArrowRel.fourTTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero] at h
      exact h
  · intro cs hacs t ht t' ht'
    have key : ∀ t ∈ ArrowRel.fourTTerms d a b,
        of K o (removeChords cs t.2) = of K o (removeChords cs d) := by
      intro t ht
      simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact of_removeChords_reattach_of_not_survives o hd hne (under_ne_wen a) (over_ne_wen b)
          hma hmb _ (by simpa using hacs)
      · exact of_removeChords_reattach_of_not_survives o hd hne (under_ne_wen a) (over_ne_wen b)
          hma hmb _ (by simpa using hacs)
      · exact of_removeChords_reattach_of_not_survives o hd hne' (under_ne_wen a)
          (under_ne_wen b) hma hmb' _ (by simpa using hacs)
      · exact of_removeChords_reattach_of_not_survives o hd hne' (under_ne_wen a)
          (under_ne_wen b) hma hmb' _ (by simpa using hacs)
    rw [key t ht, key t' ht']

/-- The coproduct vanishes on the relation RI. -/
theorem splitLin_riTerms (p : ℕ) {d : Diagram Unit} {a : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) :
    splitLin K o p (ArrowRel.formalSum K (ArrowRel.riTerms d a)) = 0 := by
  have hne : Mark.under a ≠ Mark.over a := (ArrowFlow.over_ne_under a a).symm
  have hma := ArrowFlow.under_mem_marks hd ha
  have hmb := ArrowFlow.over_mem_marks hd ha
  refine splitLin_formalSum_eq_zero K o p (n := d.chords.length) (a := a) ?_ ?_ ha ?_ ?_
  · intro t ht
    simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      exact ArrowFlow.valid_reattach hd hne (under_ne_wen a) (over_ne_wen a) hma hmb _
  · intro t ht
    simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro cs hacs
    simp only [ArrowRel.riTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]
    obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
    rw [of_removeChords_reattach o hd hne (under_ne_wen a) (over_ne_wen a) hma hmb true hv
        (by simpa using hacs) (by simpa using hacs),
      of_removeChords_reattach o hd hne (under_ne_wen a) (over_ne_wen a) hma hmb false hv
        (by simpa using hacs) (by simpa using hacs)]
    have h := sum_riTerms K o hv (lt_of_valid_restrict hd hv ha hacs)
    simp only [ArrowRel.riTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero] at h
    exact h
  · intro cs hacs t ht t' ht'
    have key : ∀ t ∈ ArrowRel.riTerms d a,
        of K o (removeChords cs t.2) = of K o (removeChords cs d) := by
      intro t ht
      simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact of_removeChords_reattach_of_not_survives o hd hne (under_ne_wen a) (over_ne_wen a)
          hma hmb _ (by simpa using hacs)
    rw [key t ht, key t' ht']

/-! ### An arrow end next to a vertex or a cap -/

variable {K}

/-- When the arrow of an end that is put next to an end of the skeleton is kept, removing
arrows commutes with the move. -/
theorem of_removeChords_insertAt {d : Diagram Unit} (hd : d.Valid) {m : Mark}
    (hm : m ≠ Mark.wen) (hmem : m ∈ d.marks) {ε : End}
    (hε : ∃ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε) {cs : List ℕ} {f : ℕ → ℕ} {cs' : List Unit}
    (hv : (d.reword (Mark.restrict cs f) cs').Valid) (hs : Mark.survives cs m = true) :
    of K o (removeChords cs (insertAt ε m (d.bindMarks (ArrowFlow.rmF m)))) =
      of K o (insertAt ε (Mark.map f m)
        ((d.reword (Mark.restrict cs f) cs').bindMarks (ArrowFlow.rmF (Mark.map f m)))) := by
  rw [of_removeChords_eq K o hd (ArrowFlow.valid_insertAt_rmF hd hm hmem hε) rfl hv,
    insertAt_rmF_reword_restrict hv hmem hs ε]

/-- Removing the arrow of an end that has been put next to an end of the skeleton gives the
class of the diagram with this arrow removed. -/
theorem of_removeChords_insertAt_of_not_survives {d : Diagram Unit} (hd : d.Valid) {m : Mark}
    (hm : m ≠ Mark.wen) (hmem : m ∈ d.marks) {ε : End}
    (hε : ∃ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε) {cs : List ℕ}
    (hs : ¬ Mark.survives cs m = true) :
    of K o (removeChords cs (insertAt ε m (d.bindMarks (ArrowFlow.rmF m)))) =
      of K o (removeChords cs d) := by
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
  rw [of_removeChords_eq K o hd (ArrowFlow.valid_insertAt_rmF hd hm hmem hε) rfl hv,
    insertAt_rmF_reword_restrict_of_not_survives cs f cs' hs ε,
    of_reword_restrict o hd cs f cs' hv]

variable (K)

/-- The coproduct vanishes on the relation VI. -/
theorem splitLin_viTerms (p : ℕ) {d : Diagram Unit} {v : ℕ} {m : Mark} (hd : d.Valid)
    (hv : v < d.vertices.length) (hmem : m ∈ d.marks) (hm : m ≠ Mark.wen) :
    splitLin K o p (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  obtain ⟨a, hchord⟩ : ∃ a, m.chord = some a := by
    rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact ⟨c, rfl⟩
    · exact ⟨c, rfl⟩
    · exact absurd rfl hm
  have hε : ∀ l : Leg, ∃ s ∈ d.strands, s.1 = End.leg v l ∨ s.2.2 = End.leg v l :=
    fun l => hd.exists_strand_leg hv l
  refine splitLin_formalSum_eq_zero K o p (n := d.chords.length) (a := a) ?_ ?_
    (hd.chord_lt hmem hchord) ?_ ?_
  · intro t ht
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    exact ArrowFlow.valid_insertAt_rmF hd hm hmem (hε l)
  · intro t ht
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    rfl
  · intro cs hacs
    have hs : Mark.survives cs m = true := (Mark.survives_iff_of_chord hchord cs).2 hacs
    obtain ⟨f, cs', hv'⟩ := exists_valid_reword_restrict hd cs
    have h := sum_viTerms K o hv' (v := v) hv (mem_marks_reword_restrict (f := f) hmem hs)
      (fun e => hm ((Mark.map_eq_wen_iff f m).1 e))
    unfold ArrowRel.viTerms at h ⊢
    rw [List.map_map] at h ⊢
    rw [← h]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    simp only [Function.comp_apply]
    rw [isOut_reword]
    exact congrArg _ (of_removeChords_insertAt o hd hm hmem (hε l) hv' hs)
  · intro cs hacs t ht t' ht'
    have hs : ¬ Mark.survives cs m = true := fun h =>
      (Mark.survives_iff_of_chord hchord cs).1 h hacs
    have key : ∀ t ∈ ArrowRel.viTerms d v m,
        of K o (removeChords cs t.2) = of K o (removeChords cs d) := by
      intro t ht
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      exact of_removeChords_insertAt_of_not_survives o hd hm hmem (hε l) hs
    rw [key t ht, key t' ht']

/-- The coproduct vanishes on the relation CP. -/
theorem splitLin_cpTerm (p : ℕ) {d : Diagram Unit} {k a : ℕ} (hd : d.Valid) (hk : k < d.caps)
    (ha : a < d.chords.length) :
    splitLin K o p (Finsupp.single (ArrowRel.cpTerm d k a) 1) = 0 := by
  have hmem := ArrowFlow.under_mem_marks hd ha
  have hε := hd.exists_strand_cap hk
  refine splitLin_single_eq_zero K o p (a := a)
    (ArrowFlow.valid_insertAt_rmF hd (under_ne_wen a) hmem hε) fun cs hacs => ?_
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
  exact (of_removeChords_insertAt o hd (under_ne_wen a) hmem hε hv (by simpa using hacs)).trans
    (of_cpTerm K o hv hk (lt_of_valid_restrict hd hv ha hacs))

/-! ### Equal diagrams and renumbered arrows -/

/-- The coproduct vanishes on the difference of two valid diagrams that are equal as diagrams
on a skeleton. -/
theorem splitLin_same (p : ℕ) {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : Same d d') : splitLin K o p (Finsupp.single d 1 - Finsupp.single d' 1) = 0 := by
  have hn : d'.chords.length = d.chords.length := by rw [h.2.2.2.1]
  refine splitLin_sub_eq_zero K o p hd hd' hn fun cs => ?_
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
  have hv' := valid_reword_restrict hd hd' hn hv
  rw [← of_reword_restrict o hd cs f cs' hv, ← of_reword_restrict o hd' cs f cs' hv']
  exact of_eq_of_same K o hv hv' (h.reword_restrict cs f cs')

/-- Summing over the sets of `p` of the first `n` numbers, or over their inverse images under
a map that permutes these numbers, gives the same sum. -/
theorem sum_powersetCard_preimage {M : Type*} [AddCommMonoid M] {n : ℕ} {σ : ℕ → ℕ}
    (hlt : ∀ c < n, σ c < n) (hinj : ∀ c < n, ∀ c' < n, σ c = σ c' → c = c') (p : ℕ)
    (g : Finset ℕ → M) :
    ∑ S ∈ (Finset.range n).powersetCard p, g ((Finset.range n).filter fun c => σ c ∈ S) =
      ∑ S ∈ (Finset.range n).powersetCard p, g S := by
  have hsurj : ∀ s < n, ∃ c < n, σ c = s := by
    intro s hs
    obtain ⟨c, hc, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range n)
      (t := Finset.range n) (fun c _ => σ c) (fun c hc => Finset.mem_range.2
        (hlt c (Finset.mem_range.1 hc))) (fun c c' hc hc' e => hinj c (Finset.mem_range.1 hc) c'
        (Finset.mem_range.1 hc') e) le_rfl s (Finset.mem_range.2 hs)
    exact ⟨c, Finset.mem_range.1 hc, e.symm⟩
  have hinjOn : ∀ S : Finset ℕ, S ⊆ Finset.range n → Set.InjOn σ (S : Set ℕ) :=
    fun S hS c hc c' hc' e => hinj c (Finset.mem_range.1 (hS hc)) c' (Finset.mem_range.1 (hS hc')) e
  have hleft : ∀ S : Finset ℕ, S ⊆ Finset.range n →
      ((Finset.range n).filter fun c => σ c ∈ S).image σ = S := by
    intro S hS
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (Finset.mem_filter.1 hc).2
    · intro hs
      obtain ⟨c, hc, rfl⟩ := hsurj s (Finset.mem_range.1 (hS hs))
      exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 hc, hs⟩, rfl⟩
  refine Finset.sum_nbij' (fun S => (Finset.range n).filter fun c => σ c ∈ S)
    (fun S => S.image σ) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
    refine Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩
    rw [← Finset.card_image_of_injOn (hinjOn _ (Finset.filter_subset _ _)), hleft S hS1, hS2]
  · intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
    refine Finset.mem_powersetCard.2 ⟨fun s hs => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_range.2 (hlt c (Finset.mem_range.1 (hS1 hc)))
    · rw [Finset.card_image_of_injOn (hinjOn S hS1), hS2]
  · intro S hS
    exact hleft S (Finset.mem_powersetCard.1 hS).1
  · intro S hS
    obtain ⟨hS1, -⟩ := Finset.mem_powersetCard.1 hS
    ext c
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hc, c', hc', e⟩
      rwa [← hinj c' (Finset.mem_range.1 (hS1 hc')) c (Finset.mem_range.1 hc) e]
    · intro hc
      exact ⟨hS1 hc, c, hc, rfl⟩

/-- The class of a diagram with renumbered arrows from which arrows are removed is the class
of the diagram from which the arrows with these new numbers are removed. -/
theorem of_removeChords_mapMarks {d : Diagram Unit} (σ : ℕ → ℕ) (hd : d.Valid)
    (hd' : (d.mapMarks (Mark.map σ)).Valid) (cs : List ℕ) :
    of K o (removeChords cs (d.mapMarks (Mark.map σ))) =
      of K o (removeChords ((List.range d.chords.length).filter fun c => σ c ∈ cs) d) := by
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd' cs
  rw [← of_reword_restrict o hd' cs f cs' hv]
  have e : (d.mapMarks (Mark.map σ)).reword (Mark.restrict cs f) cs' =
      d.reword (Mark.restrict ((List.range d.chords.length).filter fun c => σ c ∈ cs) (f ∘ σ))
        cs' := by
    rw [mapMarks_eq_reword, reword_reword]
    refine reword_congr (fun w hw => ?_) cs'
    unfold Mark.restrict
    rw [List.filter_map, List.map_map]
    have h1 : w.filter (Mark.survives cs ∘ Mark.map σ) = w.filter
        (Mark.survives ((List.range d.chords.length).filter fun c => σ c ∈ cs)) := by
      refine List.filter_congr fun x hx => ?_
      have hxm := mem_marks_of_mem_words hw hx
      rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · have hc := hd.chord_lt hxm (c := c) rfl
        change Mark.survives cs (Mark.over (σ c)) = _
        simp [List.mem_filter, hc]
      · have hc := hd.chord_lt hxm (c := c) rfl
        change Mark.survives cs (Mark.under (σ c)) = _
        simp [List.mem_filter, hc]
      · change Mark.survives cs Mark.wen = _
        rw [Mark.survives_wen, Mark.survives_wen]
    rw [h1]
    exact List.map_congr_left fun x _ => Mark.map_map f σ x
  rw [e] at hv ⊢
  exact of_reword_restrict o hd _ _ cs' hv

/-- The coproduct vanishes on the difference of a valid diagram and the same diagram with its
arrows renumbered. -/
theorem splitLin_renumber (p : ℕ) {d : Diagram Unit} (σ : ℕ → ℕ) (hd : d.Valid)
    (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    splitLin K o p (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map σ)) 1) = 0 := by
  have hlt : ∀ c < d.chords.length, σ c < d.chords.length := by
    intro c hc
    refine hd'.chord_lt (x := Mark.over (σ c)) ?_ rfl
    rw [marks_mapMarks]
    exact List.mem_map_of_mem (f := Mark.map σ) (ArrowFlow.over_mem_marks hd hc)
  have hinj : ∀ c < d.chords.length, ∀ c' < d.chords.length, σ c = σ c' → c = c' := by
    intro c hc c' hc' e
    have hnd : ((d.marks.filter fun x => x ≠ Mark.wen).map (Mark.map σ)).Nodup := by
      rw [← filter_ne_wen_map, ← marks_mapMarks]
      exact hd'.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
    have h1 : ∀ a < d.chords.length, Mark.over a ∈ d.marks.filter fun x => x ≠ Mark.wen :=
      fun a ha => List.mem_filter.2 ⟨ArrowFlow.over_mem_marks hd ha,
        decide_eq_true (over_ne_wen a)⟩
    exact Sum.inl.inj (Sum.inl.inj (List.inj_on_of_nodup_map hnd (h1 c hc) (h1 c' hc')
      (congrArg Mark.over e)))
  rw [map_sub, splitLin_single_of_valid K o p hd, splitLin_single_of_valid K o p hd', sub_eq_zero,
    ← sum_powersetCard_preimage hlt hinj p (splitTerm K o d)]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold splitTerm
  change _ = of K o (removeChords ((List.range d.chords.length).filter fun c => c ∉ S)
      (d.mapMarks (Mark.map σ))) ⊗ₜ[K]
    of K o (removeChords ((List.range d.chords.length).filter fun c => c ∈ S)
      (d.mapMarks (Mark.map σ)))
  rw [of_removeChords_mapMarks K o σ hd hd', of_removeChords_mapMarks K o σ hd hd']
  have e1 : ((List.range d.chords.length).filter fun c =>
      σ c ∈ (List.range d.chords.length).filter fun c => c ∉ S) =
      (List.range d.chords.length).filter fun c =>
        c ∉ (Finset.range d.chords.length).filter fun c => σ c ∈ S := by
    refine List.filter_congr fun c hc => ?_
    have hc' := List.mem_range.1 hc
    simp [List.mem_filter, hc', hlt c hc']
  have e2 : ((List.range d.chords.length).filter fun c =>
      σ c ∈ (List.range d.chords.length).filter fun c => c ∈ S) =
      (List.range d.chords.length).filter fun c =>
        c ∈ (Finset.range d.chords.length).filter fun c => σ c ∈ S := by
    refine List.filter_congr fun c hc => ?_
    have hc' := List.mem_range.1 hc
    simp [List.mem_filter, hc', hlt c hc']
  rw [e1, e2]

/-! ### The wen relations -/

/-- The coproduct vanishes on the relation FR for the head of an arrow. -/
theorem splitLin_swapAdj_under (p : ℕ) {d : Diagram Unit} {c : ℕ} (hd : d.Valid)
    (hc : c < d.chords.length) :
    splitLin K false p (Finsupp.single d 1 -
      Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.under c))) 1) = 0 := by
  have hd' : (d.mapWords (swapAdj Mark.wen (Mark.under c))).Valid :=
    ArrowFlow.valid_mapWords_swapAdj hd _ _
  by_cases hb : Before Mark.wen (Mark.under c) d
  · refine splitLin_sub_eq_zero K false p hd hd' rfl fun cs => ?_
    obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
    have hv' := valid_reword_restrict hd hd' rfl hv
    rw [← of_reword_restrict false hd cs f cs' hv, ← of_reword_restrict false hd' cs f cs' hv']
    by_cases hcs : c ∈ cs
    · rw [mapWords_swapAdj_reword_restrict_of_not_survives d cs f cs' Mark.wen
        (by simpa using hcs)]
    · obtain ⟨e, -⟩ := mapWords_swapAdj_reword_restrict hd hv (under_ne_wen c)
        (by simpa using hcs) hb
      rw [e] at hv' ⊢
      exact of_eq_of_mem_wenMoves K hv hv' (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.2
          ⟨f c, List.mem_range.2 (lt_of_valid_restrict hd hv hc hcs), rfl⟩))))
  · have e : d.mapWords (swapAdj Mark.wen (Mark.under c)) = d := by
      refine mapWords_eq_self fun w hw => ?_
      rcases OneArrow.swapAdj_cases Mark.wen (Mark.under c) w with ⟨-, e⟩ | ⟨u, r, hw', -⟩
      · exact e
      · exact absurd ⟨w, hw, u, r, by rw [hw']; simp⟩ hb
    rw [e, sub_self, map_zero]

/-- Removing two neighbouring wens again and again from the words of a valid diagram gives a
valid diagram with the same class in the space of arrow diagrams on skeleta with wens. -/
theorem of_mapWords_iterate_dropWens {X : Diagram Unit} (hX : X.Valid) (k : ℕ) :
    (X.mapWords dropWens^[k]).Valid ∧
      of K false (X.mapWords dropWens^[k]) = of K false X := by
  induction k with
  | zero =>
    have e : X.mapWords dropWens^[0] = X := mapWords_eq_self fun w _ => rfl
    rw [e]
    exact ⟨hX, rfl⟩
  | succ k ih =>
    have e : X.mapWords dropWens^[k + 1] = (X.mapWords dropWens^[k]).mapWords dropWens := by
      rw [mapWords_mapWords, Function.iterate_succ']
    have hv : ((X.mapWords dropWens^[k]).mapWords dropWens).Valid :=
      ih.1.mapWords fun w => List.Perm.of_eq (filter_dropWens w)
    rw [e]
    refine ⟨hv, ?_⟩
    rw [← ih.2]
    exact (of_eq_of_mem_wenMoves K ih.1 hv (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton.2 rfl))))).symm

/-- Cancelling the wens of the words of a valid diagram gives a valid diagram with the same
class in the space of arrow diagrams on skeleta with wens. -/
theorem of_mapWords_cancelWens {X : Diagram Unit} (hX : X.Valid) :
    of K false (X.mapWords Mark.cancelWens) = of K false X := by
  have e : X.mapWords Mark.cancelWens = X.mapWords dropWens^[X.marks.length] :=
    mapWords_congr fun w hw =>
      (Mark.iterate_dropWens _ w (List.sublist_flatten_of_mem hw).length_le).symm
  rw [e]
  exact (of_mapWords_iterate_dropWens K hX _).2

/-- The coproduct vanishes on the relation W². -/
theorem splitLin_dropWens (p : ℕ) {d : Diagram Unit} (hd : d.Valid)
    (hd' : (d.mapWords dropWens).Valid) :
    splitLin K false p (Finsupp.single d 1 - Finsupp.single (d.mapWords dropWens) 1) = 0 := by
  refine splitLin_sub_eq_zero K false p hd hd' rfl fun cs => ?_
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
  have hv' := valid_reword_restrict hd hd' rfl hv
  rw [← of_reword_restrict false hd cs f cs' hv, ← of_reword_restrict false hd' cs f cs' hv',
    ← of_mapWords_cancelWens K hv, ← of_mapWords_cancelWens K hv']
  refine congrArg (of K false) ?_
  rw [mapWords_eq_reword, mapWords_eq_reword, mapWords_eq_reword, reword_reword, reword_reword,
    reword_reword, chords_reword, chords_reword]
  exact reword_congr (fun w _ => (Mark.cancelWens_restrict_dropWens cs f w).symm) cs'

/-- The coproduct vanishes on the relation CW. -/
theorem splitLin_dropAt_cap (p : ℕ) {d : Diagram Unit} {k : ℕ} (hd : d.Valid)
    (hd' : (dropAt (End.cap k) d).Valid) (hk : k < d.caps)
    (hnext : NextTo Mark.wen (End.cap k) d) :
    splitLin K false p (Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1) = 0 := by
  refine splitLin_sub_eq_zero K false p hd hd' rfl fun cs => ?_
  obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
  have hv' := valid_reword_restrict hd hd' rfl hv
  have hn : d.strandEnds.Nodup := (List.Perm.nodup_iff hd.1).2 d.nodup_skeletonEnds
  obtain ⟨e, hnext'⟩ := dropAt_reword_restrict hn hnext cs f cs'
  rw [← of_reword_restrict false hd cs f cs' hv, ← of_reword_restrict false hd' cs f cs' hv']
  rw [e] at hv' ⊢
  exact of_eq_of_mem_wenMoves K hv hv' (List.mem_append_left _ (List.mem_append_right _
    (List.mem_filterMap.2 ⟨k, List.mem_range.2 hk, if_pos hnext'⟩)))

/-- The coproduct vanishes on the relation TV. -/
theorem splitLin_dropAt_legs (p : ℕ) {d : Diagram Unit} {v : ℕ} (hd : d.Valid)
    (hv : v < d.vertices.length) (h0 : NextTo Mark.wen (End.leg v 0) d)
    (h1 : NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d))
    (h2 : NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)))
    (hd' : ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)).Valid) :
    splitLin K false p (Finsupp.single d 1 - Finsupp.single
      ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)) 1) = 0 := by
  refine splitLin_sub_eq_zero K false p hd hd' rfl fun cs => ?_
  obtain ⟨f, cs', hvr⟩ := exists_valid_reword_restrict hd cs
  have hvr' := valid_reword_restrict hd hd' rfl hvr
  have hn : d.strandEnds.Nodup := (List.Perm.nodup_iff hd.1).2 d.nodup_skeletonEnds
  have hn1 : (dropAt (End.leg v 0) d).strandEnds.Nodup := by rwa [strandEnds_dropAt]
  have hn2 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).strandEnds.Nodup := by
    rwa [strandEnds_dropAt]
  obtain ⟨e0, g0⟩ := dropAt_reword_restrict hn h0 cs f cs'
  obtain ⟨e1, g1⟩ := dropAt_reword_restrict hn1 h1 cs f cs'
  obtain ⟨e2, g2⟩ := dropAt_reword_restrict hn2 h2 cs f cs'
  rw [e0] at e1 g1
  rw [e1] at e2 g2
  rw [← of_reword_restrict false hd cs f cs' hvr, ← of_reword_restrict false hd' cs f cs' hvr']
  rw [← setVertices_reword, e2] at hvr' ⊢
  exact of_eq_of_mem_wenMoves K hvr hvr' (List.mem_append_right _
    (List.mem_filterMap.2 ⟨v, List.mem_range.2 hv, if_pos ⟨g0, g1, g2⟩⟩))

/-- The coproduct vanishes on the wen relations that keep the sign. -/
theorem splitLin_wenMoves (p : ℕ) {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : d' ∈ ArrowRel.wenMoves d) :
    splitLin K false p (Finsupp.single d 1 - Finsupp.single d' 1) = 0 := by
  unfold ArrowRel.wenMoves at h
  rw [List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact splitLin_swapAdj_under K p hd (List.mem_range.1 hc)
  · rw [List.mem_singleton] at h
    subst h
    exact splitLin_dropWens K p hd hd'
  · obtain ⟨k, hk, hsome⟩ := List.mem_filterMap.1 h
    by_cases hnext : NextTo Mark.wen (End.cap k) d
    · rw [if_pos hnext] at hsome
      cases hsome
      exact splitLin_dropAt_cap K p hd hd' (List.mem_range.1 hk) hnext
    · rw [if_neg hnext] at hsome
      cases hsome
  · obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.1 h
    by_cases hnext : NextTo Mark.wen (End.leg v 0) d ∧
        NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) ∧
        NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))
    · rw [if_pos hnext] at hsome
      cases hsome
      exact splitLin_dropAt_legs K p hd (List.mem_range.1 hv) hnext.1 hnext.2.1 hnext.2.2 hd'
    · rw [if_neg hnext] at hsome
      cases hsome

/-- The coproduct vanishes on the relation FR for the tail of an arrow. -/
theorem splitLin_wenTailMoves (p : ℕ) {d d' : Diagram Unit} (hd : d.Valid)
    (h : d' ∈ ArrowRel.wenTailMoves d) :
    splitLin K false p (Finsupp.single d 1 + Finsupp.single d' 1) = 0 := by
  unfold ArrowRel.wenTailMoves at h
  obtain ⟨c, hc, hsome⟩ := List.mem_filterMap.1 h
  have hc' := List.mem_range.1 hc
  by_cases hb : Before Mark.wen (Mark.over c) d
  · rw [if_pos hb] at hsome
    cases hsome
    have hd' : (d.mapWords (swapAdj Mark.wen (Mark.over c))).Valid :=
      ArrowFlow.valid_mapWords_swapAdj hd _ _
    refine splitLin_add_eq_zero K false p hd hd' rfl hc' (fun cs hcs => ?_) fun cs hcs => ?_
    · obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
      have hv' := valid_reword_restrict hd hd' rfl hv
      rw [← of_reword_restrict false hd cs f cs' hv,
        ← of_reword_restrict false hd' cs f cs' hv',
        mapWords_swapAdj_reword_restrict_of_not_survives d cs f cs' Mark.wen
          (by simpa using hcs)]
    · obtain ⟨f, cs', hv⟩ := exists_valid_reword_restrict hd cs
      have hv' := valid_reword_restrict hd hd' rfl hv
      obtain ⟨e, hb'⟩ := mapWords_swapAdj_reword_restrict hd hv (over_ne_wen c)
        (by simpa using hcs) hb
      rw [← of_reword_restrict false hd cs f cs' hv,
        ← of_reword_restrict false hd' cs f cs' hv', e]
      exact of_add_of_mem_wenTailMoves K hv (List.mem_filterMap.2
        ⟨f c, List.mem_range.2 (lt_of_valid_restrict hd hv hc' hcs), if_pos hb'⟩)
  · rw [if_neg hb] at hsome
    cases hsome

/-! ### All relations -/

/-- The part of the coproduct of arrow diagrams with `p` arrows in the first factor sends every
relation of arrow diagrams to zero. -/
theorem splitLin_rel (p : ℕ) {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    splitLin K o p r = 0 := by
  unfold ArrowRel at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | hr) | hr
  · obtain ⟨d, d', hd, hd', h, rfl⟩ := hr
    rcases h with h | ⟨σ, rfl⟩
    · exact splitLin_same K o p hd hd' h
    · exact splitLin_renumber K o p σ hd hd'
  · obtain ⟨d, a, b, hd, ha, hb, hab, h⟩ := hr
    rcases h with rfl | rfl
    · exact splitLin_tcTerms K o p hd (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
    · exact splitLin_fourTTerms K o p hd (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  · obtain ⟨-, d, a, hd, ha, rfl⟩ := hr
    exact splitLin_riTerms K o p hd (Finset.mem_range.1 ha)
  · obtain ⟨d, v, m, hd, hv, hmem, hm, rfl⟩ := hr
    exact splitLin_viTerms K o p hd (Finset.mem_range.1 hv) hmem hm
  · obtain ⟨d, k, a, hd, hk, ha, rfl⟩ := hr
    exact splitLin_cpTerm K o p hd (Finset.mem_range.1 hk) (Finset.mem_range.1 ha)
  · obtain ⟨rfl, d, d', hd, hd', hmem, rfl⟩ := hr
    exact splitLin_wenMoves K p hd hd' hmem
  · obtain ⟨rfl, d, d', hd, hmem, rfl⟩ := hr
    exact splitLin_wenTailMoves K p hd hmem

end ArrowSpace

end WFoamB
