import Canon.Lemmas.WFoam.WenParity
import Canon.Lemmas.WFoam.Wenjugation

/-!
# Cancelling the wens of a foam diagram

Lemma 4.19 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*: if a
w-tangled foam has an even number of wens along every path between two tangle ends and along
every cycle, then all of its wens cancel by the wen relations
(`WFoamB.Diagram.exists_wenFree_of_walks`).

The proof follows the source. The hypothesis gives a choice, for every vertex and every cap, of
whether to twist it (`WFoamB.Diagram.pot`); the twisted vertex relation and the relation CW put
a wen on each edge at a twisted vertex or cap (`WFoamB.Diagram.reflTransGen_twist_potOf`), after
which every edge carries an even number of wens; the flip relations then move the wens along
each edge until they are consecutive, and W² removes them
(`WFoamB.Diagram.reflTransGen_strip`). The result is the diagram without its wens in which a
crossing has changed its sign when an odd number of wens preceded its over passage
(`WFoamB.Diagram.strip`).

As an application, Definition 4.20 of the source holds for every valid diagram without wens:
the diagram with a wen at every tangle end is joined by relations of w-tangled foams to the
wenjugate diagram, in which all crossings have changed sign and all vertices have changed type
(`WFoamB.Diagram.eqvGen_twist_wenjugate`).
-/

namespace WFoamB

open Diagram

/-! ### Moving the wens along the edges -/

/-- The weight of the wens of a word: each wen counts the number of marks from its place to
the end of the word. -/
def wenWeight : List Mark → ℕ
  | [] => 0
  | a :: t => (if a = Mark.wen then t.length + 1 else 0) + wenWeight t

/-- Exchanging two consecutive letters keeps the length of a word. -/
theorem length_swapAdj (x y : Mark) (w : List Mark) : (swapAdj x y w).length = w.length :=
  (swapAdj_perm x y w).length_eq

/-- Removing two consecutive wens does not make a word longer. -/
theorem length_dropWens_le : ∀ w : List Mark, (dropWens w).length ≤ w.length
  | [] => le_refl _
  | [_] => le_refl _
  | a :: b :: t => by
    unfold dropWens
    split_ifs
    · simp only [List.length_cons]
      omega
    · have := length_dropWens_le (b :: t)
      simp only [List.length_cons] at this ⊢
      omega

/-- Moving a wen past the mark that follows it does not raise the weight of the wens. -/
theorem wenWeight_swapAdj_le {x : Mark} (hx : x ≠ Mark.wen) :
    ∀ w : List Mark, wenWeight (swapAdj Mark.wen x w) ≤ wenWeight w
  | [] => le_refl _
  | [_] => le_refl _
  | a :: b :: t => by
    unfold swapAdj
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp [wenWeight, hx]
    · have ih := wenWeight_swapAdj_le hx (b :: t)
      have hl := length_swapAdj Mark.wen x (b :: t)
      simp only [wenWeight, hl, List.length_cons] at ih ⊢
      omega

/-- Moving a wen past the mark that follows it lowers the weight of the wens. -/
theorem wenWeight_swapAdj_lt {x : Mark} (hx : x ≠ Mark.wen) :
    ∀ w : List Mark, [Mark.wen, x] <:+: w → wenWeight (swapAdj Mark.wen x w) < wenWeight w
  | [], h => by simp at h
  | [_], h => by
    have := h.length_le
    simp at this
  | a :: b :: t, h => by
    unfold swapAdj
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      simp [wenWeight, hx]
    · have h2 : [Mark.wen, x] <:+: b :: t := by
        rcases List.infix_cons_iff.1 h with h3 | h3
        · obtain ⟨rfl, rfl⟩ : Mark.wen = a ∧ x = b := by simpa using h3
          exact absurd ⟨rfl, rfl⟩ h'
        · exact h3
      have ih := wenWeight_swapAdj_lt hx (b :: t) h2
      have hl := length_swapAdj Mark.wen x (b :: t)
      simp only [wenWeight, hl, List.length_cons] at ih ⊢
      omega

/-- Removing two consecutive wens does not raise the weight of the wens. -/
theorem wenWeight_dropWens_le : ∀ w : List Mark, wenWeight (dropWens w) ≤ wenWeight w
  | [] => le_refl _
  | [_] => le_refl _
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · simp only [wenWeight]
      omega
    · have ih := wenWeight_dropWens_le (b :: t)
      have hl := length_dropWens_le (b :: t)
      simp only [wenWeight, List.length_cons] at ih hl ⊢
      split_ifs at ih ⊢ <;> omega

/-- Removing two consecutive wens lowers the weight of the wens. -/
theorem wenWeight_dropWens_lt :
    ∀ w : List Mark, [Mark.wen, Mark.wen] <:+: w → wenWeight (dropWens w) < wenWeight w
  | [], h => by simp at h
  | [_], h => by
    have := h.length_le
    simp at this
  | a :: b :: t, h => by
    unfold dropWens
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      simp only [wenWeight, if_true]
      omega
    · have h2 : [Mark.wen, Mark.wen] <:+: b :: t := by
        rcases List.infix_cons_iff.1 h with h3 | h3
        · obtain ⟨rfl, rfl⟩ : Mark.wen = a ∧ Mark.wen = b := by simpa using h3
          exact absurd ⟨rfl, rfl⟩ h'
        · exact h3
      have ih := wenWeight_dropWens_lt (b :: t) h2
      have hl := length_dropWens_le (b :: t)
      simp only [wenWeight, List.length_cons] at ih hl ⊢
      split_ifs at ih ⊢ <;> omega

/-- Removing two consecutive wens keeps the passages of a word. -/
theorem filter_dropWens : ∀ w : List Mark,
    (dropWens w).filter (fun x => x ≠ Mark.wen) = w.filter (fun x => x ≠ Mark.wen)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [List.filter_cons, filter_dropWens (b :: t), List.filter_cons (xs := b :: t)]

/-- A word with an even number of wens in which no wen is followed by a mark has no wen. -/
theorem wen_notMem_of_even : ∀ w : List Mark, wenCount w % 2 = 0 →
    (∀ x, ¬ [Mark.wen, x] <:+: w) → Mark.wen ∉ w
  | [], _, _ => by simp
  | a :: t, he, ht => by
    by_cases ha : a = Mark.wen
    · subst ha
      cases t with
      | nil => simp [wenCount] at he
      | cons b t => exact absurd (List.infix_cons_iff.2 (Or.inl (by simp))) (ht b)
    · have he' : wenCount t % 2 = 0 := by
        simpa [wenCount, List.count_cons, ha] using he
      have := wen_notMem_of_even t he' fun x hx => ht x (List.infix_cons_iff.2 (Or.inr hx))
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => ha h.symm, this⟩

/-! ### The signs of the crossings after the wens are cancelled -/

/-- The number of wens that precede the tail of the chord `c` in a list of marks; all wens
are counted when the tail is not in the list. -/
def wensBefore (c : ℕ) (l : List Mark) : ℕ :=
  wenCount (l.takeWhile fun x => x ≠ Mark.over c)

/-- The number of wens before the tail of `c` in a list with a first mark. -/
theorem wensBefore_cons (c : ℕ) (a : Mark) (t : List Mark) :
    wensBefore c (a :: t) =
      if a = Mark.over c then 0 else (if a = Mark.wen then 1 else 0) + wensBefore c t := by
  unfold wensBefore
  by_cases h : a = Mark.over c
  · simp [h, wenCount]
  · by_cases h' : a = Mark.wen
    · simp [h', wenCount, Ne.symm (over_ne_wen c)]
      omega
    · simp [h, h', wenCount]

/-- The number of wens before the tail of `c` in two lists put together. -/
theorem wensBefore_append (c : ℕ) (w rest : List Mark) :
    wensBefore c (w ++ rest) =
      if Mark.over c ∈ w then wensBefore c w else wenCount w + wensBefore c rest := by
  induction w with
  | nil => simp [wenCount, wensBefore]
  | cons a t ih =>
    rw [List.cons_append, wensBefore_cons, wensBefore_cons, ih]
    by_cases h : a = Mark.over c
    · simp [h]
    · have hm : Mark.over c ∈ a :: t ↔ Mark.over c ∈ t := by
        simp [List.mem_cons, Ne.symm h]
      simp only [h, if_false, hm]
      by_cases h' : a = Mark.wen
      · split_ifs
        · rfl
        · simp only [wenCount, h', List.count_cons_self]
          omega
      · split_ifs
        · rfl
        · simp only [wenCount, List.count_cons_of_ne h', Nat.zero_add]

/-- Exchanging a wen with a following passage that is not the tail of `c` keeps the number of
wens before the tail of `c`. -/
theorem wensBefore_swapAdj {c : ℕ} {z : Mark} (hz : z ≠ Mark.wen) (hzc : z ≠ Mark.over c) :
    ∀ w : List Mark, wensBefore c (swapAdj Mark.wen z w) = wensBefore c w
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold swapAdj
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [wensBefore_cons, hz, hzc, Ne.symm (over_ne_wen c), if_false, if_true]
      omega
    · rw [wensBefore_cons, wensBefore_cons (a := a), wensBefore_swapAdj hz hzc (b :: t)]

/-- Moving a wen past the tail of `c`, which follows it, lowers by one the number of wens
before the tail of `c`. -/
theorem wensBefore_swapAdj_over {c : ℕ} : ∀ w : List Mark, w.count (Mark.over c) ≤ 1 →
    [Mark.wen, Mark.over c] <:+: w →
    wensBefore c (swapAdj Mark.wen (Mark.over c) w) + 1 = wensBefore c w
  | [], _, h => by simp at h
  | [_], _, h => by
    have := h.length_le
    simp at this
  | a :: b :: t, hc, h => by
    unfold swapAdj
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      simp [wensBefore_cons, Ne.symm (over_ne_wen c)]
    · have h2 : [Mark.wen, Mark.over c] <:+: b :: t := by
        rcases List.infix_cons_iff.1 h with h3 | h3
        · obtain ⟨rfl, rfl⟩ : Mark.wen = a ∧ Mark.over c = b := by simpa using h3
          exact absurd ⟨rfl, rfl⟩ h'
        · exact h3
      have hmem : Mark.over c ∈ b :: t := h2.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha : a ≠ Mark.over c := by
        rintro rfl
        have := List.count_pos_iff.2 hmem
        rw [List.count_cons_self] at hc
        omega
      have hc' : (b :: t).count (Mark.over c) ≤ 1 := by
        rwa [List.count_cons_of_ne ha] at hc
      have ih := wensBefore_swapAdj_over (b :: t) hc' h2
      rw [wensBefore_cons, wensBefore_cons (a := a)]
      simp only [ha, if_false]
      omega

/-- Removing two consecutive wens keeps, modulo two, the number of wens before the tail of
`c`. -/
theorem wensBefore_dropWens (c : ℕ) :
    ∀ w : List Mark, wensBefore c (dropWens w) % 2 = wensBefore c w % 2
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [wensBefore_cons, Ne.symm (over_ne_wen c), if_false, if_true]
      omega
    · have ih := wensBefore_dropWens c (b :: t)
      rw [wensBefore_cons, wensBefore_cons (a := a)]
      split_ifs <;> omega

/-- A map of words that keeps the tail of `c` in each word and, modulo two, the numbers of
wens of each word and of wens before the tail of `c` in each word, keeps modulo two the number
of wens before the tail of `c` in the list of all marks. -/
theorem wensBefore_flatten_map {c : ℕ} {g : List Mark → List Mark}
    (hmem : ∀ w, Mark.over c ∈ g w ↔ Mark.over c ∈ w)
    (hcount : ∀ w, wenCount (g w) % 2 = wenCount w % 2)
    (hbefore : ∀ w, wensBefore c (g w) % 2 = wensBefore c w % 2) :
    ∀ L : List (List Mark), wensBefore c (L.map g).flatten % 2 = wensBefore c L.flatten % 2
  | [] => rfl
  | w :: L => by
    have ih := wensBefore_flatten_map hmem hcount hbefore L
    have h1 := hcount w
    have h2 := hbefore w
    simp only [List.map_cons, List.flatten_cons, wensBefore_append, hmem]
    split_ifs <;> omega

/-- Moving a wen past the tail of `c`, which follows it in one of the words and occurs once
among all marks, changes the parity of the number of wens before the tail of `c` in the list
of all marks. -/
theorem wensBefore_flatten_swapAdj_over {c : ℕ} :
    ∀ L : List (List Mark), L.flatten.count (Mark.over c) = 1 →
      (∃ w ∈ L, [Mark.wen, Mark.over c] <:+: w) →
      (wensBefore c (L.map (swapAdj Mark.wen (Mark.over c))).flatten + 1) % 2 =
        wensBefore c L.flatten % 2
  | [], h, _ => by simp at h
  | w :: L, hc, ⟨w₀, hw₀, hinf⟩ => by
    have hmem : ∀ u, Mark.over c ∈ swapAdj Mark.wen (Mark.over c) u ↔ Mark.over c ∈ u :=
      fun u => (swapAdj_perm _ _ u).mem_iff
    have hmem₀ : Mark.over c ∈ w₀ := hinf.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.flatten_cons, List.count_append] at hc
    simp only [List.map_cons, List.flatten_cons, wensBefore_append, hmem]
    by_cases hw : Mark.over c ∈ w
    · have hL : L.flatten.count (Mark.over c) = 0 := by
        have := List.count_pos_iff.2 hw
        omega
      have hw₀' : w₀ = w := by
        rcases List.mem_cons.1 hw₀ with h | h
        · exact h
        · exact absurd (List.mem_flatten.2 ⟨w₀, h, hmem₀⟩) (List.count_eq_zero.1 hL)
      subst hw₀'
      rw [if_pos hw, if_pos hw, wensBefore_swapAdj_over w₀ (by omega) hinf]
    · have hw₀' : w₀ ∈ L := by
        rcases List.mem_cons.1 hw₀ with h | h
        · exact absurd (h ▸ hmem₀) hw
        · exact h
      have hL : L.flatten.count (Mark.over c) = 1 := by
        rw [List.count_eq_zero.2 hw] at hc
        omega
      have ih := wensBefore_flatten_swapAdj_over L hL ⟨w₀, hw₀', hinf⟩
      rw [if_neg hw, if_neg hw, wenCount_swapAdj]
      omega

/-- Exchanging a wen with the mark that follows it keeps the passages of a word in order. -/
theorem filter_swapAdj_wen (z : Mark) : ∀ w : List Mark,
    (swapAdj Mark.wen z w).filter (fun x => x ≠ Mark.wen) = w.filter (fun x => x ≠ Mark.wen)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold swapAdj
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      by_cases hz : b = Mark.wen <;> simp [hz]
    · rw [List.filter_cons, filter_swapAdj_wen z (b :: t), List.filter_cons (xs := b :: t)]

/-- The entry of a list at a place within its length, with a default value. -/
theorem getD_eq_getElem_of_lt {α : Type} (l : List α) (a : α) {i : ℕ} (h : i < l.length) :
    l.getD i a = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The head of a chord is not the tail of a chord. -/
theorem under_ne_over (c c' : ℕ) : Mark.under c ≠ Mark.over c' :=
  fun h => Sum.inr_ne_inl (Sum.inl.inj h)

/-- Tails of different chords are different marks. -/
theorem over_inj {c c' : ℕ} : Mark.over c = Mark.over c' ↔ c = c' :=
  ⟨fun h => Sum.inl.inj (Sum.inl.inj h), fun h => by rw [h]⟩

/-- The wen relations between valid diagrams: FR, W², CW and TV. -/
def WenRel (a b : Diagram Bool) : Prop :=
  a.Valid ∧ b.Valid ∧ (MoveFR a b ∨ MoveW2 a b ∨ MoveCW a b ∨ MoveTV a b)

/-- A wen relation is a relation of w-tangled foams. -/
theorem WenRel.wRel {a b : Diagram Bool} (h : WenRel a b) : WRel a b :=
  Or.inr h

/-- The wen relations together with equality of diagrams on a skeleton, between valid
diagrams: the relations that are used to move wens around, none of which touches the crossings
otherwise. -/
def WenMoveRel (a b : Diagram Bool) : Prop :=
  WenRel a b ∨ (a.Valid ∧ b.Valid ∧ Diagram.Same a b)

/-- A move of wens is a relation of w-tangled foams. -/
theorem WenMoveRel.wRel {a b : Diagram Bool} (h : WenMoveRel a b) : WRel a b :=
  h.elim (fun h => h.wRel) fun h => Or.inl ⟨h.1, h.2.1, Or.inl h.2.2⟩

namespace Diagram

variable {σ : Type}

/-- The weight of the wens of a diagram: the sum of the weights of the wens of its words. -/
def wenWeight (d : Diagram σ) : ℕ :=
  (d.words.map WFoamB.wenWeight).sum

/-- The words of `d.mapWords f` are the images of the words of `d`. -/
theorem words_mapWords (f : List Mark → List Mark) (d : Diagram σ) :
    (d.mapWords f).words = d.words.map f := by
  simp [mapWords, words, setStrands, setLoops, mk, strands, loops, ends, vertices, caps, chords,
    List.map_map, Function.comp_def]

/-- A map of the words that keeps the passages of every word, up to their order, keeps a
diagram valid. -/
theorem Valid.mapWords {f : List Mark → List Mark}
    (hf : ∀ w, ((f w).filter fun x => x ≠ Mark.wen).Perm (w.filter fun x => x ≠ Mark.wen))
    {d : Diagram σ} (hd : d.Valid) : (d.mapWords f).Valid := by
  refine ⟨?_, ?_⟩
  · have h1 : (d.mapWords f).strandEnds = d.strandEnds := by
      simp [Diagram.mapWords, strandEnds, setStrands, setLoops, mk, strands, ends, vertices, caps,
        loops, chords, List.flatMap_map]
    have h2 : (d.mapWords f).skeletonEnds = d.skeletonEnds := rfl
    rw [h1, h2]
    exact hd.1
  · have hm : ((d.mapWords f).marks.filter fun x => x ≠ Mark.wen).Perm
        (d.marks.filter fun x => x ≠ Mark.wen) := by
      unfold marks
      rw [words_mapWords]
      induction d.words with
      | nil => simp
      | cons w L ih =>
        simp only [List.map_cons, List.flatten_cons, List.filter_append]
        exact (hf w).append ih
    have hc : (d.mapWords f).chords = d.chords := rfl
    rw [hc]
    exact hm.trans hd.2

/-- Changing the attribute of a chord keeps a diagram valid. -/
theorem Valid.modifyChord (g : σ → σ) (c : ℕ) {d : Diagram σ} (hd : d.Valid) :
    (d.modifyChord g c).Valid := by
  refine ⟨hd.1, ?_⟩
  have hl : (d.modifyChord g c).chords.length = d.chords.length := by
    simp [Diagram.modifyChord, setChords, chords, mk]
  have hm : (d.modifyChord g c).marks = d.marks := rfl
  rw [hm, hl]
  exact hd.2

/-- The weight of the wens of `d.mapWords f` is smaller than that of `d` when `f` raises the
weight of no word and lowers that of some word of `d`. -/
theorem wenWeight_mapWords_lt {f : List Mark → List Mark}
    (hf : ∀ w, WFoamB.wenWeight (f w) ≤ WFoamB.wenWeight w) {d : Diagram σ} {w : List Mark}
    (hw : w ∈ d.words) (hlt : WFoamB.wenWeight (f w) < WFoamB.wenWeight w) :
    (d.mapWords f).wenWeight < d.wenWeight := by
  unfold wenWeight
  rw [words_mapWords, List.map_map]
  exact List.sum_lt_sum _ _ (fun w _ => hf w) ⟨w, hw, hlt⟩

/-- The marks of `d.mapWords f` are those of the images of the words of `d`. -/
theorem marks_mapWords (f : List Mark → List Mark) (d : Diagram σ) :
    (d.mapWords f).marks = (d.words.map f).flatten := by
  unfold marks
  rw [words_mapWords]

/-- Two maps of words, one after the other. -/
theorem mapWords_mapWords (f g : List Mark → List Mark) (d : Diagram σ) :
    (d.mapWords f).mapWords g = d.mapWords (g ∘ f) := by
  simp [mapWords, setStrands, setLoops, List.map_map, Function.comp_def]

/-- In a valid diagram the tail of every chord occurs once among the marks. -/
theorem Valid.count_over {d : Diagram σ} (hd : d.Valid) {c : ℕ} (hc : c < d.chords.length) :
    d.marks.count (Mark.over c) = 1 := by
  have h1 : (d.marks.filter fun x => x ≠ Mark.wen).count (Mark.over c) =
      d.marks.count (Mark.over c) := List.count_filter (by simp [over_ne_wen])
  rw [← h1, hd.2.count_eq]
  exact List.count_eq_one_of_mem (nodup_flatMap_passages List.nodup_range)
    (mem_flatMap_over.2 (List.mem_range.2 hc))

/-- The effective signs of the crossings of a diagram: the sign of the crossing `c`, changed
when an odd number of wens precede its over passage in the list of all marks. -/
def effSigns (d : Diagram Bool) : List Bool :=
  (List.range d.chords.length).map fun c => (sgn d c != decide (wensBefore c d.marks % 2 = 1))

/-- The diagram without its wens, with the effective signs of its crossings. -/
def strip (d : Diagram Bool) : Diagram Bool :=
  (d.mapWords fun w => w.filter fun x => x ≠ Mark.wen).setChords d.effSigns

/-- A map of words that keeps the passages of every word in order and, modulo two, the number
of wens of every word and the number of wens before the tail of every chord, does not change
the diagram without its wens. -/
theorem strip_mapWords {g : List Mark → List Mark}
    (hfilter : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (hcount : ∀ w, wenCount (g w) % 2 = wenCount w % 2)
    (hbefore : ∀ c w, wensBefore c (g w) % 2 = wensBefore c w % 2) (d : Diagram Bool) :
    (d.mapWords g).strip = d.strip := by
  have hmem : ∀ c w, Mark.over c ∈ g w ↔ Mark.over c ∈ w := by
    intro c w
    have h1 : ∀ u : List Mark, Mark.over c ∈ u.filter (fun x => x ≠ Mark.wen) ↔
        Mark.over c ∈ u := fun u => by simp [over_ne_wen]
    rw [← h1 (g w), hfilter, h1]
  have e1 : (d.mapWords g).mapWords (fun w => w.filter fun x => x ≠ Mark.wen) =
      d.mapWords (fun w => w.filter fun x => x ≠ Mark.wen) := by
    rw [mapWords_mapWords]
    congr 1
    funext w
    exact hfilter w
  have e2 : (d.mapWords g).effSigns = d.effSigns := by
    unfold effSigns
    have hc : (d.mapWords g).chords = d.chords := rfl
    rw [hc]
    refine List.map_congr_left fun c _ => ?_
    have hs : sgn (d.mapWords g) c = sgn d c := rfl
    rw [hs, marks_mapWords]
    have := wensBefore_flatten_map (hmem c) hcount (hbefore c) d.words
    change _ = (sgn d c != decide (wensBefore c d.words.flatten % 2 = 1))
    rw [this]
  unfold strip
  rw [e1, e2]

/-- Moving a wen past the over passage of a crossing, with the change of sign of the crossing,
does not change the diagram without its wens. -/
theorem strip_swapAdj_over {d : Diagram Bool} (hd : d.Valid) {c₀ : ℕ} (hc₀ : c₀ < d.chords.length)
    {w₀ : List Mark} (hw₀ : w₀ ∈ d.words) (hinf : [Mark.wen, Mark.over c₀] <:+: w₀) :
    ((d.mapWords (swapAdj Mark.wen (Mark.over c₀))).modifyChord not c₀).strip = d.strip := by
  have e1 : (d.mapWords (swapAdj Mark.wen (Mark.over c₀))).mapWords
      (fun w => w.filter fun x => x ≠ Mark.wen) =
      d.mapWords (fun w => w.filter fun x => x ≠ Mark.wen) := by
    rw [mapWords_mapWords]
    congr 1
    funext w
    exact filter_swapAdj_wen _ w
  have e2 : ((d.mapWords (swapAdj Mark.wen (Mark.over c₀))).modifyChord not c₀).effSigns =
      d.effSigns := by
    unfold effSigns
    have hl : ((d.mapWords (swapAdj Mark.wen (Mark.over c₀))).modifyChord not c₀).chords.length =
        d.chords.length := by
      change (d.chords.modify c₀ not).length = _
      rw [List.length_modify]
    rw [hl]
    refine List.map_congr_left fun c hc => ?_
    have hc' : c < d.chords.length := List.mem_range.1 hc
    have hm : ((d.mapWords (swapAdj Mark.wen (Mark.over c₀))).modifyChord not c₀).marks =
        (d.words.map (swapAdj Mark.wen (Mark.over c₀))).flatten := marks_mapWords _ d
    have hs : sgn ((d.mapWords (swapAdj Mark.wen (Mark.over c₀))).modifyChord not c₀) c =
        if c₀ = c then !sgn d c else sgn d c := by
      change (d.chords.modify c₀ not).getD c true = if c₀ = c then !d.chords.getD c true
        else d.chords.getD c true
      rw [getD_eq_getElem_of_lt _ _ (by rwa [List.length_modify]), List.getElem_modify,
        getD_eq_getElem_of_lt _ _ hc']
    rw [hs, hm]
    change _ = (sgn d c != decide (wensBefore c d.words.flatten % 2 = 1))
    by_cases hcc : c₀ = c
    · subst hcc
      have := wensBefore_flatten_swapAdj_over d.words (hd.count_over hc₀) ⟨w₀, hw₀, hinf⟩
      rw [if_pos rfl]
      rcases Nat.mod_two_eq_zero_or_one (wensBefore c₀ d.words.flatten) with h0 | h0 <;>
        rcases Nat.mod_two_eq_zero_or_one (wensBefore c₀ (d.words.map
          (swapAdj Mark.wen (Mark.over c₀))).flatten) with h1 | h1 <;>
        cases sgn d c₀ <;> simp [h0, h1] <;> omega
    · have := wensBefore_flatten_map (c := c) (g := swapAdj Mark.wen (Mark.over c₀))
        (fun u => (swapAdj_perm _ _ u).mem_iff) (fun u => by rw [wenCount_swapAdj])
        (fun u => by rw [wensBefore_swapAdj (over_ne_wen c₀) (fun h => hcc (over_inj.1 h))])
        d.words
      rw [if_neg hcc, this]
  unfold strip
  change ((d.mapWords (swapAdj Mark.wen (Mark.over c₀))).mapWords
      (fun w => w.filter fun x => x ≠ Mark.wen)).setChords _ = _
  rw [e1, e2]

/-- A diagram without wens is the diagram without its wens. -/
theorem strip_of_wenFree {d : Diagram Bool} (h : Mark.wen ∉ d.marks) : d.strip = d := by
  have hw : ∀ w ∈ d.words, (w.filter fun x => x ≠ Mark.wen) = w := by
    intro w hw
    refine List.filter_eq_self.2 fun x hx => ?_
    have : x ≠ Mark.wen := fun hx' => h (List.mem_flatten.2 ⟨w, hw, hx' ▸ hx⟩)
    simpa using this
  have e1 : d.mapWords (fun w => w.filter fun x => x ≠ Mark.wen) = d := by
    have hs : (d.strands.map fun s => (s.1, (s.2.1.filter fun x => x ≠ Mark.wen), s.2.2)) =
        d.strands := by
      conv_rhs => rw [← List.map_id d.strands]
      refine List.map_congr_left fun s hs => ?_
      rw [hw s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
      rfl
    have hl : (d.loops.map fun w => w.filter fun x => x ≠ Mark.wen) = d.loops := by
      conv_rhs => rw [← List.map_id d.loops]
      exact List.map_congr_left fun w hw' => hw w (List.mem_append_right _ hw')
    unfold mapWords setStrands setLoops
    simp only [strands_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
    rw [hs, hl]
    exact mk_eta d
  have e2 : d.effSigns = d.chords := by
    refine List.ext_getElem (by simp [effSigns]) fun c h1 h2 => ?_
    have hb : wensBefore c d.marks = 0 :=
      List.count_eq_zero.2 fun hm => h ((List.takeWhile_sublist _).subset hm)
    simp [effSigns, hb, sgn, List.getElem?_eq_getElem h2]
  unfold strip
  rw [e1, e2]
  unfold setChords
  exact mk_eta d

/-- The diagram without its wens has no wens. -/
theorem wen_notMem_marks_strip (d : Diagram Bool) : Mark.wen ∉ d.strip.marks := by
  intro h
  change Mark.wen ∈ (d.mapWords fun w => w.filter fun x => x ≠ Mark.wen).marks at h
  rw [marks_mapWords] at h
  obtain ⟨w, hw, hmem⟩ := List.mem_flatten.1 h
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw
  simp at hmem

/-- A valid diagram in which a wen is followed by a mark is related, by a flip relation or by
W², to a valid diagram whose wens have a smaller weight, whose words have the same numbers
of wens modulo two, and which is the same diagram when the wens are left out. -/
theorem exists_wenRel_strip {d : Diagram Bool} (hd : d.Valid) {w : List Mark}
    (hw : w ∈ d.words) {x : Mark} (hx : [Mark.wen, x] <:+: w) :
    ∃ d', WenRel d d' ∧ d'.wenWeight < d.wenWeight ∧ d'.strip = d.strip ∧
      d'.words.map (fun u => wenCount u % 2) = d.words.map (fun u => wenCount u % 2) := by
  have hxm : x ∈ d.marks :=
    List.mem_flatten.2 ⟨w, hw, hx.subset (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have even : ∀ {f : List Mark → List Mark}, (∀ u, wenCount (f u) % 2 = wenCount u % 2) →
      (d.mapWords f).words.map (fun u => wenCount u % 2) =
        d.words.map fun u => wenCount u % 2 := by
    intro f hf
    rw [words_mapWords, List.map_map]
    exact List.map_congr_left fun u _ => hf u
  rcases x with (c | c) | u
  · -- a wen before an over passage
    have hlt : c < d.chords.length := hd.chord_lt (x := Mark.over c) hxm rfl
    have hv : ((d.mapWords (swapAdj Mark.wen (Mark.over c))).modifyChord not c).Valid :=
      (hd.mapWords fun u => (swapAdj_perm _ _ u).filter _).modifyChord not c
    refine ⟨_, ⟨hd, hv, Or.inl ⟨c, List.mem_range.2 hlt, Or.inr ⟨⟨w, hw, hx⟩, rfl⟩⟩⟩, ?_,
      strip_swapAdj_over hd hlt hw hx, ?_⟩
    · exact wenWeight_mapWords_lt (wenWeight_swapAdj_le (over_ne_wen c)) hw
        (wenWeight_swapAdj_lt (over_ne_wen c) w hx)
    · exact even fun u => by rw [wenCount_swapAdj]
  · -- a wen before an under passage
    have hc : c ∈ crossings d := List.mem_range.2 (hd.chord_lt (x := Mark.under c) hxm rfl)
    have hv : (d.mapWords (swapAdj Mark.wen (Mark.under c))).Valid :=
      hd.mapWords fun u => (swapAdj_perm _ _ u).filter _
    refine ⟨_, ⟨hd, hv, Or.inl ⟨c, hc, Or.inl rfl⟩⟩, ?_, ?_, ?_⟩
    · exact wenWeight_mapWords_lt (wenWeight_swapAdj_le (under_ne_wen c)) hw
        (wenWeight_swapAdj_lt (under_ne_wen c) w hx)
    · exact strip_mapWords (filter_swapAdj_wen _) (fun u => by rw [wenCount_swapAdj])
        (fun c' u => by rw [wensBefore_swapAdj (under_ne_wen c) (under_ne_over c c')]) d
    · exact even fun u => by rw [wenCount_swapAdj]
  · -- two consecutive wens
    have hv : (d.mapWords dropWens).Valid :=
      hd.mapWords fun u => by rw [filter_dropWens]
    refine ⟨_, ⟨hd, hv, Or.inr (Or.inl rfl)⟩, ?_, ?_, ?_⟩
    · exact wenWeight_mapWords_lt wenWeight_dropWens_le hw (wenWeight_dropWens_lt w hx)
    · exact strip_mapWords filter_dropWens wenCount_dropWens wensBefore_dropWens d
    · exact even wenCount_dropWens

/-- A valid diagram with an even number of wens on every edge and closed component is turned,
by flip relations and the relation W², into the diagram without its wens, in which the sign
of a crossing is changed when an odd number of wens preceded its over passage. -/
theorem reflTransGen_strip : ∀ (n : ℕ) {d : Diagram Bool}, d.wenWeight ≤ n → d.Valid →
    (∀ u ∈ d.words, wenCount u % 2 = 0) → Relation.ReflTransGen WenRel d d.strip := by
  intro n
  induction n with
  | zero =>
    intro d hn hd he
    by_cases h : ∃ w ∈ d.words, ∃ x, [Mark.wen, x] <:+: w
    · obtain ⟨w, hw, x, hx⟩ := h
      obtain ⟨d', -, hlt, -⟩ := exists_wenRel_strip hd hw hx
      omega
    · have hm : Mark.wen ∉ d.marks := fun hm => by
        obtain ⟨w, hw, hmw⟩ := List.mem_flatten.1 hm
        exact wen_notMem_of_even w (he w hw) (fun x hx => h ⟨w, hw, x, hx⟩) hmw
      rw [strip_of_wenFree hm]
  | succ n ih =>
    intro d hn hd he
    by_cases h : ∃ w ∈ d.words, ∃ x, [Mark.wen, x] <:+: w
    · obtain ⟨w, hw, x, hx⟩ := h
      obtain ⟨d', hr, hlt, hs, he'⟩ := exists_wenRel_strip hd hw hx
      have := ih (by omega) hr.2.1 fun u hu => by
        obtain ⟨u', hu', e⟩ := List.mem_map.1
          (he' ▸ List.mem_map_of_mem (f := fun u => wenCount u % 2) hu)
        exact e.symm.trans (he u' hu')
      rw [hs] at this
      exact Relation.ReflTransGen.head hr this
    · have hm : Mark.wen ∉ d.marks := fun hm => by
        obtain ⟨w, hw, hmw⟩ := List.mem_flatten.1 hm
        exact wen_notMem_of_even w (he w hw) (fun x hx => h ⟨w, hw, x, hx⟩) hmw
      rw [strip_of_wenFree hm]

/-! ### Twisting vertices and caps -/

/-- Put a wen next to every end `ε` of an edge for which `p ε` holds. -/
def twistEnds (p : End → Bool) (d : Diagram σ) : Diagram σ :=
  d.setStrands (d.strands.map fun s =>
    (s.1, (if p s.1 then [Mark.wen] else []) ++ s.2.1 ++ (if p s.2.2 then [Mark.wen] else []),
      s.2.2))

/-- The types of the vertices after a twist along `p`: the vertex `v` changes its type when
`p` holds at its stem. -/
def twistTypes (p : End → Bool) (vs : List Bool) : List Bool :=
  vs.zipIdx.map fun a => a.1 != p (End.leg a.2 0)

/-- The diagram twisted along `p`: a wen is put next to every end of an edge at which `p`
holds, and the vertices at whose stems `p` holds change their types. -/
def twist (p : End → Bool) (d : Diagram σ) : Diagram σ :=
  (twistEnds p d).setVertices (twistTypes p d.vertices)

/-- A twist keeps the number of vertices. -/
theorem length_twistTypes (p : End → Bool) (vs : List Bool) :
    (twistTypes p vs).length = vs.length := by
  simp [twistTypes]

/-- After a twist along `p`, the vertex `i` has changed its type exactly when `p` holds at
its stem. -/
theorem getElem_twistTypes (p : End → Bool) (vs : List Bool) {i : ℕ} (hi : i < vs.length) :
    (twistTypes p vs)[i]'(by rwa [length_twistTypes]) = (vs[i] != p (End.leg i 0)) := by
  simp [twistTypes]

/-- Twisting nowhere changes nothing. -/
theorem twist_false (d : Diagram σ) : twist (fun _ => false) d = d := by
  have h1 : twistEnds (fun _ => false) d = d := by
    unfold twistEnds setStrands
    simp
  have h2 : twistTypes (fun _ => false) d.vertices = d.vertices := by
    refine List.ext_getElem (length_twistTypes _ _) fun i h1 h2 => ?_
    rw [getElem_twistTypes _ _ h2]
    simp
  unfold twist
  rw [h1, h2]
  unfold setVertices
  simp

/-- The twist along `p` depends only on the values of `p` at the ends of the skeleton. -/
theorem twist_congr {p q : End → Bool} {d : Diagram σ} (hd : d.Valid)
    (h : ∀ ε ∈ d.skeletonEnds, p ε = q ε) : twist p d = twist q d := by
  have hmem : ∀ s ∈ d.strands, s.1 ∈ d.skeletonEnds ∧ s.2.2 ∈ d.skeletonEnds := by
    intro s hs
    constructor
    · exact hd.1.subset (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩)
    · exact hd.1.subset (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have h1 : twistEnds p d = twistEnds q d := by
    unfold twistEnds
    congr 1
    refine List.map_congr_left fun s hs => ?_
    rw [h _ (hmem s hs).1, h _ (hmem s hs).2]
  have h2 : twistTypes p d.vertices = twistTypes q d.vertices := by
    refine List.ext_getElem (by rw [length_twistTypes, length_twistTypes]) fun i h1 h2 => ?_
    rw [length_twistTypes] at h1
    rw [getElem_twistTypes _ _ h1, getElem_twistTypes _ _ h1, h]
    unfold skeletonEnds
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨i, List.mem_range.2 h1, List.mem_cons_self⟩))
  unfold twist
  rw [h1, h2]

/-- Removing the wen next to an end at which `p` holds from the diagram with wens along `p`
gives the diagram with wens along `p` changed at this end. -/
theorem dropAt_twistEnds {p : End → Bool} {ε : End} (hp : p ε = true) {d : Diagram σ}
    (hne : ∀ s ∈ d.strands, s.1 ≠ s.2.2) :
    dropAt ε (twistEnds p d) = twistEnds (Function.update p ε false) d := by
  unfold dropAt twistEnds setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply, Function.update_apply]
  by_cases h1 : s.1 = ε
  · have h2 : s.2.2 ≠ ε := fun h2 => hne s hs (h1.trans h2.symm)
    simp [h1, h2, hp]
  · by_cases h2 : s.2.2 = ε
    · simp [h1, h2, hp]
    · simp [h1, h2]

/-- In the diagram with wens along `p`, a wen stands next to every end of an edge at which
`p` holds. -/
theorem nextTo_twistEnds {p : End → Bool} {ε : End} (hp : p ε = true) {d : Diagram σ}
    (hε : ε ∈ d.strandEnds) : NextTo Mark.wen ε (twistEnds p d) := by
  obtain ⟨s, hs, hmem⟩ := List.mem_flatMap.1 hε
  refine ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · left
    simp [hp]
  · right
    simp [hp]

/-- Putting wens next to ends of edges keeps a diagram valid. -/
theorem Valid.twist (p : End → Bool) {d : Diagram σ} (hd : d.Valid) : (twist p d).Valid := by
  refine (valid_setVertices _ _ (by rw [length_twistTypes]; rfl)).2 ⟨?_, ?_⟩
  · have h1 : (twistEnds p d).strandEnds = d.strandEnds := by
      simp [twistEnds, strandEnds, setStrands, List.flatMap_map]
    have h2 : (twistEnds p d).skeletonEnds = d.skeletonEnds := rfl
    rw [h1, h2]
    exact hd.1
  · have hm : ((twistEnds p d).marks.filter fun x => x ≠ Mark.wen) =
        d.marks.filter fun x => x ≠ Mark.wen := by
      simp only [marks, words, twistEnds, setStrands, strands_mk, loops_mk, List.map_map,
        List.flatten_append, List.filter_append, List.filter_flatten]
      congr 2
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply, List.filter_append]
      cases p s.1 <;> cases p s.2.2 <;> simp
    have hc : (twistEnds p d).chords = d.chords := rfl
    rw [hm, hc]
    exact hd.2


/-- The legs of the vertices of a diagram are ends of its skeleton. -/
theorem mem_skeletonEnds_leg {d : Diagram σ} {v : ℕ} (hv : v < d.vertices.length) (l : Leg) :
    End.leg v l ∈ d.skeletonEnds := by
  unfold skeletonEnds
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨v, List.mem_range.2 hv, ?_⟩))
  fin_cases l <;> simp

/-- The caps of a diagram are ends of its skeleton. -/
theorem mem_skeletonEnds_cap {d : Diagram σ} {k : ℕ} (hk : k < d.caps) :
    End.cap k ∈ d.skeletonEnds := by
  unfold skeletonEnds
  exact List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)

/-- The twisted vertex relation takes the diagram twisted along `p`, where `p` holds at the
three legs of the vertex `v`, to the diagram twisted along `p` made false at these legs. -/
theorem moveTV_twist {p : End → Bool} {d : Diagram Bool} (hd : d.Valid) {v : ℕ}
    (hv : v < d.vertices.length) (hp : ∀ l, p (End.leg v l) = true) :
    MoveTV (twist p d) (twist (Function.update (Function.update (Function.update p
      (End.leg v 0) false) (End.leg v 1) false) (End.leg v 2) false) d) := by
  have hne : ∀ s ∈ d.strands, s.1 ≠ s.2.2 := fun s hs =>
    ends_ne_of_nodup (HasSkeleton.nodup_strandEnds hd.1) hs
  have hmem : ∀ l, End.leg v l ∈ d.strandEnds := fun l =>
    hd.1.symm.subset (mem_skeletonEnds_leg hv l)
  have h01 : End.leg v 1 ≠ End.leg v 0 := by simp [leg_inj]
  have h02 : End.leg v 2 ≠ End.leg v 0 := by simp [leg_inj]
  have h12 : End.leg v 2 ≠ End.leg v 1 := by simp [leg_inj]
  have hp1 : Function.update p (End.leg v 0) false (End.leg v 1) = true := by
    rw [Function.update_of_ne h01]
    exact hp 1
  have hp2 : Function.update (Function.update p (End.leg v 0) false) (End.leg v 1) false
      (End.leg v 2) = true := by
    rw [Function.update_of_ne h12, Function.update_of_ne h02]
    exact hp 2
  have e0 := dropAt_twistEnds (hp 0) hne
  have e1 := dropAt_twistEnds hp1 hne
  have e2 := dropAt_twistEnds hp2 hne
  refine ⟨v, List.mem_range.2 (by
    change v < (twistTypes p d.vertices).length
    rwa [length_twistTypes]), nextTo_twistEnds (hp 0) (hmem 0), ?_, ?_, ?_⟩
  · change NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) (twistEnds p d))
    rw [e0]
    exact nextTo_twistEnds hp1 (hmem 1)
  · change NextTo Mark.wen (End.leg v 2)
      (dropAt (End.leg v 1) (dropAt (End.leg v 0) (twistEnds p d)))
    rw [e0, e1]
    exact nextTo_twistEnds hp2 (hmem 2)
  · change _ = (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0)
      (twistEnds p d)))).setVertices ((twistTypes p d.vertices).modify v not)
    rw [e0, e1, e2]
    unfold twist
    congr 1
    refine List.ext_getElem (by simp [length_twistTypes]) fun i h1 h2 => ?_
    rw [length_twistTypes] at h1
    rw [getElem_twistTypes _ _ h1, List.getElem_modify, getElem_twistTypes _ _ h1]
    by_cases hi : v = i
    · subst hi
      rw [Function.update_of_ne h02.symm, Function.update_of_ne h01.symm,
        Function.update_self, if_pos rfl, hp 0]
      cases d.vertices[v] <;> rfl
    · have hl : ∀ l, End.leg i 0 ≠ End.leg v l := fun l h => hi (leg_inj.1 h).1.symm
      rw [Function.update_of_ne (hl 2), Function.update_of_ne (hl 1),
        Function.update_of_ne (hl 0), if_neg hi]

/-- The relation CW takes the diagram twisted along `p`, where `p` holds at the cap `k`, to
the diagram twisted along `p` made false at this cap. -/
theorem moveCW_twist {p : End → Bool} {d : Diagram Bool} (hd : d.Valid) {k : ℕ}
    (hk : k < d.caps) (hp : p (End.cap k) = true) :
    MoveCW (twist p d) (twist (Function.update p (End.cap k) false) d) := by
  have hne : ∀ s ∈ d.strands, s.1 ≠ s.2.2 := fun s hs =>
    ends_ne_of_nodup (HasSkeleton.nodup_strandEnds hd.1) hs
  have hmem : End.cap k ∈ d.strandEnds := hd.1.symm.subset (mem_skeletonEnds_cap hk)
  refine ⟨k, List.mem_range.2 hk, nextTo_twistEnds hp hmem, ?_⟩
  have ht : twistTypes (Function.update p (End.cap k) false) d.vertices =
      twistTypes p d.vertices := by
    refine List.ext_getElem (by simp [length_twistTypes]) fun i h1 h2 => ?_
    rw [length_twistTypes] at h1
    rw [getElem_twistTypes _ _ h1, getElem_twistTypes _ _ h1,
      Function.update_of_ne (leg_ne_cap _ _ _)]
  change _ = (dropAt (End.cap k) (twistEnds p d)).setVertices (twistTypes p d.vertices)
  rw [dropAt_twistEnds hp hne]
  unfold twist
  rw [ht]


/-- An end of a skeleton is a tangle end, a leg of a vertex or a cap. -/
theorem _root_.WFoamB.End.cases' {C : End → Prop} (tangle : ∀ i, C (End.tangle i))
    (leg : ∀ v l, C (End.leg v l)) (cap : ∀ k, C (End.cap k)) (ε : End) : C ε :=
  match ε with
  | Sum.inl i => tangle i
  | Sum.inr (Sum.inl (v, l)) => leg v l
  | Sum.inr (Sum.inr k) => cap k

/-- A tangle end is not a leg of a vertex. -/
theorem tangle_ne_leg (i v : ℕ) (l : Leg) : End.tangle i ≠ End.leg v l :=
  Sum.inl_ne_inr

/-- A tangle end is not a cap. -/
theorem tangle_ne_cap (i k : ℕ) : End.tangle i ≠ End.cap k :=
  Sum.inl_ne_inr

/-- Caps with different numbers are different ends. -/
theorem cap_inj {j k : ℕ} : End.cap j = End.cap k ↔ j = k :=
  ⟨fun h => Sum.inr.inj (Sum.inr.inj h), fun h => by rw [h]⟩

/-- The function on the ends of a skeleton that has the value `t` at the tangle ends and holds
at the legs of the vertices listed in `V` and at the caps listed in `K`. -/
def potOf (t : Bool) (V K : List ℕ) : End → Bool
  | End.tangle _ => t
  | End.leg v _ => decide (v ∈ V)
  | End.cap k => decide (k ∈ K)

/-- The function `potOf t V K` has the value `t` at the tangle ends. -/
theorem potOf_tangle (t : Bool) (V K : List ℕ) (i : ℕ) : potOf t V K (End.tangle i) = t := rfl

/-- The function `potOf t V K` holds at the legs of the vertices listed in `V`. -/
theorem potOf_leg (t : Bool) (V K : List ℕ) (v : ℕ) (l : Leg) :
    potOf t V K (End.leg v l) = decide (v ∈ V) :=
  rfl

/-- The function `potOf t V K` holds at the caps listed in `K`. -/
theorem potOf_cap (t : Bool) (V K : List ℕ) (k : ℕ) :
    potOf t V K (End.cap k) = decide (k ∈ K) :=
  rfl

/-- The relations CW take the diagram twisted at the caps listed in `K`, and at the tangle
ends if `t` holds, to the diagram twisted at no cap. -/
theorem reflTransGen_twist_caps {d : Diagram Bool} (hd : d.Valid) (t : Bool) :
    ∀ K : List ℕ, K.Nodup → (∀ k ∈ K, k < d.caps) →
      Relation.ReflTransGen WenRel (twist (potOf t [] K) d) (twist (potOf t [] []) d)
  | [], _, _ => Relation.ReflTransGen.refl
  | k :: K, hK, hlt => by
    have hk : k ∉ K := (List.nodup_cons.1 hK).1
    have h : Function.update (potOf t [] (k :: K)) (End.cap k) false = potOf t [] K := by
      funext ε
      induction ε using End.cases' with
      | tangle i => rw [Function.update_of_ne (tangle_ne_cap _ _), potOf_tangle, potOf_tangle]
      | leg v l => rw [Function.update_of_ne (leg_ne_cap _ _ _), potOf_leg, potOf_leg]
      | cap j =>
        by_cases hj : j = k
        · subst hj
          rw [Function.update_self, potOf_cap]
          simp [hk]
        · rw [Function.update_of_ne (fun h' => hj (cap_inj.1 h')), potOf_cap, potOf_cap]
          simp [hj]
    have hstep := moveCW_twist (p := potOf t [] (k :: K)) hd (hlt k List.mem_cons_self) (by
      rw [potOf_cap]
      simp)
    rw [h] at hstep
    exact Relation.ReflTransGen.head
      ⟨hd.twist _, hd.twist _, Or.inr (Or.inr (Or.inl hstep))⟩
      (reflTransGen_twist_caps hd t K (List.nodup_cons.1 hK).2
        fun j hj => hlt j (List.mem_cons_of_mem _ hj))

/-- The twisted vertex relations and the relations CW take the diagram twisted at the vertices
listed in `V` and at the caps listed in `K`, and at the tangle ends if `t` holds, to the
diagram twisted at no vertex and no cap. -/
theorem reflTransGen_twist_potOf {d : Diagram Bool} (hd : d.Valid) (t : Bool) (K : List ℕ)
    (hK : K.Nodup) (hlt : ∀ k ∈ K, k < d.caps) :
    ∀ V : List ℕ, V.Nodup → (∀ v ∈ V, v < d.vertices.length) →
      Relation.ReflTransGen WenRel (twist (potOf t V K) d) (twist (potOf t [] []) d)
  | [], _, _ => reflTransGen_twist_caps hd t K hK hlt
  | v :: V, hV, hltV => by
    have hv : v ∉ V := (List.nodup_cons.1 hV).1
    have h : Function.update (Function.update (Function.update (potOf t (v :: V) K)
        (End.leg v 0) false) (End.leg v 1) false) (End.leg v 2) false = potOf t V K := by
      funext ε
      induction ε using End.cases' with
      | tangle i =>
        rw [Function.update_of_ne (tangle_ne_leg _ _ _), Function.update_of_ne
          (tangle_ne_leg _ _ _), Function.update_of_ne (tangle_ne_leg _ _ _), potOf_tangle,
          potOf_tangle]
      | leg j l =>
        by_cases hj : j = v
        · subst hj
          rw [potOf_leg, decide_eq_false hv]
          fin_cases l
          · rw [Function.update_of_ne (by simp [leg_inj]), Function.update_of_ne
              (by simp [leg_inj])]
            exact Function.update_self _ _ _
          · rw [Function.update_of_ne (by simp [leg_inj])]
            exact Function.update_self _ _ _
          · exact Function.update_self _ _ _
        · have hne : ∀ l', End.leg j l ≠ End.leg v l' := fun l' h' => hj (leg_inj.1 h').1
          rw [Function.update_of_ne (hne 2), Function.update_of_ne (hne 1),
            Function.update_of_ne (hne 0), potOf_leg, potOf_leg]
          simp [hj]
      | cap k =>
        have hne : ∀ l, End.cap k ≠ End.leg v l := fun l h' => leg_ne_cap _ _ _ h'.symm
        rw [Function.update_of_ne (hne 2), Function.update_of_ne (hne 1),
          Function.update_of_ne (hne 0), potOf_cap, potOf_cap]
    have hstep := moveTV_twist (p := potOf t (v :: V) K) hd (hltV v List.mem_cons_self)
      (fun l => by
        rw [potOf_leg]
        simp)
    rw [h] at hstep
    exact Relation.ReflTransGen.head
      ⟨hd.twist _, hd.twist _, Or.inr (Or.inr (Or.inr hstep))⟩
      (reflTransGen_twist_potOf hd t K hK hlt V (List.nodup_cons.1 hV).2
        fun j hj => hltV j (List.mem_cons_of_mem _ hj))

/-- Twisting at no vertex, no cap and no tangle end changes nothing. -/
theorem twist_potOf_false (d : Diagram σ) : twist (potOf false [] []) d = d := by
  have h : potOf false [] [] = fun _ => false := by
    funext ε
    induction ε using End.cases' with
    | tangle i => rfl
    | leg v l => rfl
    | cap k => rfl
  rw [h, twist_false]

/-- The caps among the ends of the skeleton of a diagram have numbers below the number of
caps. -/
theorem lt_of_cap_mem_skeletonEnds {d : Diagram σ} {k : ℕ} (h : End.cap k ∈ d.skeletonEnds) :
    k < d.caps := by
  unfold skeletonEnds at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      cases hi
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv <;> exact absurd hv.symm (leg_ne_cap _ _ _)
  · obtain ⟨i, hi, hik⟩ := List.mem_map.1 h
    cases hik
    exact List.mem_range.1 hi

/-- Lemma 4.19 in terms of a twist: let `p` say which ends of the skeleton are twisted, with
no tangle end twisted and the three legs of a vertex twisted together. If every edge has an
odd number of wens exactly when one of its two ends is twisted, and every closed component has
an even number of wens, then the wen relations turn the diagram into a diagram without
wens. -/
theorem exists_wenFree_of_potential {d : Diagram Bool} (hd : d.Valid) (p : End → Bool)
    (ht : ∀ k, p (End.tangle k) = false) (hleg : ∀ v l, p (End.leg v l) = p (End.leg v 0))
    (hs : ∀ s ∈ d.strands, decide (wenCount s.2.1 % 2 = 1) = (p s.1 != p s.2.2))
    (hl : ∀ w ∈ d.loops, wenCount w % 2 = 0) :
    ∃ d', Relation.EqvGen WenRel d d' ∧ Mark.wen ∉ d'.marks := by
  have hpq : twist p d = twist (potOf false ((List.range d.vertices.length).filter fun v =>
      p (End.leg v 0)) ((List.range d.caps).filter fun k => p (End.cap k))) d := by
    refine twist_congr hd fun ε hε => ?_
    induction ε using End.cases' with
    | tangle i => rw [ht i, potOf_tangle]
    | leg v l =>
      have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds hε
      rw [potOf_leg, hleg v l]
      simp [hv]
    | cap k =>
      have hk : k < d.caps := lt_of_cap_mem_skeletonEnds hε
      rw [potOf_cap]
      simp [hk]
  have hchain : Relation.ReflTransGen WenRel (twist p d) d := by
    have h := reflTransGen_twist_potOf hd false
      ((List.range d.caps).filter fun k => p (End.cap k)) (List.nodup_range.filter _)
      (fun k hk => List.mem_range.1 (List.mem_filter.1 hk).1)
      ((List.range d.vertices.length).filter fun v => p (End.leg v 0))
      (List.nodup_range.filter _) (fun v hv => List.mem_range.1 (List.mem_filter.1 hv).1)
    rwa [← hpq, twist_potOf_false] at h
  have heven : ∀ u ∈ (twist p d).words, wenCount u % 2 = 0 := by
    intro u hu
    change u ∈ (twistEnds p d).strands.map (fun s => s.2.1) ++ d.loops at hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hu
      obtain ⟨s, hsd, rfl⟩ := List.mem_map.1 hs'
      have h := hs s hsd
      have hcount : wenCount ((if p s.1 then [Mark.wen] else []) ++ s.2.1 ++
          (if p s.2.2 then [Mark.wen] else [])) =
          (if p s.1 then 1 else 0) + wenCount s.2.1 + (if p s.2.2 then 1 else 0) := by
        unfold wenCount
        rw [List.count_append, List.count_append]
        cases p s.1 <;> cases p s.2.2 <;> rfl
      rw [hcount]
      rcases Nat.mod_two_eq_zero_or_one (wenCount s.2.1) with h0 | h0 <;>
        cases h1 : p s.1 <;> cases h2 : p s.2.2 <;> simp [h0, h1, h2] at h ⊢ <;> omega
    · exact hl u hu
  exact ⟨_, Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hchain))
    (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _
      (reflTransGen_strip _ le_rfl (hd.twist p) heven)), wen_notMem_marks_strip _⟩


/-! ### Paths in the skeleton -/

/-- The point of the skeleton at which an end lies: the three legs of a vertex lie at the same
point, named by the stem; a tangle end or a cap is a point by itself. -/
def _root_.WFoamB.End.root : End → End
  | End.leg v _ => End.leg v 0
  | ε => ε

/-- `d.Walk a b q` says that the skeleton of the diagram `d` has a path from the point `a` to
the point `b`, made of edges run through in either direction, each starting at the point where
the previous one stops, along which the number of wens is odd exactly when `q` holds. -/
inductive Walk (d : Diagram σ) : End → End → Bool → Prop
  | nil (a : End) : Walk d a a false
  | fwd {s : Strand} (hs : s ∈ d.strands) {c : End} {q : Bool} :
      Walk d s.2.2.root c q → Walk d s.1.root c (q != decide (wenCount s.2.1 % 2 = 1))
  | bwd {s : Strand} (hs : s ∈ d.strands) {c : End} {q : Bool} :
      Walk d s.1.root c q → Walk d s.2.2.root c (q != decide (wenCount s.2.1 % 2 = 1))

/-- A path followed by a path is a path; the parities of the numbers of wens add up. -/
theorem Walk.trans {d : Diagram σ} {a b c : End} {q r : Bool} (h : d.Walk a b q)
    (h' : d.Walk b c r) : d.Walk a c (q != r) := by
  have comm : ∀ x y z : Bool, ((x != y) != z) = ((x != z) != y) := by decide
  induction h with
  | nil a => simpa using h'
  | fwd hs _ ih =>
    have := Walk.fwd hs (ih h')
    rwa [comm] at this
  | bwd hs _ ih =>
    have := Walk.bwd hs (ih h')
    rwa [comm] at this

/-- A path run through backwards is a path with the same number of wens. -/
theorem Walk.symm {d : Diagram σ} {a b : End} {q : Bool} (h : d.Walk a b q) : d.Walk b a q := by
  induction h with
  | nil a => exact Walk.nil a
  | fwd hs _ ih =>
    have := ih.trans (Walk.bwd hs (Walk.nil _))
    simpa using this
  | bwd hs _ ih =>
    have := ih.trans (Walk.fwd hs (Walk.nil _))
    simpa using this

/-- Two points of the skeleton are connected when a path leads from one to the other. -/
def Conn (d : Diagram σ) (a b : End) : Prop :=
  ∃ q, d.Walk a b q

/-- Connectedness as an equivalence relation on the points of the skeleton. -/
def connSetoid (d : Diagram σ) : Setoid End where
  r := d.Conn
  iseqv := ⟨fun a => ⟨false, Walk.nil a⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩,
    fun ⟨q, h⟩ ⟨r, h'⟩ => ⟨q != r, h.trans h'⟩⟩

/-- A point `r` is an origin for the point `a` when it is a tangle end, or when no tangle end
is connected to `a` and `r` is the chosen point of the connected component of `a`. -/
def IsOrigin (d : Diagram σ) (r a : End) : Prop :=
  (∃ i, r = End.tangle i) ∨
    ((∀ i, ¬ d.Conn (End.tangle i) a) ∧ r = (Quotient.mk d.connSetoid a).out)

/-- Every point has an origin connected to it. -/
theorem exists_isOrigin (d : Diagram σ) (a : End) : ∃ r, d.IsOrigin r a ∧ d.Conn r a := by
  by_cases h : ∃ i, d.Conn (End.tangle i) a
  · obtain ⟨i, hi⟩ := h
    exact ⟨End.tangle i, Or.inl ⟨i, rfl⟩, hi⟩
  · exact ⟨_, Or.inr ⟨fun i hi => h ⟨i, hi⟩, rfl⟩, Quotient.mk_out (s := d.connSetoid) a⟩

/-- Connected points have the same origins. -/
theorem IsOrigin.of_conn {d : Diagram σ} {r a b : End} (h : d.IsOrigin r a)
    (hab : d.Conn a b) : d.IsOrigin r b := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨fun i hi => h1 i (d.connSetoid.trans hi (d.connSetoid.symm hab)), ?_⟩
    rw [h2]
    exact congrArg Quotient.out (Quotient.sound (s := d.connSetoid) hab)

/-- Whether the paths from the origins of the point `a` to `a` carry an odd number of wens. -/
noncomputable def pot (d : Diagram σ) (a : End) : Bool :=
  @decide (∃ r, d.IsOrigin r a ∧ d.Walk r a true) (Classical.propDecidable _)

/-- When the number of wens is even along every path between two tangle ends and along every
closed path, all paths from the origins of a point to the point have the same parity. -/
theorem pot_eq {d : Diagram σ}
    (hpath : ∀ i j q, d.Walk (End.tangle i) (End.tangle j) q → q = false)
    (hcycle : ∀ a q, d.Walk a a q → q = false) {r a : End} {q : Bool} (ho : d.IsOrigin r a)
    (hw : d.Walk r a q) : d.pot a = q := by
  have uniq : ∀ {r' : End} {q' : Bool}, d.IsOrigin r' a → d.Walk r' a q' → q = q' := by
    intro r' q' ho' hw'
    have hW := hw.trans hw'.symm
    have hq : (q != q') = false := by
      rcases ho with ⟨i, rfl⟩ | ⟨h1, h2⟩
      · rcases ho' with ⟨j, rfl⟩ | ⟨h1', -⟩
        · exact hpath i j _ hW
        · exact absurd ⟨q, hw⟩ (h1' i)
      · rcases ho' with ⟨j, rfl⟩ | ⟨-, h2'⟩
        · exact absurd ⟨q', hw'⟩ (h1 j)
        · rw [h2, h2'] at hW
          exact hcycle _ _ hW
    simpa using hq
  unfold pot
  cases q with
  | true => exact @decide_eq_true _ (Classical.propDecidable _) ⟨r, ho, hw⟩
  | false =>
    refine @decide_eq_false _ (Classical.propDecidable _) ?_
    rintro ⟨r', ho', hw'⟩
    exact absurd (uniq ho' hw') (by simp)

/-- **Lemma 4.19** (Bar-Natan and Dancso): a valid foam diagram with an even number of wens
along every path between two tangle ends, along every closed path of its skeleton and on
every closed component is turned by the wen relations into a diagram without wens. -/
theorem exists_wenFree_of_walks {d : Diagram Bool} (hd : d.Valid)
    (hpath : ∀ i j q, d.Walk (End.tangle i) (End.tangle j) q → q = false)
    (hcycle : ∀ a q, d.Walk a a q → q = false)
    (hloop : ∀ w ∈ d.loops, wenCount w % 2 = 0) :
    ∃ d', Relation.EqvGen WenRel d d' ∧ Mark.wen ∉ d'.marks := by
  refine exists_wenFree_of_potential hd (fun ε => d.pot ε.root) (fun k => ?_) (fun v l => rfl)
    (fun s hs => ?_) hloop
  · exact pot_eq hpath hcycle (Or.inl ⟨k, rfl⟩) (Walk.nil _)
  · obtain ⟨r, ho, q, hw⟩ := d.exists_isOrigin s.1.root
    have hstep : d.Walk s.1.root s.2.2.root (false != decide (wenCount s.2.1 % 2 = 1)) :=
      Walk.fwd hs (Walk.nil _)
    have h1 : d.pot s.1.root = q := pot_eq hpath hcycle ho hw
    have h2 : d.pot s.2.2.root = (q != (false != decide (wenCount s.2.1 % 2 = 1))) :=
      pot_eq hpath hcycle (ho.of_conn ⟨_, hstep⟩) (hw.trans hstep)
    change _ = (d.pot s.1.root != d.pot s.2.2.root)
    rw [h1, h2]
    cases q <;> cases decide (wenCount s.2.1 % 2 = 1) <;> rfl


end Diagram

/-! ### A wen at every tangle end -/

/-- A word without wens has no wen before the tail of a chord. -/
theorem wensBefore_of_wenFree (c : ℕ) {l : List Mark} (h : Mark.wen ∉ l) : wensBefore c l = 0 :=
  List.count_eq_zero.2 fun hm => h ((List.takeWhile_sublist _).subset hm)

/-- In a list of words without wens, each then put between two wens, and followed by marks
without wens, the number of wens before the tail of `c` is odd exactly when the tail of `c` is
in one of the words. -/
theorem wensBefore_wrapped (c : ℕ) : ∀ (S : List (List Mark)) (rest : List Mark),
    (∀ w ∈ S, Mark.wen ∉ w) → Mark.wen ∉ rest →
    wensBefore c ((S.map fun w => [Mark.wen] ++ w ++ [Mark.wen]).flatten ++ rest) % 2 =
      if Mark.over c ∈ S.flatten then 1 else 0
  | [], rest, _, hr => by simp [wensBefore_of_wenFree c hr]
  | w :: S, rest, hS, hr => by
    have hw : Mark.wen ∉ w := hS w List.mem_cons_self
    have ih := wensBefore_wrapped c S rest (fun u hu => hS u (List.mem_cons_of_mem _ hu)) hr
    have hmem : Mark.over c ∈ [Mark.wen] ++ w ++ [Mark.wen] ↔ Mark.over c ∈ w := by
      simp [over_ne_wen]
    have hcount : wenCount ([Mark.wen] ++ w ++ [Mark.wen]) = 2 := by
      simp [wenCount, List.count_append, List.count_eq_zero.2 hw]
    rw [List.map_cons, List.flatten_cons, List.append_assoc, wensBefore_append]
    by_cases h : Mark.over c ∈ w
    · have h1 : wensBefore c ([Mark.wen] ++ w ++ [Mark.wen]) = 1 := by
        rw [List.append_assoc, List.singleton_append, wensBefore_cons, wensBefore_append,
          if_pos h, wensBefore_of_wenFree c hw]
        simp [Ne.symm (over_ne_wen c)]
      rw [if_pos (hmem.2 h), h1, if_pos (by simp [h])]
    · have h2 : Mark.over c ∈ (w :: S).flatten ↔ Mark.over c ∈ S.flatten := by
        simp [h]
      rw [if_neg (fun h' => h (hmem.1 h')), hcount]
      by_cases h3 : Mark.over c ∈ S.flatten
      · rw [if_pos h3] at ih
        rw [if_pos (h2.2 h3)]
        omega
      · rw [if_neg h3] at ih
        rw [if_neg (fun h' => h3 (h2.1 h'))]
        omega

/-- Removing two consecutive wens does nothing to a word without wens. -/
theorem dropWens_of_wenFree : ∀ w : List Mark, Mark.wen ∉ w → dropWens w = w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    unfold dropWens
    have ha : a ≠ Mark.wen := fun h' => h (h' ▸ List.mem_cons_self)
    rw [if_neg (fun h' => ha h'.1), dropWens_of_wenFree (b :: t)
      (fun h' => h (List.mem_cons_of_mem _ h'))]

namespace Diagram

variable {σ : Type}

/-- Two diagrams with the same tangle ends, vertices, caps, edges, closed components and
chords are equal. -/
theorem ext_of {d d' : Diagram σ} (h1 : d.ends = d'.ends) (h2 : d.vertices = d'.vertices)
    (h3 : d.caps = d'.caps) (h4 : d.strands = d'.strands) (h5 : d.loops = d'.loops)
    (h6 : d.chords = d'.chords) : d = d' := by
  rw [← mk_eta d, ← mk_eta d', h1, h2, h3, h4, h5, h6]

/-- The marks on the edges of a diagram, those on its closed components left out. -/
def strandMarks (d : Diagram σ) : List Mark :=
  (d.strands.map fun s => s.2.1).flatten

/-- The marks of a diagram are those on its edges followed by those on its closed
components. -/
theorem marks_eq_append (d : Diagram σ) : d.marks = d.strandMarks ++ d.loops.flatten := by
  simp [marks, words, strandMarks]

/-- The diagram in which the sign of every crossing `c` with `q c` is changed. -/
def flipWhere (q : ℕ → Bool) (e : Diagram Bool) : Diagram Bool :=
  e.setChords ((List.range e.chords.length).map fun c => (sgn e c != q c))

/-- A map of the words of the closed components that keeps their passages in order keeps a
diagram valid. -/
theorem Valid.setLoops_map {g : List Mark → List Mark}
    (hg : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    {d : Diagram σ} (hd : d.Valid) : (d.setLoops (d.loops.map g)).Valid := by
  refine ⟨hd.1, ?_⟩
  have hm : ((d.setLoops (d.loops.map g)).marks.filter fun x => x ≠ Mark.wen) =
      d.marks.filter fun x => x ≠ Mark.wen := by
    rw [marks_eq_append, marks_eq_append]
    change ((d.strandMarks ++ (d.loops.map g).flatten).filter fun x => x ≠ Mark.wen) = _
    rw [List.filter_append, List.filter_append, List.filter_flatten, List.filter_flatten,
      List.map_map]
    congr 2
    exact List.map_congr_left fun w _ => hg w
  have hc : (d.setLoops (d.loops.map g)).chords = d.chords := rfl
  rw [hm, hc]
  exact hd.2

/-- The end of a chain of wen relations that starts at a valid diagram is a valid diagram. -/
theorem valid_of_reflTransGen {a b : Diagram Bool} (h : Relation.ReflTransGen WenRel a b)
    (ha : a.Valid) : b.Valid := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, -, hcb⟩
  · exact ha
  · exact hcb.2.1

/-- The diagram of a wen-free diagram with a wen next to both ends of every edge and all
vertex types changed, when its wens are left out, is the diagram with all vertex types changed
and the signs changed of the crossings whose over passage is on an edge. -/
theorem strip_twist_true {e : Diagram Bool} (he : Mark.wen ∉ e.marks) :
    (twist (fun _ => true) e).strip =
      (flipWhere (fun c => decide (Mark.over c ∈ e.strandMarks)) e).setVertices
        (e.vertices.map not) := by
  have hS : ∀ w ∈ e.strands.map (fun s => s.2.1), Mark.wen ∉ w := fun w hw hm =>
    he (List.mem_flatten.2 ⟨w, List.mem_append_left _ hw, hm⟩)
  have hL : Mark.wen ∉ e.loops.flatten := fun hm => by
    obtain ⟨w, hw, hmw⟩ := List.mem_flatten.1 hm
    exact he (List.mem_flatten.2 ⟨w, List.mem_append_right _ hw, hmw⟩)
  have hfilter : ∀ w : List Mark, Mark.wen ∉ w → (w.filter fun x => x ≠ Mark.wen) = w :=
    fun w hw => List.filter_eq_self.2 fun x hx => by
      have : x ≠ Mark.wen := fun hx' => hw (hx' ▸ hx)
      simpa using this
  refine ext_of rfl ?_ rfl ?_ ?_ ?_
  · change twistTypes (fun _ => true) e.vertices = e.vertices.map not
    refine List.ext_getElem (by simp [length_twistTypes]) fun i h1 h2 => ?_
    rw [length_twistTypes] at h1
    rw [getElem_twistTypes _ _ h1]
    simp
  · change (e.strands.map fun s => (s.1, (if true = true then [Mark.wen] else []) ++ s.2.1 ++
      (if true = true then [Mark.wen] else []), s.2.2)).map
      (fun s => (s.1, (s.2.1.filter fun x => x ≠ Mark.wen), s.2.2)) = e.strands
    rw [List.map_map]
    conv_rhs => rw [← List.map_id e.strands]
    refine List.map_congr_left fun s hs => ?_
    have := hfilter s.2.1 (hS _ (List.mem_map.2 ⟨s, hs, rfl⟩))
    have e1 : ([Mark.wen].filter fun x => x ≠ Mark.wen) = [] := by decide
    change (s.1, (([Mark.wen] ++ s.2.1 ++ [Mark.wen]).filter fun x => x ≠ Mark.wen), s.2.2) = s
    rw [List.filter_append, List.filter_append, this, e1, List.nil_append, List.append_nil]
  · change e.loops.map (fun w => w.filter fun x => x ≠ Mark.wen) = e.loops
    conv_rhs => rw [← List.map_id e.loops]
    exact List.map_congr_left fun w hw => hfilter w fun hm => hL (List.mem_flatten.2 ⟨w, hw, hm⟩)
  · change (twist (fun _ => true) e).effSigns = _
    unfold effSigns
    have hc : (twist (fun _ => true) e).chords = e.chords := rfl
    rw [hc]
    change _ = (List.range e.chords.length).map _
    refine List.map_congr_left fun c _ => ?_
    have hs : sgn (twist (fun _ => true) e) c = sgn e c := rfl
    have hm : (twist (fun _ => true) e).marks =
        ((e.strands.map fun s => s.2.1).map fun w => [Mark.wen] ++ w ++ [Mark.wen]).flatten ++
          e.loops.flatten := by
      rw [marks_eq_append]
      congr 1
      simp [strandMarks, twist, twistEnds, setStrands, setVertices, List.map_map,
        Function.comp_def]
    rw [hs, hm]
    have := wensBefore_wrapped c (e.strands.map fun s => s.2.1) e.loops.flatten hS hL
    by_cases h : Mark.over c ∈ e.strandMarks
    · rw [if_pos (show Mark.over c ∈ (e.strands.map fun s => s.2.1).flatten from h)] at this
      rw [this]
      simp [h]
    · rw [if_neg (show Mark.over c ∉ (e.strands.map fun s => s.2.1).flatten from h)] at this
      rw [this]
      simp [h]

end Diagram

namespace Diagram

variable {σ : Type}

/-- Replacing the words of the closed components by words that are the same cyclic words
gives the same diagram on the skeleton. -/
theorem same_setLoops_map (e : Diagram σ) (L : List (List Mark)) {g h : List Mark → List Mark}
    (hc : ∀ w, (g w : Cycle Mark) = (h w : Cycle Mark)) :
    Same (e.setLoops (L.map h)) (e.setLoops (L.map g)) := by
  refine ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.of_eq ?_⟩
  change List.map (fun (w : Cycle Mark) => w) ((L.map g) >>= fun a => pure (a : Cycle Mark)) =
    List.map (fun (w : Cycle Mark) => w) ((L.map h) >>= fun a => pure (a : Cycle Mark))
  congr 1
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.map_cons]
    change (g w : Cycle Mark) :: _ = (h w : Cycle Mark) :: _
    rw [hc]
    exact congrArg _ ih

/-- The diagram with a wen at the start and at the end of the word of every closed
component. -/
def wrapLoops (e : Diagram Bool) : Diagram Bool :=
  e.setLoops (e.loops.map fun w => [Mark.wen] ++ w ++ [Mark.wen])

/-- The diagram of a wen-free diagram with a wen at the start and at the end of the word of
every closed component, when its wens are left out, is the diagram with the signs changed of
the crossings whose over passage is on a closed component. -/
theorem strip_wrapLoops {e : Diagram Bool} (he : Mark.wen ∉ e.marks) :
    e.wrapLoops.strip = flipWhere (fun c => decide (Mark.over c ∉ e.strandMarks ∧
      Mark.over c ∈ e.loops.flatten)) e := by
  have hS : Mark.wen ∉ e.strandMarks := fun hm => by
    rw [marks_eq_append] at he
    exact he (List.mem_append_left _ hm)
  have hL : ∀ w ∈ e.loops, Mark.wen ∉ w := fun w hw hm =>
    he (List.mem_flatten.2 ⟨w, List.mem_append_right _ hw, hm⟩)
  have hfilter : ∀ w : List Mark, Mark.wen ∉ w → (w.filter fun x => x ≠ Mark.wen) = w :=
    fun w hw => List.filter_eq_self.2 fun x hx => by
      have : x ≠ Mark.wen := fun hx' => hw (hx' ▸ hx)
      simpa using this
  refine ext_of rfl rfl rfl ?_ ?_ ?_
  · change e.strands.map (fun s => (s.1, (s.2.1.filter fun x => x ≠ Mark.wen), s.2.2)) =
      e.strands
    conv_rhs => rw [← List.map_id e.strands]
    refine List.map_congr_left fun s hs => ?_
    have := hfilter s.2.1 fun hm =>
      hS (List.mem_flatten.2 ⟨s.2.1, List.mem_map.2 ⟨s, hs, rfl⟩, hm⟩)
    change (s.1, (s.2.1.filter fun x => x ≠ Mark.wen), s.2.2) = s
    rw [this]
  · change (e.loops.map fun w => [Mark.wen] ++ w ++ [Mark.wen]).map
      (fun w => w.filter fun x => x ≠ Mark.wen) = e.loops
    rw [List.map_map]
    conv_rhs => rw [← List.map_id e.loops]
    refine List.map_congr_left fun w hw => ?_
    have e1 : ([Mark.wen].filter fun x => x ≠ Mark.wen) = [] := by decide
    change (([Mark.wen] ++ w ++ [Mark.wen]).filter fun x => x ≠ Mark.wen) = w
    rw [List.filter_append, List.filter_append, hfilter w (hL w hw), e1, List.nil_append,
      List.append_nil]
  · change e.wrapLoops.effSigns = _
    unfold effSigns
    have hc : e.wrapLoops.chords = e.chords := rfl
    rw [hc]
    change _ = (List.range e.chords.length).map _
    refine List.map_congr_left fun c _ => ?_
    have hs : sgn e.wrapLoops c = sgn e c := rfl
    have hm : e.wrapLoops.marks = e.strandMarks ++
        ((e.loops.map fun w => [Mark.wen] ++ w ++ [Mark.wen]).flatten ++ []) := by
      rw [marks_eq_append, List.append_nil]
      rfl
    rw [hs, hm, wensBefore_append]
    have := wensBefore_wrapped c e.loops [] hL (by simp)
    by_cases h : Mark.over c ∈ e.strandMarks
    · rw [if_pos h, wensBefore_of_wenFree c hS]
      simp [h]
    · have h0 : wenCount e.strandMarks = 0 := List.count_eq_zero.2 hS
      rw [if_neg h, h0, Nat.zero_add]
      by_cases h' : Mark.over c ∈ e.loops.flatten
      · rw [if_pos h'] at this
        rw [this]
        simp [h, h']
      · rw [if_neg h'] at this
        rw [this]
        simp [h']

/-- A valid diagram without wens is joined by relations of w-tangled foams to the diagram
with the signs changed of the crossings whose over passage is on a closed component: two wens
are created on each closed component by W², one of them is moved around the component by the
flip relations, and they cancel. -/
theorem eqvGen_flipWhere_loops {e : Diagram Bool} (hv : e.Valid) (he : Mark.wen ∉ e.marks) :
    Relation.EqvGen WenMoveRel e (flipWhere (fun c => decide (Mark.over c ∉ e.strandMarks ∧
      Mark.over c ∈ e.loops.flatten)) e) := by
  have hS : ∀ s ∈ e.strands, Mark.wen ∉ s.2.1 := fun s hs hm =>
    he (List.mem_flatten.2 ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩), hm⟩)
  have hL : ∀ w ∈ e.loops, Mark.wen ∉ w := fun w hw hm =>
    he (List.mem_flatten.2 ⟨w, List.mem_append_right _ hw, hm⟩)
  have e1 : ([Mark.wen].filter fun x => x ≠ Mark.wen) = [] := by decide
  have hv1 : e.wrapLoops.Valid := hv.setLoops_map fun w => by
    rw [List.filter_append, List.filter_append, e1, List.nil_append, List.append_nil]
  have hv2 : (e.setLoops (e.loops.map fun w => [Mark.wen] ++ ([Mark.wen] ++ w))).Valid :=
    hv.setLoops_map fun w => by
      rw [List.filter_append, List.filter_append, e1, List.nil_append, List.nil_append]
  -- the closed components read from another starting point
  have hsame : Same e.wrapLoops
      (e.setLoops (e.loops.map fun w => [Mark.wen] ++ ([Mark.wen] ++ w))) :=
    same_setLoops_map e e.loops fun w => Cycle.coe_eq_coe.2 List.isRotated_append
  -- the two wens on each closed component cancel
  have hw2 : MoveW2 (e.setLoops (e.loops.map fun w => [Mark.wen] ++ ([Mark.wen] ++ w))) e := by
    change e = _
    refine ext_of rfl rfl rfl ?_ ?_ rfl
    · change e.strands = e.strands.map fun s => (s.1, dropWens s.2.1, s.2.2)
      conv_lhs => rw [← List.map_id e.strands]
      refine List.map_congr_left fun s hs => ?_
      rw [dropWens_of_wenFree _ (hS s hs)]
      rfl
    · change e.loops = (e.loops.map fun w => [Mark.wen] ++ ([Mark.wen] ++ w)).map dropWens
      rw [List.map_map]
      conv_lhs => rw [← List.map_id e.loops]
      refine List.map_congr_left fun w _ => ?_
      change w = dropWens (Mark.wen :: Mark.wen :: w)
      unfold dropWens
      rw [if_pos ⟨rfl, rfl⟩]
  have heven : ∀ u ∈ e.wrapLoops.words, wenCount u % 2 = 0 := by
    intro u hu
    change u ∈ e.strands.map (fun s => s.2.1) ++
      e.loops.map (fun w => [Mark.wen] ++ w ++ [Mark.wen]) at hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      rw [show wenCount s.2.1 = 0 from List.count_eq_zero.2 (hS s hs)]
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      simp [wenCount, List.count_append, List.count_eq_zero.2 (hL w hw)]
  have h1 : Relation.EqvGen WenMoveRel e.wrapLoops e :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hv1, hv2, hsame⟩))
      (Relation.EqvGen.rel _ _ (Or.inl ⟨hv2, hv, Or.inr (Or.inl hw2)⟩))
  have h2 : Relation.EqvGen WenMoveRel e.wrapLoops e.wrapLoops.strip :=
    Relation.EqvGen.mono (p := WenMoveRel) (fun _ _ h => Or.inl h) _ _
      (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ (reflTransGen_strip _ le_rfl hv1 heven))
  rw [strip_wrapLoops he] at h2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2

end Diagram

namespace Diagram

/-- A valid diagram without wens, with a wen put next to every tangle end, becomes its
wenjugate, the diagram with all signs of crossings and all types of vertices changed, by moving
wens alone. -/
theorem wenMoveRel_twist_wenjugate {e : Diagram Bool} (hv : e.Valid) (he : Mark.wen ∉ e.marks) :
    Relation.EqvGen WenMoveRel (twist (potOf true [] []) e) (wenjugate e) := by
  have hS : ∀ s ∈ e.strands, Mark.wen ∉ s.2.1 := fun s hs hm =>
    he (List.mem_flatten.2 ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩), hm⟩)
  have hL : ∀ w ∈ e.loops, Mark.wen ∉ w := fun w hw hm =>
    he (List.mem_flatten.2 ⟨w, List.mem_append_right _ hw, hm⟩)
  -- twist at all vertices and caps
  have hB : twist (potOf true (List.range e.vertices.length) (List.range e.caps)) e =
      twist (fun _ => true) e := by
    refine twist_congr hv fun ε hε => ?_
    induction ε using End.cases' with
    | tangle i => rfl
    | leg v l =>
      rw [potOf_leg]
      simpa using lt_of_leg_mem_skeletonEnds hε
    | cap k =>
      rw [potOf_cap]
      simpa using lt_of_cap_mem_skeletonEnds hε
  have hchain := reflTransGen_twist_potOf hv true (List.range e.caps) List.nodup_range
    (fun k hk => List.mem_range.1 hk) (List.range e.vertices.length) List.nodup_range
    (fun v hv' => List.mem_range.1 hv')
  rw [hB] at hchain
  -- the wens on the edges cancel
  have hBv : (twist (fun _ => true) e).Valid := hv.twist _
  have heven : ∀ u ∈ (twist (fun _ => true) e).words, wenCount u % 2 = 0 := by
    intro u hu
    change u ∈ (twistEnds (fun _ => true) e).strands.map (fun s => s.2.1) ++ e.loops at hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hu
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
      change wenCount ([Mark.wen] ++ s.2.1 ++ [Mark.wen]) % 2 = 0
      simp [wenCount, List.count_append, List.count_eq_zero.2 (hS s hs)]
    · rw [show wenCount u = 0 from List.count_eq_zero.2 (hL u hu)]
  have hstrip := reflTransGen_strip _ le_rfl hBv heven
  have hv2 := valid_of_reflTransGen hstrip hBv
  have he2 := wen_notMem_marks_strip (twist (fun _ => true) e)
  rw [strip_twist_true he] at hstrip hv2 he2
  -- the signs on the closed components
  have h3 : Relation.EqvGen WenMoveRel
      ((flipWhere (fun c => decide (Mark.over c ∈ e.strandMarks)) e).setVertices
        (e.vertices.map not))
      (flipWhere (fun c => decide (Mark.over c ∉ e.strandMarks ∧
        Mark.over c ∈ e.loops.flatten))
        ((flipWhere (fun c => decide (Mark.over c ∈ e.strandMarks)) e).setVertices
          (e.vertices.map not))) := eqvGen_flipWhere_loops hv2 he2
  have hfin : flipWhere (fun c => decide (Mark.over c ∉ e.strandMarks ∧
      Mark.over c ∈ e.loops.flatten))
      ((flipWhere (fun c => decide (Mark.over c ∈ e.strandMarks)) e).setVertices
        (e.vertices.map not)) = wenjugate e := by
    refine ext_of rfl rfl rfl rfl rfl ?_
    change (List.range ((List.range e.chords.length).map _).length).map _ = e.chords.map not
    rw [List.length_map, List.length_range]
    refine List.ext_getElem (by simp) fun c h1 h2 => ?_
    have hc : c < e.chords.length := by simpa using h1
    have hmem : Mark.over c ∈ e.strandMarks ++ e.loops.flatten := by
      rw [← marks_eq_append]
      exact List.count_pos_iff.1 (by rw [hv.count_over hc]; exact Nat.one_pos)
    have hs2 : sgn ((flipWhere (fun c => decide (Mark.over c ∈ e.strandMarks)) e).setVertices
        (e.vertices.map not)) c = (e.chords[c] != decide (Mark.over c ∈ e.strandMarks)) := by
      change ((List.range e.chords.length).map _).getD c true = _
      rw [getD_eq_getElem_of_lt _ _ (by simpa using hc), List.getElem_map, List.getElem_range]
      change (e.chords.getD c true != _) = _
      rw [getD_eq_getElem_of_lt _ _ hc]
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hs2]
    by_cases h : Mark.over c ∈ e.strandMarks
    · simp [h]
    · have h' : Mark.over c ∈ e.loops.flatten := (List.mem_append.1 hmem).resolve_left h
      simp [h, h']
  rw [hfin] at h3
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.mono (p := WenMoveRel) (fun _ _ h => Or.inl h) _ _
      (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hchain)))
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.mono (p := WenMoveRel) (fun _ _ h => Or.inl h) _ _
      (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hstrip)) h3)

/-- **Definition 4.20** (Bar-Natan and Dancso), in general: a valid diagram without wens, with
a wen put next to every tangle end, is joined by relations of w-tangled foams to its
wenjugate, the diagram with all signs of crossings and all types of vertices changed. -/
theorem eqvGen_twist_wenjugate {e : Diagram Bool} (hv : e.Valid) (he : Mark.wen ∉ e.marks) :
    Relation.EqvGen WRel (twist (potOf true [] []) e) (wenjugate e) :=
  Relation.EqvGen.mono (fun _ _ h => h.wRel) _ _ (wenMoveRel_twist_wenjugate hv he)

end Diagram

/-- Diagrams joined by a chain of relations, each taken in either direction, are congruent. -/
theorem Cong.of_eqvGen {σ κ : Type} {M : Diagram σ → Diagram σ → Prop}
    {u : κ → Diagram σ → Diagram σ} {a b : Diagram σ} (h : Relation.EqvGen M a b) :
    Cong M u a b := by
  induction h with
  | rel _ _ h => exact Cong.of _ _ h
  | refl => exact Cong.refl _ _ _
  | symm _ _ _ ih => exact Cong.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Cong.trans _ _ ih1 ih2

end WFoamB
