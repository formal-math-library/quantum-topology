import Canon.Lemmas.WFoam.Eval.StemSlide
import Canon.Lemmas.WFoam.SameOps
import Canon.Lemmas.WFoam.ArrowCoproductOps

/-!
# The unzip does not see the crossings that slide off the stem

When the edge at the stem of a vertex is doubled, the copies of a crossing at its start are the
copies of the two crossings to which it slides. So the unzip of the slid diagram is the unzip of
the diagram, up to the numbers of the crossings. The rest of the edge may have wens: a slide
keeps them and the parity of the wens before every other crossing.

## Main definitions

* `WFoamB.Diagram.StemUnzip`: what is used of the two unzips.
* `WFoamB.Diagram.unzipCopies`: the diagram with the doubled edge, before compaction.
* `WFoamB.Diagram.wenParityTo`: the parity of the wens before a mark of a word.

## Main results

* `WFoamB.Diagram.StemStart.exists_slide`, `WFoamB.Diagram.StemUnzip.exists_cleared`.
-/

namespace WFoamB

open Diagram
open SKTG (legMark pieceMark pair)

namespace Diagram

variable {σ τ : Type}

/-- `B` has the vertices, the caps and the edges, with their ends and in their order, of `d`. -/
def SameEnds (d : Diagram σ) (B : Diagram τ) : Prop :=
  B.ends = d.ends ∧ B.vertices = d.vertices ∧ B.caps = d.caps ∧
    B.strands.map (fun s => (s.1, s.2.2)) = d.strands.map fun s => (s.1, s.2.2)

theorem SameEnds.trans {ρ : Type} {d : Diagram σ} {B : Diagram τ} {C : Diagram ρ}
    (h : SameEnds d B) (h' : SameEnds B C) : SameEnds d C :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem sameEnds_reword (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ) :
    SameEnds d (d.reword φ cs) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold reword
  rw [strands_mk, List.map_map]
  rfl

theorem sameEnds_insertAt (ε : End) (m : Mark) (d : Diagram σ) : SameEnds d (insertAt ε m d) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold insertAt setStrands
  rw [strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- The unzip `U` of `d` with the crossings on the edge doubled, before compaction. -/
def unzipCopies (U : List Mark → List Mark → Diagram Bool → Diagram Bool) (v : ℕ)
    (d : Diagram Bool) : Diagram Bool :=
  match d.strandFrom (End.leg v 0) with
  | some (_, w, _) => U (doubled v w d).2.1 (doubled v w d).2.2 (doubled v w d).1
  | none => d

/-- An unzip `U` of the edge at the stem of `v`, given the two words, for the diagrams with the
ends of `d` in which the edge has `p` wens. -/
structure StemUnzip (d : Diagram Bool) (v p : ℕ)
    (U : List Mark → List Mark → Diagram Bool → Diagram Bool) : Prop where
  /-- It commutes with a change of words that respects concatenation. -/
  reword : ∀ (φ : List Mark → List Mark) (cs : List Bool),
    (∀ a b, φ (a ++ b) = φ a ++ φ b) →
      ∀ wi wo B, U (φ wi) (φ wo) (B.reword φ cs) = (U wi wo B).reword φ cs
  /-- It does not see the word of the stem. -/
  congr : ∀ B B' : Diagram Bool, ∀ s s', B.strandFrom (End.leg v 0) = some s →
    B'.strandFrom (End.leg v 0) = some s' →
      B.setStrands (B.strands.erase s) = B'.setStrands (B'.strands.erase s') →
        ∀ wi wo, U wi wo B = U wi wo B'
  /-- A mark at the inner leg goes to the start of the inner copy. -/
  inner : ∀ B : Diagram Bool, SameEnds d B → ∀ m wi wo,
    Same (U wi wo (insertAt (End.leg v 1) m B)) (U (m :: wi) wo B)
  /-- A mark at the outer leg goes to the start of the outer copy. -/
  outer : ∀ B : Diagram Bool, SameEnds d B → ∀ m wi wo,
    Same (U wi wo (insertAt (End.leg v 2) m B)) (U wi (m :: wo) B)
  /-- It has no other marks. -/
  marks : ∀ B : Diagram Bool, SameEnds d B → ∀ wi wo,
    ∀ x ∈ (U wi wo B).marks, x ∈ wi ∨ x ∈ wo ∨ x ∈ B.marks
  /-- It has the chords of the diagram. -/
  chords : ∀ B : Diagram Bool, SameEnds d B → ∀ wi wo, (U wi wo B).chords = B.chords
  /-- With doubled crossings it gives valid diagrams. -/
  valid : ∀ (B : Diagram Bool) (w : List Mark) (b : End), B.Valid → SameEnds d B →
    B.strandFrom (End.leg v 0) = some (End.leg v 0, w, b) → wenCount w = p →
      (Diagram.compact (unzipCopies U v B)).Valid

/-- The doubled edge with its word read off the diagram. -/
theorem unzipCopies_eq {U : List Mark → List Mark → Diagram Bool → Diagram Bool} {v : ℕ}
    {d : Diagram Bool} {s : Strand} (h : d.strandFrom (End.leg v 0) = some s) :
    unzipCopies U v d =
      U (s.2.1.flatMap (unzipMark d.chords (d.vertices.getD v true) s.2.1 false))
        (s.2.1.flatMap (unzipMark d.chords (d.vertices.getD v true) s.2.1 true))
        (d.reword (fun u => u.flatMap (unzipMark d.chords (d.vertices.getD v true) s.2.1 false))
          (d.chords ++ d.chords ++ d.chords ++ d.chords)) := by
  obtain ⟨a, w, b⟩ := s
  unfold unzipCopies
  simp only [h]
  unfold doubled
  simp only [bindMarks_eq_reword]
  rfl

/-- A step of the clearing of a stem: the fourth move or OC between valid diagrams. -/
def StemMove (a b : Diagram Bool) : Prop :=
  a.Valid ∧ b.Valid ∧ (MoveR4 a b ∨ MoveOC a b)

/-- The parity of the wens of a word that stand before the first mark `z`. -/
def wenParityTo (w : List Mark) (z : Mark) : Bool :=
  decide (wenCount (w.takeWhile fun y => decide (y ≠ z)) % 2 = 1)

/-- No wen stands before the first mark of a word. -/
theorem wenParityTo_cons_self (z : Mark) (w : List Mark) : wenParityTo (z :: w) z = false := by
  simp [wenParityTo, wenCount]

/-- The copies of a tail on a doubled edge, read with the parity of the wens before the
crossing. -/
theorem unzipMark_over (signs : List Bool) (t : Bool) (w : List Mark) (o : Bool) (k : ℕ) :
    unzipMark signs t w o (Mark.over k) =
      if Mark.under k ∈ w then
        if signs.getD k true == (t != wenParityTo w (Mark.under k)) then
          [Mark.over (k + (if o then signs.length else 0) + 2 * signs.length),
            Mark.over (k + if o then signs.length else 0)]
        else [Mark.over (k + if o then signs.length else 0),
          Mark.over (k + (if o then signs.length else 0) + 2 * signs.length)]
      else [Mark.over (k + if o then signs.length else 0)] :=
  rfl

/-- The copies of a head on a doubled edge, read with the parity of the wens before the
crossing. -/
theorem unzipMark_under (signs : List Bool) (t : Bool) (w : List Mark) (o : Bool) (k : ℕ) :
    unzipMark signs t w o (Mark.under k) =
      if Mark.over k ∈ w then
        if signs.getD k true == (t != wenParityTo w (Mark.over k)) then
          [Mark.under (k + if o then 2 * signs.length else 0),
            Mark.under (k + (if o then 2 * signs.length else 0) + signs.length)]
        else [Mark.under (k + (if o then 2 * signs.length else 0) + signs.length),
          Mark.under (k + if o then 2 * signs.length else 0)]
      else [Mark.under (k + if o then 2 * signs.length else 0)] :=
  rfl

/-- Replacing the marks of a word by words with as many wens keeps the number of wens. -/
theorem wenCount_flatMap {g : Mark → List Mark} :
    ∀ L : List Mark, (∀ x ∈ L, wenCount (g x) = wenCount [x]) →
      wenCount (L.flatMap g) = wenCount L
  | [], _ => rfl
  | x :: L, h => by
    have e : wenCount (x :: L) = wenCount [x] + wenCount L := by
      rw [wenCount, List.singleton_append.symm, List.count_append]; rfl
    rw [e, ← h x List.mem_cons_self,
      ← wenCount_flatMap L fun y hy => h y (List.mem_cons_of_mem _ hy)]
    exact List.count_append

/-- When the marks of a word are replaced by words with as many wens, and `z` is among what
replaces the mark `z₀` only, the wens before `z` are those before `z₀`. -/
theorem wenParityTo_flatMap {g : Mark → List Mark} {z z₀ : Mark} (hz : z₀ ≠ Mark.wen)
    (L : List Mark) (hg : ∀ x ∈ L, wenCount (g x) = wenCount [x])
    (hzg : ∀ x ∈ L, (z ∈ g x ↔ x = z₀)) :
    wenParityTo (L.flatMap g) z = wenParityTo L z₀ := by
  suffices h : wenCount ((L.flatMap g).takeWhile fun y => decide (y ≠ z)) =
      wenCount (L.takeWhile fun y => decide (y ≠ z₀)) by
    rw [wenParityTo, wenParityTo, h]
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x = z₀
    · subst hx
      rw [List.flatMap_cons, List.takeWhile_cons_of_neg (a := x) (by simp)]
      have h0 : wenCount (g x) = 0 := (hg x List.mem_cons_self).trans (by simp [wenCount, hz])
      refine List.count_eq_zero.2 fun hm => List.count_eq_zero.1 h0 ?_
      obtain ⟨A, B, hAB⟩ := List.append_of_mem ((hzg x List.mem_cons_self).2 rfl)
      rw [hAB, List.append_assoc, List.cons_append, List.takeWhile_append,
        List.takeWhile_cons_of_neg (by simp), List.append_nil] at hm
      rw [hAB]
      split_ifs at hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_left _ ((List.takeWhile_sublist _).mem hm)
    · have hn : z ∉ g x := fun e => hx ((hzg x List.mem_cons_self).1 e)
      have hpos : ∀ y ∈ g x, decide (y ≠ z) = true :=
        fun y hy => decide_eq_true fun e => hn (e ▸ hy)
      rw [List.flatMap_cons, List.takeWhile_append_of_pos hpos,
        List.takeWhile_cons_of_pos (a := x) (by simpa using hx)]
      have e : wenCount (x :: L.takeWhile fun y => decide (y ≠ z₀)) =
          wenCount [x] + wenCount (L.takeWhile fun y => decide (y ≠ z₀)) := by
        rw [wenCount, List.singleton_append.symm, List.count_append]; rfl
      rw [e, ← hg x List.mem_cons_self,
        ← ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
          fun y hy => hzg y (List.mem_cons_of_mem _ hy)]
      exact List.count_append

/-- The copies of a passage are below four times the number of crossings. -/
theorem chord_lt_of_mem_unzipMark {signs : List Bool} {t o : Bool} {w : List Mark} {x y : Mark}
    (hx : ∀ k, x.chord = some k → k < signs.length) (hy : y ∈ unzipMark signs t w o x) {k : ℕ}
    (hk : y.chord = some k) : k < 4 * signs.length := by
  rcases x with (a | a) | u
  · have ha := hx a rfl
    change y ∈ unzipMark signs t w o (Mark.over a) at hy
    simp only [unzipMark] at hy
    split at hy
    all_goals try split at hy
    all_goals try split at hy
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    all_goals (first | subst hy | (rcases hy with rfl | rfl)) <;> cases hk <;> omega
  · have ha := hx a rfl
    change y ∈ unzipMark signs t w o (Mark.under a) at hy
    simp only [unzipMark] at hy
    split at hy
    all_goals try split at hy
    all_goals try split at hy
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    all_goals (first | subst hy | (rcases hy with rfl | rfl)) <;> cases hk <;> omega
  · change y ∈ [Mark.wen] at hy
    rw [List.mem_singleton] at hy
    subst hy
    cases hk

/-- The entries of four copies of a list. -/
theorem getElem?_four {l : List τ} {j i : ℕ} (hj : j < l.length) (hi : i < 4) :
    (l ++ l ++ l ++ l)[j + i * l.length]? = l[j]? := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), Nat.zero_mul, Nat.add_zero]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega), Nat.one_mul, Nat.add_sub_cancel]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 1
    simp; omega
  · rw [List.getElem?_append_right (by simp; omega)]
    congr 1
    simp; omega

/-- The new number of a copy when the crossing `c` slides off a doubled edge: the copies of `c`
become copies of `c` and of the new crossing `n`. -/
def copyRename (up : Bool) (n c k : ℕ) : ℕ :=
  if k % n = c then
    (if up then [c, c + (n + 1), n, n + (n + 1)]
      else [c, n, c + 2 * (n + 1), n + 2 * (n + 1)]).getD (k / n) 0
  else k % n + k / n * (n + 1)

theorem copyRename_add {n : ℕ} (up : Bool) (c : ℕ) {j : ℕ} (hj : j < n) (i : ℕ) :
    copyRename up n c (j + i * n) = if j = c then
      (if up then [c, c + (n + 1), n, n + (n + 1)]
        else [c, n, c + 2 * (n + 1), n + 2 * (n + 1)]).getD i 0
      else j + i * (n + 1) := by
  unfold copyRename
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hj, Nat.zero_add]

/-- Different copies get different numbers when the crossing `c` slides off. -/
theorem copyRename_inj {n : ℕ} (up : Bool) {c a b : ℕ} (hc : c < n) (ha : a < 4 * n)
    (hb : b < 4 * n) (e : copyRename up n c a = copyRename up n c b) : a = b := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hc
  obtain ⟨j, m, hj, hm, rfl⟩ : ∃ j m, j < n ∧ m < 4 ∧ a = j + m * n :=
    ⟨a % n, a / n, Nat.mod_lt _ hpos, (Nat.div_lt_iff_lt_mul hpos).2 (by omega),
      by rw [Nat.mul_comm, Nat.mod_add_div]⟩
  obtain ⟨j', m', hj', hm', rfl⟩ : ∃ j m, j < n ∧ m < 4 ∧ b = j + m * n :=
    ⟨b % n, b / n, Nat.mod_lt _ hpos, (Nat.div_lt_iff_lt_mul hpos).2 (by omega),
      by rw [Nat.mul_comm, Nat.mod_add_div]⟩
  rw [copyRename_add up c hj, copyRename_add up c hj'] at e
  have hmod : ∀ x y, x < n + 1 → (x + y * (n + 1)) % (n + 1) = x := fun x y hx => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have hres : ∀ k < 4, ∃ x y, (x = c ∨ x = n) ∧
      (if up then [c, c + (n + 1), n, n + (n + 1)]
        else [c, n, c + 2 * (n + 1), n + 2 * (n + 1)]).getD k 0 = x + y * (n + 1) := by
    intro k hk
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> cases up
    · exact ⟨c, 0, Or.inl rfl, by simp⟩
    · exact ⟨c, 0, Or.inl rfl, by simp⟩
    · exact ⟨n, 0, Or.inr rfl, by simp⟩
    · exact ⟨c, 1, Or.inl rfl, by simp⟩
    · exact ⟨c, 2, Or.inl rfl, by simp⟩
    · exact ⟨n, 0, Or.inr rfl, by simp⟩
    · exact ⟨n, 2, Or.inr rfl, by simp⟩
    · exact ⟨n, 1, Or.inr rfl, by simp⟩
  have hoff : ∀ {i k l : ℕ}, i < n → i ≠ c → k < 4 →
      (if up then [c, c + (n + 1), n, n + (n + 1)]
        else [c, n, c + 2 * (n + 1), n + 2 * (n + 1)]).getD k 0 = i + l * (n + 1) → False := by
    intro i k l hi hic hk h
    obtain ⟨x, y, hx, ex⟩ := hres k hk
    have := congrArg (· % (n + 1)) (ex.symm.trans h)
    simp only [hmod x y (by omega), hmod i l (by omega)] at this
    omega
  by_cases h1 : j = c
  · by_cases h2 : j' = c
    · subst h1 h2
      rw [if_pos rfl, if_pos rfl] at e
      have h4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      have h4' : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rcases h4' with rfl | rfl | rfl | rfl <;>
        (try rfl) <;> exfalso <;> cases up <;> simp at e <;> omega
    · rw [if_pos h1, if_neg h2] at e
      exact (hoff hj' h2 hm e).elim
  · by_cases h2 : j' = c
    · rw [if_neg h1, if_pos h2] at e
      exact (hoff hj h1 hm' e.symm).elim
    · rw [if_neg h1, if_neg h2] at e
      have e1 := congrArg (· % (n + 1)) e
      simp only [hmod j m (by omega), hmod j' m' (by omega)] at e1
      subst e1
      rw [Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (Nat.add_left_cancel e)]

variable {d : Diagram Bool} {up : Bool} {v c : ℕ} {w : List Mark} {b : End}

/-- A slide keeps the wens of every mark. -/
theorem wenCount_slideMark (up i : Bool) (c n : ℕ) {x : Mark} (hx : x ≠ legMark up c) :
    wenCount (slideMark up i c n x) = wenCount [x] := by
  unfold slideMark
  rw [if_neg hx]
  split_ifs with h
  · subst h
    cases up <;> cases i <;> simp [pair, pieceMark, wenCount, over_ne_wen, under_ne_wen]
  · rfl

/-- The slid stem has the wens of the stem. -/
theorem StemStart.wenCount_slide (h : StemStart d up v c w b) (i : Bool) :
    wenCount (w.flatMap (slideMark up i c d.chords.length)) = wenCount (legMark up c :: w) := by
  rw [wenCount_flatMap w fun x hx => wenCount_slideMark up i c _ fun e => h.legMark_notMem (e ▸ hx)]
  cases up <;> simp [wenCount, legMark, over_ne_wen, under_ne_wen]

/-- A slide keeps the wens before a passage of another crossing. -/
theorem StemStart.wenParityTo_slide (h : StemStart d up v c w b) (i : Bool) {z : Mark} {k : ℕ}
    (hk : z.chord = some k) (hkn : k < d.chords.length) (hkc : k ≠ c) :
    wenParityTo (w.flatMap (slideMark up i c d.chords.length)) z =
      wenParityTo (legMark up c :: w) z := by
  have hl : legMark up c ≠ z := fun e => by
    subst e; cases up <;> cases hk <;> exact hkc rfl
  have hp : ∀ j, j = c ∨ j = d.chords.length → pieceMark up j ≠ z := fun j hj e => by
    subst e; cases up <;> cases hk <;> omega
  have hzw : z ≠ Mark.wen := fun e => by rw [e] at hk; cases hk
  have e0 : wenParityTo (legMark up c :: w) z = wenParityTo w z := by
    rw [wenParityTo, wenParityTo, List.takeWhile_cons_of_pos (by simpa using hl)]
    cases up <;> simp [wenCount, legMark, over_ne_wen, under_ne_wen]
  rw [e0]
  refine wenParityTo_flatMap hzw w
    (fun x hx => wenCount_slideMark up i c _ fun e => h.legMark_notMem (e ▸ hx)) fun x hx => ?_
  rw [slideMark, if_neg fun e : x = legMark up c => h.legMark_notMem (e ▸ hx)]
  split_ifs with hxc
  · subst hxc
    have h1 := hp c (Or.inl rfl)
    have h2 := hp _ (Or.inr rfl)
    cases i <;> simp [pair, h1, h1.symm, h2.symm]
  · rw [List.mem_singleton]
    exact eq_comm

/-- The wens before either passage of the slid piece are those before the piece. -/
theorem StemStart.wenParityTo_slide_piece (h : StemStart d up v c w b) (i : Bool) {k : ℕ}
    (hk : k = c ∨ k = d.chords.length) :
    wenParityTo (w.flatMap (slideMark up i c d.chords.length)) (pieceMark up k) =
      wenParityTo (legMark up c :: w) (pieceMark up c) := by
  have e0 : wenParityTo (legMark up c :: w) (pieceMark up c) = wenParityTo w (pieceMark up c) := by
    rw [wenParityTo, wenParityTo,
      List.takeWhile_cons_of_pos (by simpa using SKTG.legMark_ne_pieceMark up c c)]
    cases up <;> simp [wenCount, legMark, over_ne_wen, under_ne_wen]
  rw [e0]
  refine wenParityTo_flatMap (by cases up <;> simp [pieceMark, over_ne_wen, under_ne_wen]) w
    (fun x hx => wenCount_slideMark up i c _ fun e => h.legMark_notMem (e ▸ hx)) fun x hx => ?_
  rw [slideMark, if_neg fun e : x = legMark up c => h.legMark_notMem (e ▸ hx)]
  split_ifs with hxc
  · subst hxc
    cases i <;> rcases hk with rfl | rfl <;> simp [pair]
  · rw [List.mem_singleton]
    refine ⟨?_, fun e => absurd e hxc⟩
    rintro rfl
    rcases hk with rfl | rfl
    · exact absurd rfl hxc
    · exact absurd (h.valid.chord_lt (h.mem_marks (Or.inr hx)) (c := d.chords.length)
        (by cases up <;> rfl)) (lt_irrefl _)

/-- The copies of a mark off the start of the stem, before and after the slide. -/
theorem StemStart.flatMap_slideMark (h : StemStart d up v c w b) (t o : Bool) {z : Mark}
    (hz : z ∈ d.marks) (hz' : z ≠ legMark up c) :
    (slideMark up (unzipOrder up (sgn d c) t) c d.chords.length z).flatMap
        (unzipMark (d.chords ++ [sgn d c]) t
          (w.flatMap (slideMark up (unzipOrder up (sgn d c) t) c d.chords.length)) o) =
      (unzipMark d.chords t (legMark up c :: w) o z).map
        (Mark.map (copyRename up d.chords.length c)) := by
  set n := d.chords.length with hn
  set i := unzipOrder up (sgn d c) t with hi
  set w' := w.flatMap (slideMark up i c n) with hw'
  have hlen : (d.chords ++ [sgn d c]).length = n + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcn : c < n := h.chord_lt
  have hρ0 : ∀ a, a < n → copyRename up n c a = if a = c then c else a := fun a ha => by
    have := copyRename_add up c ha 0
    rw [Nat.zero_mul, Nat.add_zero] at this
    rw [this]
    cases up <;> split_ifs <;> simp
  have hρ : ∀ a, a < n → (copyRename up n c (a + n) = if a = c then
        (if up then c + (n + 1) else n) else a + (n + 1)) ∧
      (copyRename up n c (a + 2 * n) = if a = c then
        (if up then n else c + 2 * (n + 1)) else a + 2 * (n + 1)) ∧
      (copyRename up n c (a + n + 2 * n) = if a = c then
        (if up then n + (n + 1) else n + 2 * (n + 1)) else a + (n + 1) + 2 * (n + 1)) ∧
      (copyRename up n c (a + 2 * n + n) = if a = c then
        (if up then n + (n + 1) else n + 2 * (n + 1)) else a + 2 * (n + 1) + (n + 1)) := by
    intro a ha
    have h1 := copyRename_add up c ha 1
    have h2 := copyRename_add up c ha 2
    have h3 := copyRename_add up c ha 3
    rw [Nat.one_mul] at h1
    rw [show a + n + 2 * n = a + 3 * n by omega, show a + 2 * n + n = a + 3 * n by omega, h1, h2,
      h3]
    cases up <;> split_ifs <;> simp <;> omega
  have hsgn : ∀ a, a < n → (d.chords ++ [sgn d c]).getD a true = d.chords.getD a true :=
    fun a ha => by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ha,
      ← List.getD_eq_getElem?_getD]
  have hsn : (d.chords ++ [sgn d c]).getD n true = sgn d c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  by_cases hp : z = pieceMark up c
  · subst hp
    have hl : legMark up c ∈ legMark up c :: w := List.mem_cons_self
    have hl' : legMark up c ∉ w' ∧ legMark up n ∉ w' := by
      constructor <;> rw [hw', h.mem_slide] <;> rintro (⟨hm, -⟩ | ⟨-, e | e⟩)
      all_goals first
        | exact h.legMark_notMem hm
        | exact (SKTG.legMark_ne_pieceMark _ _ _ e).elim
        | exact absurd (h.valid.chord_lt (h.mem_marks (Or.inr hm))
            (c := n) (by cases up <;> rfl)) (lt_irrefl n)
    rw [slideMark, if_neg hz', if_pos rfl]
    have hsc : d.chords[c]?.getD true = sgn d c := (List.getD_eq_getElem?_getD).symm
    obtain ⟨r1, r2, r3, r4⟩ := hρ c hcn
    have r0 := hρ0 c hcn
    rw [if_pos rfl] at r0 r1 r2 r3 r4
    cases up <;>
      simp only [legMark, pieceMark, Bool.false_eq_true, if_false, if_true] at hl hl' ⊢
    · rw [pair, unzipMark_under, if_pos hl, wenParityTo_cons_self, Bool.bne_false, hi, unzipOrder]
      by_cases hs : sgn d c = t
      · simp [hs, pieceMark, unzipMark_under, hl'.1, hl'.2, ← hn,
          hsc, Mark.map]
        cases o <;> simp [r0, r1, r2, r4]
      · simp [hs, pieceMark, unzipMark_under, hl'.1, hl'.2, ← hn,
          hsc, Mark.map]
        cases o <;> simp [r0, r1, r2, r4]
    · rw [pair, unzipMark_over, if_pos hl, wenParityTo_cons_self, Bool.bne_false, hi, unzipOrder]
      by_cases hs : sgn d c = t
      · simp [hs, pieceMark, unzipMark_over, hl'.1, hl'.2, ← hn,
          hsc, Mark.map]
        cases o <;> simp [r0, r1, r2, r3]
      · simp [hs, pieceMark, unzipMark_over, hl'.1, hl'.2, ← hn,
          hsc, Mark.map]
        cases o <;> simp [r0, r1, r2, r3]
  · rw [slideMark, if_neg hz', if_neg hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases z with (k | k) | ⟨⟩
    on_goal 3 => rfl
    all_goals
      have hk : k < n := h.valid.chord_lt hz rfl
      have hkc : k ≠ c := fun e => by
        subst e
        cases up <;> first | exact hz' rfl | exact hp rfl
      obtain ⟨r1, r2, r3, r4⟩ := hρ k hk
      have r0 := hρ0 k hk
      rw [if_neg hkc] at r0 r1 r2 r3 r4
    · change unzipMark _ _ _ _ (Mark.over k) = (unzipMark _ _ _ _ (Mark.over k)).map _
      rw [unzipMark_over, unzipMark_over, hw', h.wenParityTo_slide i (k := k) rfl hk hkc, hlen,
        hsgn k hk, ← hn, ← hw']
      have hm : Mark.under k ∈ w' ↔ Mark.under k ∈ legMark up c :: w := by
        rw [hw', h.mem_slide, List.mem_cons]
        constructor
        · rintro (⟨hm, -⟩ | ⟨-, e | e⟩)
          · exact Or.inr hm
          · cases up <;> cases e; exact absurd rfl hkc
          · cases up <;> cases e; exact absurd hk (lt_irrefl _)
        · rintro (e | e)
          · cases up <;> cases e; exact absurd rfl hkc
          · exact Or.inl ⟨e, fun e' => by cases up <;> cases e'; exact hkc rfl⟩
      simp only [hm]
      cases o <;> split_ifs <;> simp [Mark.map, r0, r1, r2, r3]
    · change unzipMark _ _ _ _ (Mark.under k) = (unzipMark _ _ _ _ (Mark.under k)).map _
      rw [unzipMark_under, unzipMark_under, hw', h.wenParityTo_slide i (k := k) rfl hk hkc, hlen,
        hsgn k hk, ← hn, ← hw']
      have hm : Mark.over k ∈ w' ↔ Mark.over k ∈ legMark up c :: w := by
        rw [hw', h.mem_slide, List.mem_cons]
        constructor
        · rintro (⟨hm, -⟩ | ⟨-, e | e⟩)
          · exact Or.inr hm
          · cases up <;> cases e; exact absurd rfl hkc
          · cases up <;> cases e; exact absurd hk (lt_irrefl _)
        · rintro (e | e)
          · cases up <;> cases e; exact absurd rfl hkc
          · exact Or.inl ⟨e, fun e' => by cases up <;> cases e'; exact hkc rfl⟩
      simp only [hm]
      cases o <;> split_ifs <;> simp [Mark.map, r0, r1, r2, r4]

/-- The copies at the two legs are those of the passage at the start of the stem. -/
theorem StemStart.unzipMark_legs (h : StemStart d up v c w b) (t i : Bool) :
    unzipMark (d.chords ++ [sgn d c]) t (w.flatMap (slideMark up i c d.chords.length)) false
        (legMark up c) =
      (unzipMark d.chords t (legMark up c :: w) false (legMark up c)).map
        (Mark.map (copyRename up d.chords.length c)) ∧
    unzipMark (d.chords ++ [sgn d c]) t (w.flatMap (slideMark up i c d.chords.length)) false
        (legMark up d.chords.length) =
      (unzipMark d.chords t (legMark up c :: w) true (legMark up c)).map
        (Mark.map (copyRename up d.chords.length c)) := by
  set n := d.chords.length with hn
  set w' := w.flatMap (slideMark up i c n) with hw'
  have hlen : (d.chords ++ [sgn d c]).length = n + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcn : c < n := h.chord_lt
  have r : ∀ i, copyRename up n c (c + i * n) =
      (if up then [c, c + (n + 1), n, n + (n + 1)]
        else [c, n, c + 2 * (n + 1), n + 2 * (n + 1)]).getD i 0 := fun i => by
    rw [copyRename_add up c hcn i, if_pos rfl]
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have r3 := r 3
  have r4 := r 3
  rw [show c + 3 * n = c + n + 2 * n by omega] at r3
  rw [show c + 3 * n = c + 2 * n + n by omega] at r4
  rw [Nat.zero_mul, Nat.add_zero] at r0
  rw [Nat.one_mul] at r1
  have hold : pieceMark up c ∈ w' ↔ pieceMark up c ∈ w := by
    rw [hw', h.mem_slide]; tauto
  have hnew : pieceMark up n ∈ w' ↔ pieceMark up c ∈ w := by
    rw [hw', h.mem_slide]
    refine ⟨?_, fun hm => Or.inr ⟨hm, Or.inr rfl⟩⟩
    rintro (⟨hm, -⟩ | ⟨hm, -⟩)
    · exact absurd (h.valid.chord_lt (h.mem_marks (Or.inr hm)) (c := n) (by cases up <;> rfl))
        (lt_irrefl n)
    · exact hm
  have hfull : pieceMark up c ∈ legMark up c :: w ↔ pieceMark up c ∈ w := by
    rw [List.mem_cons]
    exact or_iff_right (SKTG.legMark_ne_pieceMark up c c).symm
  have hs0 : (d.chords ++ [sgn d c]).getD c true = d.chords.getD c true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hcn, ← List.getD_eq_getElem?_getD]
  have hsn : (d.chords ++ [sgn d c]).getD n true = d.chords.getD c true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hP : wenParityTo w' (pieceMark up c) = wenParityTo (legMark up c :: w) (pieceMark up c) ∧
      wenParityTo w' (pieceMark up n) = wenParityTo (legMark up c :: w) (pieceMark up c) :=
    ⟨h.wenParityTo_slide_piece i (Or.inl rfl), h.wenParityTo_slide_piece i (Or.inr rfl)⟩
  cases up
  · simp only [legMark, pieceMark, Bool.false_eq_true, if_false] at hold hnew hfull hP ⊢
    obtain ⟨hPc, hPn⟩ := hP
    rw [unzipMark_over, unzipMark_over, unzipMark_over, unzipMark_over, hPc, hPn, hlen, hs0, hsn,
      ← hn]
    simp only [hold, hnew, hfull, if_true, Bool.false_eq_true, if_false, Nat.add_zero]
    constructor <;> split_ifs <;> simp [Mark.map, r0, r1, r2, r3]
  · simp only [legMark, pieceMark, if_true] at hold hnew hfull hP ⊢
    obtain ⟨hPc, hPn⟩ := hP
    rw [unzipMark_under, unzipMark_under, unzipMark_under, unzipMark_under, hPc, hPn, hlen, hs0,
      hsn, ← hn]
    simp only [hold, hnew, hfull, if_true, Bool.false_eq_true, if_false, Nat.add_zero]
    constructor <;> split_ifs <;> simp [Mark.map, r0, r1, r2, r4]

/-- Substituting words after putting a mark next to an end where no edge starts puts the word
there, mark by mark. -/
theorem reword_insertAt_stop {ε : End} {D : Diagram σ} (h : ε ∉ D.starts) (m : Mark)
    (f : Mark → List Mark) (cs : List τ) :
    (insertAt ε m D).reword (fun u => u.flatMap f) cs =
      (f m).foldl (fun X x => insertAt ε x X) (D.reword (fun u => u.flatMap f) cs) := by
  have key : ∀ (L : List Mark) (X : Diagram τ), ε ∉ X.starts →
      L.foldl (fun X x => insertAt ε x X) X =
        X.setStrands (X.strands.map fun s =>
          if s.2.2 = ε then (s.1, s.2.1 ++ L, s.2.2) else s) := by
    intro L
    induction L with
    | nil =>
      intro X _
      have e : (fun s : Strand => if s.2.2 = ε then (s.1, s.2.1 ++ [], s.2.2) else s) =
          fun s => s := funext fun s => by rw [List.append_nil]; split_ifs <;> rfl
      rw [List.foldl_nil, e, List.map_id']
      rfl
    | cons x L ih =>
      intro X hX
      have hX' : ε ∉ (insertAt ε x X).starts := by
        rw [insertAt_eq_edit, starts_edit id (insertStrand_ends _ _)]
        exact hX
      rw [List.foldl_cons, ih _ hX', insertAt_eq_appendAt hX]
      unfold appendAt setStrands
      simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply]
      by_cases hs : s.2.2 = ε
      · simp [hs]
      · simp [hs]
  have hD : ε ∉ (D.reword (fun u => u.flatMap f) cs).starts := by
    unfold starts reword
    rw [strands_mk, List.map_map]
    exact h
  rw [key _ _ hD, insertAt_eq_appendAt h]
  unfold appendAt setStrands reword
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

/-- Marks put one by one at the inner and then at the outer leg go to the starts of the copies. -/
theorem StemUnzip.same_foldl {d : Diagram Bool} {v p : ℕ}
    {U : List Mark → List Mark → Diagram Bool → Diagram Bool} (hU : StemUnzip d v p U) :
    ∀ (a b : List Mark) (B : Diagram Bool), SameEnds d B → ∀ wi wo,
      Same (U wi wo (b.foldl (fun X x => insertAt (End.leg v 2) x X)
          (a.foldl (fun X x => insertAt (End.leg v 1) x X) B)))
        (U (a ++ wi) (b ++ wo) B) := by
  intro a b
  induction a with
  | nil =>
    induction b with
    | nil => exact fun B _ wi wo => Same.of_eq rfl
    | cons x b ih =>
      intro B hB wi wo
      exact (ih _ (hB.trans (sameEnds_insertAt _ _ B)) wi wo).trans (hU.outer B hB x _ _)
  | cons x a ih =>
    intro B hB wi wo
    exact (ih _ (hB.trans (sameEnds_insertAt _ _ B)) wi wo).trans (hU.inner B hB x _ _)

/-- **One crossing slides off**: the stem gets smaller, and the unzip is recoded. -/
theorem StemStart.exists_slide {d₀ : Diagram Bool} {p : ℕ}
    {U : List Mark → List Mark → Diagram Bool → Diagram Bool} (h : StemStart d up v c w b)
    (hU : StemUnzip d₀ v p U) (hd : SameEnds d₀ d) (hp : wenCount (legMark up c :: w) = p) :
    ∃ (d' : Diagram Bool) (w' : List Mark), Relation.ReflTransGen StemMove d d' ∧
      SameEnds d₀ d' ∧ d'.Valid ∧
      d'.strandFrom (End.leg v 0) = some (End.leg v 0, w', b) ∧ wenCount w' = p ∧
      stemMeasure d'.chords.length w' < stemMeasure d.chords.length (legMark up c :: w) ∧
      Recode (compact (unzipCopies U v d)) (compact (unzipCopies U v d')) := by
  set n := d.chords.length with hn
  set t := d.vertices.getD v true with ht
  set i := unzipOrder up (sgn d c) t with hi
  set w' := w.flatMap (slideMark up i c n) with hw'
  set d' := Diagram.slideStem up i v c d with hd'
  have hlen : d'.chords.length = n + 1 := by
    change (d.chords ++ [_]).length = _
    rw [List.length_append, List.length_singleton]
  have hse : SameEnds d d' := ⟨rfl, rfl, rfl, strands_ends_slideStem up i v c d⟩
  have hse0 : SameEnds d₀ d' := hd.trans hse
  refine ⟨d', w', ?_, hse0, h.valid_slideStem i, h.strandFrom_slideStem i,
    (h.wenCount_slide i).trans hp, by rw [hlen]; exact stemMeasure_slide_lt h i, ?_⟩
  · -- the moves
    have h4 : StemMove d (Diagram.slideStem up (up || ((sgn d c == true) == t)) v c d) :=
      ⟨h.valid, h.valid_slideStem _, Or.inl ⟨up, v, List.mem_range.2 h.vertex_lt, c,
        List.mem_range.2 h.chord_lt,
        ⟨_, h.mem_strands, Or.inl ⟨rfl, by cases up <;> rfl⟩⟩, h.slideStem_eq_moveR4.symm⟩⟩
    have hb : (sgn d c == true) = sgn d c := by cases sgn d c <;> rfl
    cases up
    · simpa [hd', hi, unzipOrder, hb] using Relation.ReflTransGen.single h4
    · cases hs : (sgn d c == t)
      · simpa [hd', hi, unzipOrder, hs] using Relation.ReflTransGen.single h4
      · refine (Relation.ReflTransGen.single h4).tail ?_
        simp only [hd', hi, unzipOrder, hs, Bool.true_or]
        exact ⟨h.valid_slideStem _, h.valid_slideStem _, Or.inr h.moveOC_slideStem⟩
  · set ρ := copyRename up n c with hρ
    set fI := unzipMark d.chords t (legMark up c :: w) false with hfI
    set fO := unzipMark d.chords t (legMark up c :: w) true with hfO
    set gI := unzipMark (d.chords ++ [sgn d c]) t w' false with hgI
    set gO := unzipMark (d.chords ++ [sgn d c]) t w' true with hgO
    set g := slideMark up i c n with hg
    set cs4 := d.chords ++ d.chords ++ d.chords ++ d.chords with hcs4
    set cs4' := (d.chords ++ [sgn d c]) ++ (d.chords ++ [sgn d c]) ++ (d.chords ++ [sgn d c]) ++
      (d.chords ++ [sgn d c]) with hcs4'
    set full := legMark up c :: w with hfull
    set X := U (full.flatMap fI) (full.flatMap fO) (d.reword (fun u => u.flatMap fI) cs4) with hX
    have eX : unzipCopies U v d = X := unzipCopies_eq h.strandFrom
    have eX' : unzipCopies U v d' = U (w'.flatMap gI) (w'.flatMap gO)
        (d'.reword (fun u => u.flatMap gI) cs4') := unzipCopies_eq (h.strandFrom_slideStem i)
    rw [eX, eX']
    -- the two words put back at the legs
    set B := d.reword (fun u => (u.flatMap g).flatMap gI) cs4' with hB
    have eA : d'.reword (fun u => u.flatMap gI) cs4' =
        (gI (legMark up n)).foldl (fun X x => insertAt (End.leg v 2) x X)
          ((gI (legMark up c)).foldl (fun X x => insertAt (End.leg v 1) x X) B) := by
      have e1 : End.leg v 1 ∉ (d.bindMarks g).starts := by
        rw [bindMarks_eq_reword]
        unfold starts reword
        rw [strands_mk, List.map_map]
        exact h.not_starts (Or.inl rfl)
      have e2 : End.leg v 2 ∉ (insertAt (End.leg v 1) (legMark up c) (d.bindMarks g)).starts := by
        rw [insertAt_eq_edit, starts_edit id (insertStrand_ends _ _), bindMarks_eq_reword]
        unfold starts reword
        rw [strands_mk, List.map_map]
        exact h.not_starts (Or.inr rfl)
      have e0 : ∀ (Y : Diagram Bool) (l : List Bool) (φ : List Mark → List Mark),
          (Y.setChords l).reword φ cs4' = Y.reword φ cs4' := fun _ _ _ => rfl
      rw [hd']
      unfold Diagram.slideStem
      rw [e0, reword_insertAt_stop e2, reword_insertAt_stop e1, bindMarks_eq_reword,
        Diagram.reword_reword]
    have hBend : SameEnds d₀ B := hd.trans (sameEnds_reword _ _ d)
    have hsame : Same (U (w'.flatMap gI) (w'.flatMap gO) (d'.reword (fun u => u.flatMap gI) cs4'))
        (U (gI (legMark up c) ++ w'.flatMap gI) (gI (legMark up n) ++ w'.flatMap gO) B) := by
      rw [eA]
      exact hU.same_foldl _ _ B hBend _ _
    -- the pointwise comparison of the copies
    obtain ⟨hlc, hln⟩ := h.unzipMark_legs t i
    have hpt : ∀ o, ∀ z ∈ d.marks, z ≠ legMark up c →
        (g z).flatMap (unzipMark (d.chords ++ [sgn d c]) t w' o) =
          (unzipMark d.chords t full o z).map (Mark.map ρ) :=
      fun o z hz hz' => h.flatMap_slideMark t o hz hz'
    have hw : ∀ o, w'.flatMap (unzipMark (d.chords ++ [sgn d c]) t w' o) =
        (w.flatMap (unzipMark d.chords t full o)).map (Mark.map ρ) := fun o => by
      rw [hw', List.flatMap_assoc, List.map_flatMap]
      exact List.flatMap_congr fun z hz => hpt o z (h.mem_marks (Or.inr hz))
        fun e => h.legMark_notMem (e ▸ hz)
    have hwi : gI (legMark up c) ++ w'.flatMap gI = (full.flatMap fI).map (Mark.map ρ) := by
      rw [hfull, List.flatMap_cons, List.map_append, hgI, hlc, hw false]
    have hwo : gI (legMark up n) ++ w'.flatMap gO = (full.flatMap fO).map (Mark.map ρ) := by
      rw [hfull, List.flatMap_cons, List.map_append, hgI, hgO, hln, hw true]
    have hcongr : U (gI (legMark up c) ++ w'.flatMap gI) (gI (legMark up n) ++ w'.flatMap gO) B =
        X.reword (fun u => u.map (Mark.map ρ)) cs4' := by
      rw [hX, ← hU.reword _ _ (fun a b => List.map_append), hwi, hwo, Diagram.reword_reword, hB]
      refine hU.congr _ _ (End.leg v 0, (full.flatMap g).flatMap gI, b)
        (End.leg v 0, (full.flatMap fI).map (Mark.map ρ), b) ?_ ?_ ?_ _ _
      · rw [strandFrom_reword, h.strandFrom]; rfl
      · rw [strandFrom_reword, h.strandFrom]; rfl
      · have off : ∀ u : List Mark, (∀ z ∈ u, z ∈ d.marks ∧ z ≠ legMark up c) →
            (u.flatMap g).flatMap gI = (u.flatMap fI).map (Mark.map ρ) := fun u hu => by
          rw [List.flatMap_assoc, List.map_flatMap]
          exact List.flatMap_congr fun z hz => hpt false z (hu z hz).1 (hu z hz).2
        have hne : legMark up c ≠ Mark.wen := by cases up <;> exact fun e => by cases e
        obtain ⟨k1, k2⟩ := h.valid.not_mem_of_mem_strand h.mem_strands hne List.mem_cons_self
        have ex : ∀ φ : List Mark → List Mark,
            (d.strands.map fun s : Strand => (s.1, φ s.2.1, s.2.2)).erase
                (End.leg v 0, φ full, b) =
              (d.strands.erase (End.leg v 0, full, b)).map
                fun s : Strand => (s.1, φ s.2.1, s.2.2) := fun φ =>
          (map_erase_of_find? (fun s : Strand => (s.1, φ s.2.1, s.2.2))
            (fun s : Strand => decide (s.1 = End.leg v 0)) d.strands _ h.strandFrom).symm
        have e1 := ex fun u => (u.flatMap g).flatMap gI
        have e2 := ex fun u => (u.flatMap fI).map (Mark.map ρ)
        have es : (d.strands.erase (End.leg v 0, full, b)).map
              (fun s : Strand => (s.1, (s.2.1.flatMap g).flatMap gI, s.2.2)) =
            (d.strands.erase (End.leg v 0, full, b)).map
              fun s : Strand => (s.1, (s.2.1.flatMap fI).map (Mark.map ρ), s.2.2) :=
          List.map_congr_left fun s hs => congrArg (fun u => (s.1, u, s.2.2))
            (off _ fun z hz => ⟨mem_marks_of_mem_strand (List.mem_of_mem_erase hs) hz,
              fun e => k1 s hs (e ▸ hz)⟩)
        have el : d.loops.map (fun u => (u.flatMap g).flatMap gI) =
            d.loops.map fun u => (u.flatMap fI).map (Mark.map ρ) :=
          List.map_congr_left fun u hu => off _ fun z hz =>
            ⟨Diagram.mem_marks.2 (Or.inr ⟨u, hu, hz⟩), fun e => k2 u hu (e ▸ hz)⟩
        unfold reword setStrands
        simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
        rw [e1, e2, es, el]
    rw [hcongr] at hsame
    -- recoding
    have hdend : SameEnds d₀ (d.reword (fun u => u.flatMap fI) cs4) :=
      hd.trans (sameEnds_reword _ _ d)
    have hXlen : X.chords.length = 4 * n := by
      rw [hX, hU.chords _ hdend]
      change cs4.length = _
      rw [hcs4]; simp only [List.length_append]; omega
    have hXm : ∀ x ∈ X.marks, ∀ k, x.chord = some k → k < X.chords.length := by
      intro x hx k hk
      rw [hXlen, hn]
      have hsrc : ∀ {u : List Mark} {o : Bool}, (∀ z ∈ u, z ∈ d.marks) →
          x ∈ u.flatMap (unzipMark d.chords t full o) → k < 4 * d.chords.length := by
        intro u o hu hxu
        obtain ⟨z, hz, hxz⟩ := List.mem_flatMap.1 hxu
        exact chord_lt_of_mem_unzipMark (fun a ha => h.valid.chord_lt (hu z hz) ha) hxz hk
      have hfullm : ∀ z ∈ full, z ∈ d.marks := fun z hz =>
        mem_marks_of_mem_strand h.mem_strands hz
      rcases hU.marks _ hdend _ _ x hx with hx | hx | hx
      · exact hsrc hfullm hx
      · exact hsrc hfullm hx
      · have hm : (d.reword (fun u => u.flatMap fI) cs4).marks = d.marks.flatMap fI :=
          marks_bindMarks fI d
        exact hsrc (fun z hz => hz) (hm ▸ hx)
    have hXv : (compact X).Valid := eX ▸ hU.valid d full b h.valid hd h.strandFrom hp
    have hv' : (compact (U (w'.flatMap gI) (w'.flatMap gO)
        (d'.reword (fun u => u.flatMap gI) cs4'))).Valid := eX' ▸
      hU.valid d' w' b (h.valid_slideStem i) hse0 (h.strandFrom_slideStem i)
        ((h.wenCount_slide i).trans hp)
    have hdec : ∀ k < X.chords.length, ∃ j m, j < n ∧ m < 4 ∧ k = j + m * n := fun k hk => by
      have hpos : 0 < n := Nat.zero_lt_of_lt h.chord_lt
      refine ⟨k % n, k / n, Nat.mod_lt _ hpos, (Nat.div_lt_iff_lt_mul hpos).2 (by omega), ?_⟩
      rw [Nat.mul_comm, Nat.mod_add_div]
    have hcase : ∀ {k : ℕ}, k < X.chords.length → ∃ j m, j < n + 1 ∧ m < 4 ∧
        ρ k = j + m * (n + 1) ∧ (d.chords ++ [sgn d c])[j]? = d.chords[k % n]? := by
      intro k hk
      obtain ⟨j, m, hj, hi4, rfl⟩ := hdec k hk
      rw [hρ, copyRename_add up c hj m, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      by_cases hjc : j = c
      · subst hjc
        have hnew : (d.chords ++ [sgn d j])[n]? = d.chords[j]? := by
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, sgn,
            List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj]
          rfl
        have hold : (d.chords ++ [sgn d j])[j]? = d.chords[j]? := List.getElem?_append_left hj
        rw [if_pos rfl]
        have h4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> cases up
        · exact ⟨j, 0, by omega, by omega, by simp, hold⟩
        · exact ⟨j, 0, by omega, by omega, by simp, hold⟩
        · exact ⟨n, 0, by omega, by omega, by simp, hnew⟩
        · exact ⟨j, 1, by omega, by omega, by simp, hold⟩
        · exact ⟨j, 2, by omega, by omega, by simp, hold⟩
        · exact ⟨n, 0, by omega, by omega, by simp, hnew⟩
        · exact ⟨n, 2, by omega, by omega, by simp, hnew⟩
        · exact ⟨n, 1, by omega, by omega, by simp, hnew⟩
      · rw [if_neg hjc]
        exact ⟨j, m, by omega, hi4, rfl, List.getElem?_append_left hj⟩
    refine (Recode.compact_rename (ρ := ρ) (cs := cs4') hXm ?_ ?_ ?_ hXv).trans ?_
    · intro k hk
      obtain ⟨j, m, hj, hi4, e, -⟩ := hcase hk
      rw [e, hcs4']
      simp only [List.length_append, List.length_singleton]
      have : m * (n + 1) ≤ 3 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro a ha a' ha' e
      rw [hXlen] at ha ha'
      exact copyRename_inj up h.chord_lt ha ha' e
    · intro k hk
      obtain ⟨j, m, hj, hi4, e, hjk⟩ := hcase hk
      obtain ⟨j₀, m₀, hj0, hi0, rfl⟩ := hdec k hk
      rw [e, hcs4', hX, hU.chords _ hdend]
      have el : (d.chords ++ [sgn d c]).length = n + 1 := by
        rw [List.length_append, List.length_singleton]
      conv_lhs => rw [← el]
      change _ = cs4[_]?
      rw [getElem?_four (by rw [el]; exact hj) hi4, hjk, hcs4, getElem?_four hj0 hi0,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj0]
    · have e : (X.mapMarks (Mark.map ρ)).setChords cs4' =
          X.reword (fun u => u.map (Mark.map ρ)) cs4' := rfl
      rw [e]
      have hsym := hsame.symm
      have hsc := hsym.compact
      exact Recode.of_same (hsc.symm.valid hv') hv' hsc

/-- **The stem is cleared up to its first wen**: by R4 and OC the edge loses the crossings
before its first wen, all of them when it has no wens, and its unzip is the same up to the
numbers of the crossings. -/
theorem StemUnzip.exists_cleared {d₀ : Diagram Bool} {v p : ℕ}
    {U : List Mark → List Mark → Diagram Bool → Diagram Bool} (hU : StemUnzip d₀ v p U) {b : End}
    (hv : v < d₀.vertices.length) (hb : ∀ l : Leg, l ≠ 0 → b ≠ End.leg v l) :
    ∀ (d : Diagram Bool) (w : List Mark), d.Valid → SameEnds d₀ d →
      d.strandFrom (End.leg v 0) = some (End.leg v 0, w, b) → wenCount w = p →
      d.isOut (End.leg v 1) = true → d.isOut (End.leg v 2) = true →
      ∃ (d' : Diagram Bool) (w' : List Mark), Relation.ReflTransGen StemMove d d' ∧
        SameEnds d₀ d' ∧ d'.Valid ∧
        d'.strandFrom (End.leg v 0) = some (End.leg v 0, w', b) ∧ wenCount w' = p ∧
        (w' = [] ∨ w'.head? = some Mark.wen) ∧
        Recode (compact (unzipCopies U v d)) (compact (unzipCopies U v d')) := by
  intro d w
  obtain ⟨k, hk⟩ : ∃ k, stemMeasure d.chords.length w ≤ k := ⟨_, le_rfl⟩
  induction k generalizing d w with
  | zero =>
    intro hd hse hs hp _ _
    have : w = [] := List.length_eq_zero_iff.1 (by unfold stemMeasure at hk; omega)
    subst this
    exact ⟨d, [], .refl, hse, hd, hs, hp, Or.inl rfl, .refl⟩
  | succ k ih =>
    intro hd hse hs hp h1 h2
    cases w with
    | nil => exact ⟨d, [], .refl, hse, hd, hs, hp, Or.inl rfl, .refl⟩
    | cons x w =>
      by_cases hx : x = Mark.wen
      · exact ⟨d, x :: w, .refl, hse, hd, hs, hp, Or.inr (hx ▸ rfl), .refl⟩
      obtain ⟨up, c, rfl⟩ : ∃ up c, x = legMark up c := by
        rcases x with (c | c) | ⟨⟩
        · exact ⟨false, c, rfl⟩
        · exact ⟨true, c, rfl⟩
        · exact absurd rfl hx
      have h : StemStart d up v c w b := ⟨hd, hse.2.1.symm ▸ hv, hs, h1, h2, hb⟩
      obtain ⟨d', w', hm, hse', hd', hs', hp', hlt, hr⟩ := h.exists_slide hU hse hp
      have hout : ∀ ε, d'.isOut ε = d.isOut ε := fun ε => by
        rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
        have e := congrArg (List.map Prod.snd) (hse'.2.2.2.trans hse.2.2.2.symm)
        rw [List.map_map, List.map_map] at e
        exact (List.Perm.of_eq e).mem_iff
      obtain ⟨d'', w'', hm', hse'', hd'', hs'', hp'', hw'', hr'⟩ := ih d' w' (by omega) hd' hse'
        hs' hp' (by rw [hout]; exact h1) (by rw [hout]; exact h2)
      exact ⟨d'', w'', hm.trans hm', hse'', hd'', hs'', hp'', hw'', hr.trans hr'⟩

end Diagram

end WFoamB
