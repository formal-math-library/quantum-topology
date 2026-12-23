import Canon.Lemmas.WKnot.CycleSumSlide
import Canon.Lemmas.WKnot.WordWeight
import Canon.Lemmas.WKnot.Word
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The weight of a word under the moves of arrow diagrams

The entries of the matrix of a word of arrow ends only depend on the order of the letters.
This file follows them under a renaming of the arrows, the exchange of two consecutive tails,
the reversal of an isolated arrow, the deletion of an arrow, the juxtaposition of two words
and the triangle move that underlies the 6T relation. It follows that the weight of a word
does not depend on the names of the arrows, respects the TC, RI and 6T relations and is
multiplicative for juxtaposition.
-/

namespace WKnot

/-- Equality of the elements of a sum of two types, decided on each summand, is lawful when
it is so on the summands. -/
instance lawfulBEq_sum {α β : Type*} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] :
    LawfulBEq (α ⊕ β) where
  eq_of_beq {x y} h := by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have h' : (a == b) = true := h
        rw [eq_of_beq h']
      | inr b => exact absurd h Bool.false_ne_true
    | inr a =>
      cases y with
      | inl b => exact absurd h Bool.false_ne_true
      | inr b =>
        have h' : (a == b) = true := h
        rw [eq_of_beq h']
  rfl {x} := by
    cases x with
    | inl a => exact (beq_self_eq_true a : (a == a) = true)
    | inr a => exact (beq_self_eq_true a : (a == a) = true)

/-! ### Positions in a list -/

section List

variable {α : Type*} [BEq α] [LawfulBEq α]

/-- Removing letters from a list keeps the order of the letters that stay. -/
theorem idxOf_filter_lt_iff (q : α → Bool) {l : List α} {x y : α} (hx : x ∈ l.filter q)
    (hy : y ∈ l.filter q) :
    (l.filter q).idxOf x < (l.filter q).idxOf y ↔ l.idxOf x < l.idxOf y := by
  induction l with
  | nil => simp at hx
  | cons h t ih =>
    by_cases hq : q h = true
    · rw [List.filter_cons_of_pos hq] at hx hy ⊢
      by_cases hxh : h = x
      · subst hxh
        by_cases hyh : h = y
        · subst hyh
          simp
        · simp [List.idxOf_cons_ne _ hyh]
      · by_cases hyh : h = y
        · subst hyh
          simp
        · have hx' : x ∈ t.filter q := by
            rcases List.mem_cons.1 hx with e | e
            · exact absurd e.symm hxh
            · exact e
          have hy' : y ∈ t.filter q := by
            rcases List.mem_cons.1 hy with e | e
            · exact absurd e.symm hyh
            · exact e
          simp [List.idxOf_cons_ne _ hxh, List.idxOf_cons_ne _ hyh, ih hx' hy']
    · rw [List.filter_cons_of_neg hq] at hx hy ⊢
      have hxh : h ≠ x := fun e => hq (e ▸ (List.mem_filter.1 hx).2)
      have hyh : h ≠ y := fun e => hq (e ▸ (List.mem_filter.1 hy).2)
      simp [List.idxOf_cons_ne _ hxh, List.idxOf_cons_ne _ hyh, ih hx hy]

/-- The positions of the letters of a list with two marked consecutive letters. -/
theorem idxOf_pair [DecidableEq α] {u v : List α} {x y : α} (h : (u ++ x :: y :: v).Nodup)
    (s : α) :
    (u ++ x :: y :: v).idxOf s = if s ∈ u then u.idxOf s else if s = x then u.length else
      if s = y then u.length + 1 else u.length + 2 + v.idxOf s := by
  obtain ⟨hx, hy, -, -, hxy⟩ := nodup_pair h
  by_cases hs : s ∈ u
  · rw [if_pos hs, List.idxOf_append_of_mem hs]
  · rw [if_neg hs, List.idxOf_append_of_notMem hs]
    by_cases hsx : s = x
    · subst hsx
      simp
    · rw [if_neg hsx, List.idxOf_cons_ne _ (Ne.symm hsx)]
      by_cases hsy : s = y
      · subst hsy
        simp
      · rw [if_neg hsy, List.idxOf_cons_ne _ (Ne.symm hsy)]
        omega

/-- In a list without repetitions, a letter that immediately follows another has the next
position. -/
theorem idxOf_succ_of_infix {w : List α} (hw : w.Nodup) {x y : α} (h : [x, y] <:+: w) :
    w.idxOf y = w.idxOf x + 1 := by
  classical
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
  obtain ⟨hx, hy, -, -, hxy⟩ := nodup_pair hw
  rw [idxOf_pair hw, idxOf_pair hw, if_neg hy, if_neg hx, if_pos rfl, if_neg (Ne.symm hxy),
    if_pos rfl]

/-- Exchanging two consecutive letters of a list keeps the order of every other pair of
letters. -/
theorem idxOf_swap_lt_iff {u v : List α} {x y : α} (h : (u ++ x :: y :: v).Nodup) {z t : α}
    (hzt : ¬ (z = x ∧ t = y)) (htz : ¬ (z = y ∧ t = x)) :
    (u ++ y :: x :: v).idxOf z < (u ++ y :: x :: v).idxOf t ↔
      (u ++ x :: y :: v).idxOf z < (u ++ x :: y :: v).idxOf t := by
  classical
  have h' : (u ++ y :: x :: v).Nodup :=
    (List.Perm.append_left u (List.Perm.swap y x v)).nodup_iff.1 h
  have hlt : ∀ s ∈ u, u.idxOf s < u.length := fun s hs => List.idxOf_lt_length_iff.2 hs
  obtain ⟨hx, hy, -, -, hxy⟩ := nodup_pair h
  rw [idxOf_pair h, idxOf_pair h, idxOf_pair h', idxOf_pair h']
  by_cases hz : z ∈ u <;> by_cases ht : t ∈ u
  · simp only [if_pos hz, if_pos ht]
  · have := hlt z hz
    simp only [if_pos hz, if_neg ht]
    split_ifs <;> omega
  · have := hlt t ht
    simp only [if_neg hz, if_pos ht]
    split_ifs <;> omega
  · simp only [if_neg hz, if_neg ht]
    split_ifs <;>
      first | omega | exact absurd ⟨‹_›, ‹_›⟩ hzt | exact absurd ⟨‹_›, ‹_›⟩ htz

end List

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Renaming, exchanges and deletions -/

/-- The diagonal entries of the matrix of a word are `1`. -/
theorem spanEntry_self (w : List (ι ⊕ ι)) (i : ι) : spanEntry w i i = 1 :=
  if_pos rfl

/-- The entries of the matrix of a word only depend on the order of the head of `j` and the
two ends of `i`. -/
theorem spanEntry_congr {w : List (ι ⊕ ι)} {w' : List (κ ⊕ κ)} {i j : ι} {i' j' : κ}
    (hij : i = j ↔ i' = j')
    (h1 : w.idxOf (Sum.inr j) < w.idxOf (Sum.inl i) ↔
      w'.idxOf (Sum.inr j') < w'.idxOf (Sum.inl i'))
    (h2 : w.idxOf (Sum.inr j) < w.idxOf (Sum.inr i) ↔
      w'.idxOf (Sum.inr j') < w'.idxOf (Sum.inr i')) :
    spanEntry w i j = spanEntry w' i' j' := by
  unfold spanEntry
  simp only [hij, h1, h2]

/-- The matrix of a word does not depend on the names of its arrows. -/
theorem spanEntry_map (f : ι → κ) {w : List (ι ⊕ ι)} (hw : Valid w)
    (hf : Set.InjOn f (arrows w)) {i j : ι} (hi : i ∈ tails w) (hj : j ∈ tails w) :
    spanEntry (w.map (Sum.map f f)) (f i) (f j) = spanEntry w i j := by
  have hi' : Sum.inl i ∈ w := mem_tails.1 hi
  have hj' : Sum.inl j ∈ w := mem_tails.1 hj
  have key : ∀ x ∈ w, (w.map (Sum.map f f)).idxOf (Sum.map f f x) = w.idxOf x := fun x hx =>
    idxOf_map_of_injOn fun y hy e => map_letter_injOn hf hx hy e
  have k1 := key _ hi'
  have k2 := key _ (hw.inr_mem_iff.2 hi')
  have k3 := key _ (hw.inr_mem_iff.2 hj')
  simp only [Sum.map_inl, Sum.map_inr] at k1 k2 k3
  refine spanEntry_congr ⟨fun e => ?_, fun e => e ▸ rfl⟩ ?_ ?_
  · exact hf (mem_arrows_of_mem_tails hi) (mem_arrows_of_mem_tails hj) e
  · rw [k1, k3]
  · rw [k2, k3]

/-- Exchanging two consecutive tails does not change the matrix of a word. -/
theorem spanEntry_swap_tails {u v : List (ι ⊕ ι)} {a b : ι}
    (h : (u ++ Sum.inl a :: Sum.inl b :: v).Nodup) (i j : ι) :
    spanEntry (u ++ Sum.inl b :: Sum.inl a :: v) i j =
      spanEntry (u ++ Sum.inl a :: Sum.inl b :: v) i j :=
  spanEntry_congr Iff.rfl
    (idxOf_swap_lt_iff h (z := Sum.inr j) (t := Sum.inl i) (by simp) (by simp))
    (idxOf_swap_lt_iff h (z := Sum.inr j) (t := Sum.inr i) (by simp) (by simp))

/-- Reversing an isolated arrow does not change the matrix of a word. -/
theorem spanEntry_swap_kink {u v : List (ι ⊕ ι)} {a : ι}
    (h : (u ++ Sum.inl a :: Sum.inr a :: v).Nodup) (i j : ι) :
    spanEntry (u ++ Sum.inr a :: Sum.inl a :: v) i j =
      spanEntry (u ++ Sum.inl a :: Sum.inr a :: v) i j := by
  by_cases hij : i = j
  · subst hij
    rw [spanEntry_self, spanEntry_self]
  · refine spanEntry_congr Iff.rfl
      (idxOf_swap_lt_iff h (z := Sum.inr j) (t := Sum.inl i) (by simp) ?_)
      (idxOf_swap_lt_iff h (z := Sum.inr j) (t := Sum.inr i) (by simp) (by simp))
    rintro ⟨e1, e2⟩
    exact hij ((Sum.inl.inj e2).trans (Sum.inr.inj e1).symm)

/-- Deleting an arrow does not change the entries of the matrix of a word between the
arrows that are left. -/
theorem spanEntry_deleteArrow {w : List (ι ⊕ ι)} (hw : Valid w) {d i j : ι}
    (hi : i ∈ tails (deleteArrow d w)) (hj : j ∈ tails (deleteArrow d w)) :
    spanEntry (deleteArrow d w) i j = spanEntry w i j := by
  have hv := hw.deleteArrow d
  have hi' : Sum.inl i ∈ deleteArrow d w := mem_tails.1 hi
  have hj' : Sum.inl j ∈ deleteArrow d w := mem_tails.1 hj
  exact spanEntry_congr Iff.rfl (idxOf_filter_lt_iff _ (hv.inr_mem_iff.2 hj') hi')
    (idxOf_filter_lt_iff _ (hv.inr_mem_iff.2 hj') (hv.inr_mem_iff.2 hi'))

/-! ### Juxtaposition -/

/-- Between two arrows of the first of two juxtaposed words, the matrix is that of the first
word. -/
theorem spanEntry_append_left {u : List (ι ⊕ ι)} (v : List (ι ⊕ ι)) {i j : ι}
    (hi : Sum.inl i ∈ u) (hi' : Sum.inr i ∈ u) (hj : Sum.inr j ∈ u) :
    spanEntry (u ++ v) i j = spanEntry u i j := by
  refine spanEntry_congr Iff.rfl ?_ ?_
  · rw [List.idxOf_append_of_mem hi, List.idxOf_append_of_mem hj]
  · rw [List.idxOf_append_of_mem hi', List.idxOf_append_of_mem hj]

/-- Between two arrows of the second of two juxtaposed words, the matrix is that of the
second word. -/
theorem spanEntry_append_right {u : List (ι ⊕ ι)} (v : List (ι ⊕ ι)) {i j : ι}
    (hi : Sum.inl i ∉ u) (hi' : Sum.inr i ∉ u) (hj : Sum.inr j ∉ u) :
    spanEntry (u ++ v) i j = spanEntry v i j := by
  refine spanEntry_congr Iff.rfl ?_ ?_
  · rw [List.idxOf_append_of_notMem hi, List.idxOf_append_of_notMem hj]
    omega
  · rw [List.idxOf_append_of_notMem hi', List.idxOf_append_of_notMem hj]
    omega

/-- The entries of the matrix of two juxtaposed words from an arrow of the first word to an
arrow of the second vanish. -/
theorem spanEntry_append_eq_zero {u : List (ι ⊕ ι)} (v : List (ι ⊕ ι)) {i j : ι}
    (hi : Sum.inl i ∈ u) (hi' : Sum.inr i ∈ u) (hj : Sum.inr j ∉ u) :
    spanEntry (u ++ v) i j = 0 := by
  have hij : i ≠ j := fun e => hj (e ▸ hi')
  have h1 := List.idxOf_lt_length_iff.2 hi
  have h2 := List.idxOf_lt_length_iff.2 hi'
  unfold spanEntry
  rw [if_neg hij, List.idxOf_append_of_mem hi, List.idxOf_append_of_mem hi',
    List.idxOf_append_of_notMem hj, if_neg (by omega), if_neg (by omega), sub_self]

/-! ### The triangle move -/

/-- The position of a letter after two letters have been exchanged throughout a word. -/
theorem idxOf_swapLetters (x y : ι ⊕ ι) (w : List (ι ⊕ ι)) (z : ι ⊕ ι) :
    (swapLetters x y w).idxOf z = w.idxOf (Equiv.swap x y z) := by
  have key := idxOf_map_of_injOn (f := Equiv.swap x y) (l := w) (a := Equiv.swap x y z)
    fun b _ e => (Equiv.swap x y).injective e
  rwa [Equiv.swap_apply_self] at key

/-- Exchanging two consecutive letters throughout a word keeps the order of every other pair
of letters. -/
theorem idxOf_swapLetters_lt_iff {w : List (ι ⊕ ι)} (hw : w.Nodup) {x y : ι ⊕ ι}
    (h : [x, y] <:+: w) {z t : ι ⊕ ι} (hzt : ¬ (z = x ∧ t = y)) (htz : ¬ (z = y ∧ t = x)) :
    (swapLetters x y w).idxOf z < (swapLetters x y w).idxOf t ↔ w.idxOf z < w.idxOf t := by
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
  obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hw
  rw [swapLetters_pair h1 h2 h3 h4]
  exact idxOf_swap_lt_iff hw hzt htz

/-- Two consecutive letters stay consecutive when two other letters are exchanged. -/
theorem infix_swapLetters {w : List (ι ⊕ ι)} {p q x y : ι ⊕ ι} (h : [p, q] <:+: w)
    (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) :
    [p, q] <:+: swapLetters x y w := by
  have key := h.map (Equiv.swap x y)
  simpa [swapLetters, Equiv.swap_apply_of_ne_of_ne hpx hpy,
    Equiv.swap_apply_of_ne_of_ne hqx hqy] using key

/-- The position of a letter after a triangle move. -/
theorem idxOf_triangleSwap (a b c : ι) (w : List (ι ⊕ ι)) (z : ι ⊕ ι) :
    (triangleSwap a b c w).idxOf z = w.idxOf (Equiv.swap (Sum.inr b) (Sum.inr c)
      (Equiv.swap (Sum.inr a) (Sum.inl c) (Equiv.swap (Sum.inl a) (Sum.inl b) z))) := by
  unfold triangleSwap
  rw [idxOf_swapLetters, idxOf_swapLetters, idxOf_swapLetters]

omit [DecidableEq ι] in
/-- The first two and the last two arrows of a triangle of a valid word are different. -/
theorem triangle_ne {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι}
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    a ≠ b ∧ b ≠ c := by
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h1
  have e1 := (nodup_pair hw.nodup).2.2.2.2
  obtain ⟨u', v', e⟩ := pair_infix_iff.1 h3
  have hn := hw.nodup
  rw [e] at hn
  have e2 := (nodup_pair hn).2.2.2.2
  exact ⟨fun e => e1 (e ▸ rfl), fun e => e2 (e ▸ rfl)⟩

/-- A triangle move keeps the order of every pair of letters other than the three pairs that
it exchanges. -/
theorem idxOf_triangleSwap_lt_iff {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) {z t : ι ⊕ ι}
    (k1 : ¬ (z = Sum.inl a ∧ t = Sum.inl b)) (k1' : ¬ (z = Sum.inl b ∧ t = Sum.inl a))
    (k2 : ¬ (z = Sum.inr a ∧ t = Sum.inl c)) (k2' : ¬ (z = Sum.inl c ∧ t = Sum.inr a))
    (k3 : ¬ (z = Sum.inr b ∧ t = Sum.inr c)) (k3' : ¬ (z = Sum.inr c ∧ t = Sum.inr b)) :
    (triangleSwap a b c w).idxOf z < (triangleSwap a b c w).idxOf t ↔
      w.idxOf z < w.idxOf t := by
  obtain ⟨hab, hbc⟩ := triangle_ne hw h1 h3
  have hw1 : Valid (swapLetters (Sum.inr b) (Sum.inr c) w) :=
    hw.swapLetters (h3.subset (by simp)) (h3.subset (by simp))
  have h2' : [Sum.inr a, Sum.inl c] <:+: swapLetters (Sum.inr b) (Sum.inr c) w :=
    infix_swapLetters h2 (by simp [hab]) (by simp [hac]) (by simp) (by simp)
  have hw2 : Valid (swapLetters (Sum.inr a) (Sum.inl c)
      (swapLetters (Sum.inr b) (Sum.inr c) w)) :=
    hw1.swapLetters (h2'.subset (by simp)) (h2'.subset (by simp))
  have h1' : [Sum.inl a, Sum.inl b] <:+: swapLetters (Sum.inr a) (Sum.inl c)
      (swapLetters (Sum.inr b) (Sum.inr c) w) :=
    infix_swapLetters (infix_swapLetters h1 (by simp) (by simp) (by simp) (by simp))
      (by simp) (by simp [hac]) (by simp) (by simp [hbc])
  unfold triangleSwap
  rw [idxOf_swapLetters_lt_iff hw2.nodup h1' k1 k1',
    idxOf_swapLetters_lt_iff hw1.nodup h2' k2 k2', idxOf_swapLetters_lt_iff hw.nodup h3 k3 k3']

/-- A triangle move changes the matrix of a word only in the entries `(c, a)`, `(b, c)` and
`(c, b)`. -/
theorem spanEntry_triangleSwap {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) {i j : ι} (hca : ¬ (i = c ∧ j = a))
    (hbc : ¬ (i = b ∧ j = c)) (hcb : ¬ (i = c ∧ j = b)) :
    spanEntry (triangleSwap a b c w) i j = spanEntry w i j := by
  refine spanEntry_congr Iff.rfl ?_ ?_
  · refine idxOf_triangleSwap_lt_iff hw hac h1 h2 h3 (by simp) (by simp) ?_ (by simp) (by simp)
      (by simp)
    rintro ⟨e1, e2⟩
    exact hca ⟨Sum.inl.inj e2, Sum.inr.inj e1⟩
  · refine idxOf_triangleSwap_lt_iff hw hac h1 h2 h3 (by simp) (by simp) (by simp) (by simp) ?_ ?_
    · rintro ⟨e1, e2⟩
      exact hcb ⟨Sum.inr.inj e2, Sum.inr.inj e1⟩
    · rintro ⟨e1, e2⟩
      exact hbc ⟨Sum.inr.inj e2, Sum.inr.inj e1⟩

/-- The entry `(c, a)` of the matrix of a word drops by one under a triangle move. -/
theorem spanEntry_triangleSwap_ca {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    spanEntry w c a = spanEntry (triangleSwap a b c w) c a + 1 := by
  obtain ⟨hab, hbc⟩ := triangle_ne hw h1 h3
  have e1 : (triangleSwap a b c w).idxOf (Sum.inr a) = w.idxOf (Sum.inl c) := by
    rw [idxOf_triangleSwap]
    simp [Equiv.swap_apply_def]
  have e2 : (triangleSwap a b c w).idxOf (Sum.inl c) = w.idxOf (Sum.inr a) := by
    rw [idxOf_triangleSwap]
    simp [Equiv.swap_apply_def, hac, hab, Ne.symm hac, Ne.symm hbc]
  have e3 := idxOf_succ_of_infix hw.nodup h2
  have e4 := idxOf_triangleSwap_lt_iff hw hac h1 h2 h3 (z := Sum.inr a) (t := Sum.inr c)
    (by simp) (by simp) (by simp) (by simp) (by simp [hab]) (by simp [hac])
  unfold spanEntry
  rw [if_neg (Ne.symm hac), if_neg (Ne.symm hac)]
  simp only [e1, e2, e3]
  split_ifs <;> omega

/-- The entry `(c, b)` of the matrix of a word rises by one under a triangle move. -/
theorem spanEntry_triangleSwap_cb {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    spanEntry (triangleSwap a b c w) c b = spanEntry w c b + 1 := by
  obtain ⟨hab, hbc⟩ := triangle_ne hw h1 h3
  have e1 : (triangleSwap a b c w).idxOf (Sum.inr b) = w.idxOf (Sum.inr c) := by
    rw [idxOf_triangleSwap]
    simp [Equiv.swap_apply_def, Ne.symm hab]
  have e2 : (triangleSwap a b c w).idxOf (Sum.inr c) = w.idxOf (Sum.inr b) := by
    rw [idxOf_triangleSwap]
    simp [Equiv.swap_apply_def, Ne.symm hac]
  have e3 := idxOf_succ_of_infix hw.nodup h3
  have e4 := idxOf_triangleSwap_lt_iff hw hac h1 h2 h3 (z := Sum.inr b) (t := Sum.inl c)
    (by simp) (by simp) (by simp [Ne.symm hab]) (by simp) (by simp) (by simp)
  unfold spanEntry
  rw [if_neg (Ne.symm hbc), if_neg (Ne.symm hbc)]
  simp only [e1, e2, e3]
  split_ifs <;> omega

/-- The entry `(b, c)` of the matrix of a word drops by one under a triangle move. -/
theorem spanEntry_triangleSwap_bc {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    spanEntry (triangleSwap a b c w) b c = spanEntry w b c - 1 := by
  obtain ⟨hab, hbc⟩ := triangle_ne hw h1 h3
  have e1 : (triangleSwap a b c w).idxOf (Sum.inr b) = w.idxOf (Sum.inr c) := by
    rw [idxOf_triangleSwap]
    simp [Equiv.swap_apply_def, Ne.symm hab]
  have e2 : (triangleSwap a b c w).idxOf (Sum.inr c) = w.idxOf (Sum.inr b) := by
    rw [idxOf_triangleSwap]
    simp [Equiv.swap_apply_def, Ne.symm hac]
  have e3 := idxOf_succ_of_infix hw.nodup h3
  have e4 := idxOf_triangleSwap_lt_iff hw hac h1 h2 h3 (z := Sum.inr c) (t := Sum.inl b)
    (by simp) (by simp) (by simp [Ne.symm hac]) (by simp) (by simp) (by simp)
  unfold spanEntry
  rw [if_neg hbc, if_neg hbc]
  simp only [e1, e2, e3]
  split_ifs <;> omega

/-- In the matrix of a word with a triangle `a`, `b`, `c`, the row of `b` is the sum of the
rows of `a` and `c`, away from the columns of the triangle. -/
theorem spanEntry_triangle_row {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι}
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) {j : ι} (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) :
    spanEntry w b j = spanEntry w a j + spanEntry w c j := by
  have e1 := idxOf_succ_of_infix hw.nodup h1
  have e2 := idxOf_succ_of_infix hw.nodup h2
  have e3 := idxOf_succ_of_infix hw.nodup h3
  have n1 : w.idxOf (Sum.inl a) ≠ w.idxOf (Sum.inr j) :=
    (List.idxOf_inj (h1.subset (by simp))).not.2 (by simp)
  have n2 : w.idxOf (Sum.inr a) ≠ w.idxOf (Sum.inr j) :=
    (List.idxOf_inj (h2.subset (by simp))).not.2 (by simp [Ne.symm hja])
  have n3 : w.idxOf (Sum.inr b) ≠ w.idxOf (Sum.inr j) :=
    (List.idxOf_inj (h3.subset (by simp))).not.2 (by simp [Ne.symm hjb])
  unfold spanEntry
  rw [if_neg (Ne.symm hjb), if_neg (Ne.symm hja), if_neg (Ne.symm hjc)]
  simp only [e1, e2, e3]
  split_ifs <;> omega

/-- In the matrix of a word with a triangle `a`, `b`, `c`, the columns of `b` and `c` agree
away from the rows of the triangle. -/
theorem spanEntry_triangle_col {w : List (ι ⊕ ι)} (hw : Valid w) {b c : ι}
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) {i : ι} (hib : i ≠ b) (hic : i ≠ c) :
    spanEntry w i b = spanEntry w i c := by
  have e3 := idxOf_succ_of_infix hw.nodup h3
  have n1 : w.idxOf (Sum.inr c) ≠ w.idxOf (Sum.inl i) :=
    (List.idxOf_inj (h3.subset (by simp))).not.2 (by simp)
  have n2 : w.idxOf (Sum.inr c) ≠ w.idxOf (Sum.inr i) :=
    (List.idxOf_inj (h3.subset (by simp))).not.2 (by simp [Ne.symm hic])
  unfold spanEntry
  rw [if_neg hib, if_neg hic]
  simp only [e3]
  split_ifs <;> omega

/-- The entries of the matrix of a word between the three arrows of a triangle. -/
theorem spanEntry_triangle {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    spanEntry w a c = spanEntry w b c - spanEntry w c b - 1 := by
  obtain ⟨hab, hbc⟩ := triangle_ne hw h1 h3
  have e1 := idxOf_succ_of_infix hw.nodup h1
  have e2 := idxOf_succ_of_infix hw.nodup h2
  have e3 := idxOf_succ_of_infix hw.nodup h3
  have n1 : w.idxOf (Sum.inl a) ≠ w.idxOf (Sum.inr c) :=
    (List.idxOf_inj (h1.subset (by simp))).not.2 (by simp)
  have n2 : w.idxOf (Sum.inr a) ≠ w.idxOf (Sum.inr c) :=
    (List.idxOf_inj (h2.subset (by simp))).not.2 (by simp [hac])
  have n3 : w.idxOf (Sum.inr a) ≠ w.idxOf (Sum.inr b) :=
    (List.idxOf_inj (h2.subset (by simp))).not.2 (by simp [hab])
  unfold spanEntry
  rw [if_neg hac, if_neg hbc, if_neg (Ne.symm hbc)]
  simp only [e1, e2, e3]
  split_ifs <;> omega

open Finset

/-! ### The weight of a word -/

/-- The weight of a word does not depend on the names of its arrows. -/
theorem wordWeight_map (f : ι → κ) {w : List (ι ⊕ ι)} (hw : Valid w)
    (hf : Set.InjOn f (arrows w)) : wordWeight (w.map (Sum.map f f)) = wordWeight w := by
  unfold wordWeight
  have e : ((tails w).map f).toFinset = (tails w).toFinset.image f := by
    ext k
    simp
  have hinj : Set.InjOn f ((tails w).toFinset : Set ι) := fun i hi j hj e =>
    hf (mem_arrows_of_mem_tails (List.mem_toFinset.1 hi))
      (mem_arrows_of_mem_tails (List.mem_toFinset.1 hj)) e
  rw [tails_map, e, cycleSum_image hinj]
  refine cycleSum_congr fun i hi j hj => ?_
  rw [spanEntry_map f hw hf (List.mem_toFinset.1 hi) (List.mem_toFinset.1 hj)]

/-- The weight respects the TC relation. -/
theorem wordWeight_swap_tails {u v : List (ι ⊕ ι)} {a b : ι}
    (h : Valid (u ++ Sum.inl a :: Sum.inl b :: v)) :
    wordWeight (u ++ Sum.inl a :: Sum.inl b :: v) =
      wordWeight (u ++ Sum.inl b :: Sum.inl a :: v) := by
  unfold wordWeight
  have e : (tails (u ++ Sum.inl b :: Sum.inl a :: v)).toFinset =
      (tails (u ++ Sum.inl a :: Sum.inl b :: v)).toFinset := by
    ext i
    simp [or_left_comm]
  rw [e]
  refine cycleSum_congr fun i _ j _ => ?_
  rw [spanEntry_swap_tails h.nodup]

/-- The weight respects the RI relation. -/
theorem wordWeight_swap_kink {u v : List (ι ⊕ ι)} {a : ι}
    (h : Valid (u ++ Sum.inl a :: Sum.inr a :: v)) :
    wordWeight (u ++ Sum.inl a :: Sum.inr a :: v) =
      wordWeight (u ++ Sum.inr a :: Sum.inl a :: v) := by
  unfold wordWeight
  have e : (tails (u ++ Sum.inr a :: Sum.inl a :: v)).toFinset =
      (tails (u ++ Sum.inl a :: Sum.inr a :: v)).toFinset := by
    ext i
    simp
  rw [e]
  refine cycleSum_congr fun i _ j _ => ?_
  rw [spanEntry_swap_kink h.nodup]

/-- The weight of a word followed by a word with other arrows is the product of the
weights. -/
theorem wordWeight_append {u v : List (ι ⊕ ι)} (hu : Valid u) (_hv : Valid v)
    (hd : Disjoint (arrows u) (arrows v)) :
    wordWeight (u ++ v) = wordWeight u * wordWeight v := by
  unfold wordWeight
  have hU : ∀ i ∈ (tails u).toFinset, Sum.inl i ∈ u ∧ Sum.inr i ∈ u := fun i hi => by
    have := mem_tails.1 (List.mem_toFinset.1 hi)
    exact ⟨this, hu.inr_mem_iff.2 this⟩
  have hV : ∀ i ∈ (tails v).toFinset, Sum.inl i ∉ u ∧ Sum.inr i ∉ u := fun i hi => by
    have h1 := mem_tails.1 (List.mem_toFinset.1 hi)
    have h2 : i ∉ arrows u := fun h => Set.disjoint_left.1 hd h (Or.inl h1)
    exact ⟨fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
  have hdis : Disjoint (tails u).toFinset (tails v).toFinset :=
    Finset.disjoint_left.2 fun i hi hi' => (hV i hi').1 (hU i hi).1
  rw [tails_append, List.toFinset_append, cycleSum_union _ hdis]
  · congr 1
    · refine cycleSum_congr fun i hi j hj => ?_
      rw [spanEntry_append_left v (hU i hi).1 (hU i hi).2 (hU j hj).2]
    · refine cycleSum_congr fun i hi j hj => ?_
      rw [spanEntry_append_right v (hV i hi).1 (hV i hi).2 (hV j hj).2]
  · intro i hi j hj
    rw [spanEntry_append_eq_zero v (hU i hi).1 (hU i hi).2 (hV j hj).2, Int.cast_zero]

/-- The weight of a word with an arrow deleted, from the matrix of the whole word. -/
theorem wordWeight_deleteArrow {w : List (ι ⊕ ι)} (hw : Valid w) (d : ι) :
    wordWeight (deleteArrow d w) = cycleSum (fun n => MvPolynomial.X (n - 1))
      (fun i j => ((spanEntry w i j : ℤ) : MvPolynomial ℕ ℚ)) ((tails w).toFinset.erase d) := by
  unfold wordWeight
  have e : (tails (deleteArrow d w)).toFinset = (tails w).toFinset.erase d := by
    ext k
    simp [tails_deleteArrow, and_comm]
  rw [← e]
  refine cycleSum_congr fun i hi j hj => ?_
  rw [spanEntry_deleteArrow hw (List.mem_toFinset.1 hi) (List.mem_toFinset.1 hj)]

/-- The weight respects the 6T relation. -/
theorem wordWeight_sixTerm {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    wordWeight (deleteArrow c w) + wordWeight (deleteArrow b w) + wordWeight (deleteArrow a w) =
      wordWeight (deleteArrow c (triangleSwap a b c w)) +
        wordWeight (deleteArrow b (triangleSwap a b c w)) +
          wordWeight (deleteArrow a (triangleSwap a b c w)) := by
  obtain ⟨hab, hbc⟩ := triangle_ne hw h1 h3
  have ha : a ∈ tails w := mem_tails.2 (h1.subset (by simp))
  have hb : b ∈ tails w := mem_tails.2 (h1.subset (by simp))
  have hc : c ∈ tails w := mem_tails.2 (h2.subset (by simp))
  have hv' := hw.triangleSwap ha hb hc
  have hT : (tails (triangleSwap a b c w)).toFinset = (tails w).toFinset :=
    List.toFinset_eq_of_perm _ _ (WKnot.Perm.tails (triangleSwap_perm hw ha hb hc))
  rw [wordWeight_deleteArrow hw, wordWeight_deleteArrow hw, wordWeight_deleteArrow hw,
    wordWeight_deleteArrow hv', wordWeight_deleteArrow hv', wordWeight_deleteArrow hv', hT]
  have L := @spanEntry_triangleSwap _ _ _ hw _ _ _ hac h1 h2 h3
  have haT : a ∈ (tails w).toFinset.erase b := Finset.mem_erase.2 ⟨hab, List.mem_toFinset.2 ha⟩
  have hcT : c ∈ (tails w).toFinset.erase b :=
    Finset.mem_erase.2 ⟨Ne.symm hbc, List.mem_toFinset.2 hc⟩
  have hU : ∀ i ∈ (tails w).toFinset.erase b, i ≠ b := fun i hi => (Finset.mem_erase.1 hi).1
  -- the two terms without `c` agree
  have ec : cycleSum (fun n => MvPolynomial.X (n - 1))
      (fun i j => ((spanEntry w i j : ℤ) : MvPolynomial ℕ ℚ)) ((tails w).toFinset.erase c) =
      cycleSum (fun n => MvPolynomial.X (n - 1))
        (fun i j => ((spanEntry (triangleSwap a b c w) i j : ℤ) : MvPolynomial ℕ ℚ))
        ((tails w).toFinset.erase c) := by
    refine cycleSum_congr fun i hi j hj => ?_
    rw [L (fun h => (Finset.mem_erase.1 hi).1 h.1) (fun h => (Finset.mem_erase.1 hj).1 h.2)
      fun h => (Finset.mem_erase.1 hi).1 h.1]
  -- in the two terms without `a`, the arrow `b` is renamed `a`
  have fa : (if a = a then b else a) = b := if_pos rfl
  have fne : ∀ i : ι, i ≠ a → (if i = a then b else i) = i := fun i h => if_neg h
  have hf : Set.InjOn (fun i : ι => if i = a then b else i)
      ((tails w).toFinset.erase b : Finset ι) := by
    intro i hi j hj e
    have hi' := hU i hi
    have hj' := hU j hj
    by_cases hia : i = a <;> by_cases hja : j = a
    · rw [hia, hja]
    · simp only [if_pos hia, if_neg hja] at e
      exact absurd e.symm hj'
    · simp only [if_neg hia, if_pos hja] at e
      exact absurd e hi'
    · simpa only [if_neg hia, if_neg hja] using e
  have him : ((tails w).toFinset.erase b).image (fun i : ι => if i = a then b else i) =
      (tails w).toFinset.erase a := by
    ext k
    simp only [Finset.mem_image, Finset.mem_erase, List.mem_toFinset]
    constructor
    · rintro ⟨i, ⟨hib, hi⟩, rfl⟩
      by_cases hia : i = a
      · rw [if_pos hia]
        exact ⟨Ne.symm hab, hb⟩
      · rw [if_neg hia]
        exact ⟨hia, hi⟩
    · rintro ⟨hka, hk⟩
      by_cases hkb : k = b
      · exact ⟨a, ⟨hab, ha⟩, by rw [if_pos rfl, hkb]⟩
      · exact ⟨k, ⟨hkb, hk⟩, if_neg hka⟩
  have ea : ∀ w₀ : List (ι ⊕ ι), cycleSum (fun n => MvPolynomial.X (n - 1))
      (fun i j => ((spanEntry w₀ i j : ℤ) : MvPolynomial ℕ ℚ)) ((tails w).toFinset.erase a) =
      cycleSum (fun n => MvPolynomial.X (n - 1))
        (fun i j => ((spanEntry w₀ (if i = a then b else i) (if j = a then b else j) : ℤ) :
          MvPolynomial ℕ ℚ)) ((tails w).toFinset.erase b) := fun w₀ => by
    rw [← him, cycleSum_image hf]
  -- the head of `a` slides over the tail of `c`
  have key := cycleSum_headSlide (fun n => (MvPolynomial.X (n - 1) : MvPolynomial ℕ ℚ))
    (B₁ := fun i j => ((spanEntry w i j : ℤ) : MvPolynomial ℕ ℚ))
    (B₁' := fun i j => ((spanEntry (triangleSwap a b c w) i j : ℤ) : MvPolynomial ℕ ℚ))
    (B₂ := fun i j => ((spanEntry (triangleSwap a b c w) (if i = a then b else i)
      (if j = a then b else j) : ℤ) : MvPolynomial ℕ ℚ))
    (B₂' := fun i j => ((spanEntry w (if i = a then b else i) (if j = a then b else j) : ℤ) :
      MvPolynomial ℕ ℚ)) haT hcT hac
    (fun i hi j hj h => by
      rw [L h (fun h' => hU i hi h'.1) fun h' => hU j hj h'.2])
    (by rw [spanEntry_triangleSwap_ca hw hac h1 h2 h3]; push_cast; rfl)
    (fun i hi j hj h h' => by
      have hi' := hU i hi
      have hj' := hU j hj
      by_cases hia : i = a <;> by_cases hja : j = a
      · rw [hia, hja, fa, L (fun k => hbc k.1) (fun k => hbc k.2) fun k => hbc k.1]
      · rw [hia, fa, fne j hja, L (fun k => hbc k.1) (fun k => h' ⟨hia, k.2⟩)
          fun k => hbc k.1]
      · rw [hja, fa, fne i hia, L (fun k => hab k.2.symm) (fun k => hbc k.2)
          fun k => h ⟨k.1, hja⟩]
      · rw [fne i hia, fne j hja, L (fun k => hja k.2) (fun k => hi' k.1) fun k => hj' k.2])
    (by
      rw [fa, fne c (Ne.symm hac), spanEntry_triangleSwap_cb hw hac h1 h2 h3]; push_cast; rfl)
    (by
      rw [fa, fne c (Ne.symm hac), spanEntry_triangleSwap_bc hw hac h1 h2 h3]; push_cast; rfl)
    (fun i hi j hj hia hic hja hjc => by
      rw [fne i hia, fne j hja, L (fun k => hic k.1) (fun k => hjc k.2) fun k => hic k.1])
    (fun j hj hja hjc => by
      rw [fa, fne j hja, L (fun k => hbc k.1) (fun k => hjc k.2) (fun k => hbc k.1),
        spanEntry_triangle_row hw h1 h2 h3 hja (hU j hj) hjc]
      push_cast
      rfl)
    (fun j hj hja hjc => by
      rw [fne c (Ne.symm hac), fne j hja, L (fun k => hja k.2) (fun k => hjc k.2)
        fun k => hU j hj k.2])
    (fun i hi hia hic => by
      rw [fa, fne i hia, L (fun k => hic k.1) (fun k => hbc k.2) (fun k => hic k.1),
        spanEntry_triangle_col hw h3 (hU i hi) hic])
    (fun i hi hia hic => by
      rw [fne c (Ne.symm hac), fne i hia, L (fun k => hic k.1) (fun k => hU i hi k.1)
        fun k => hic k.1])
    (by
      rw [fa, fne c (Ne.symm hac), spanEntry_triangleSwap_cb hw hac h1 h2 h3,
        spanEntry_triangleSwap_bc hw hac h1 h2 h3, spanEntry_triangle hw hac h1 h2 h3]
      push_cast
      ring)
  rw [ec, ea w, ea (triangleSwap a b c w)]
  linear_combination key

end WKnot
