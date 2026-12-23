import Canon.Lemmas.WKnot.CableMatrix
import Canon.Lemmas.WKnot.WordWeight
import Canon.WKnot.Expansion
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.ArrowClass
import Canon.Lemmas.WKnot.WeightInvariance

/-!
# The weight of a cabled word of a Gauss diagram

The matrix of the word in which every crossing of a long Gauss diagram is replaced by
parallel arrows is the cabled matrix of the span matrix and the directions of the diagram.
-/

namespace WKnot

open Finset

/-! ### Positions in a word obtained by substitution -/

section Position

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Different letters of a word stand at different places. -/
theorem idxOf_ne_of_ne {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x y : α} (hx : x ∈ l)
    (hxy : x ≠ y) : l.idxOf x ≠ l.idxOf y := fun h => hxy ((List.idxOf_inj hx).1 h)

/-- Renaming the arrows of a word, injectively on its arrows, keeps the places of the
letters. -/
theorem idxOf_map_letter {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w))
    {x : ι ⊕ ι} (hx : x ∈ w) :
    (w.map (Sum.map f f)).idxOf (Sum.map f f x) = w.idxOf x :=
  idxOf_map_of_injOn fun _ hb h => map_letter_injOn hf hx hb h

/-- The order of two letters in the word in which every letter `z` is replaced by the block
`φ z 0, …, φ z (n z - 1)`, for an injective `φ`: letters from the blocks of different letters
stand in the order of these, and letters from one block in the order of their numbers. -/
theorem idxOf_flatMap_range_lt_iff (n : ι ⊕ ι → ℕ) (φ : ι ⊕ ι → ℕ → κ ⊕ κ)
    (hφ : ∀ x y c e, φ x c = φ y e → x = y ∧ c = e) {w : List (ι ⊕ ι)} {x y : ι ⊕ ι}
    (hx : x ∈ w) (hy : y ∈ w) {c e : ℕ} (hc : c < n x) (he : e < n y) :
    (w.flatMap fun z => (List.range (n z)).map (φ z)).idxOf (φ x c) <
        (w.flatMap fun z => (List.range (n z)).map (φ z)).idxOf (φ y e) ↔
      w.idxOf x < w.idxOf y ∨ (x = y ∧ c < e) := by
  have hmem : ∀ {x z : ι ⊕ ι} {c : ℕ},
      φ x c ∈ (List.range (n z)).map (φ z) ↔ x = z ∧ c < n z := by
    intro x z c
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨rfl, rfl⟩ := hφ _ _ _ _ h
      exact ⟨rfl, List.mem_range.1 he⟩
    · rintro ⟨rfl, hc⟩
      exact ⟨c, List.mem_range.2 hc, rfl⟩
  have hself : ∀ (z : ι ⊕ ι) {c : ℕ}, c < n z →
      ((List.range (n z)).map (φ z)).idxOf (φ z c) = c := by
    intro z c hc
    rw [idxOf_map_of_injOn fun b _ h => (hφ _ _ _ _ h).2]
    exact idxOf_range hc
  induction w with
  | nil => simp at hx
  | cons z w ih =>
    rw [List.flatMap_cons]
    by_cases hxz : x = z
    · subst hxz
      rw [List.idxOf_append_of_mem (hmem.2 ⟨rfl, hc⟩), hself x hc, List.idxOf_cons_self]
      by_cases hyz : y = x
      · subst hyz
        rw [List.idxOf_append_of_mem (hmem.2 ⟨rfl, he⟩), hself y he, List.idxOf_cons_self]
        simp
      · rw [List.idxOf_append_of_notMem fun h => hyz (hmem.1 h).1, List.length_map,
          List.length_range, List.idxOf_cons_ne _ (Ne.symm hyz)]
        constructor
        · intro _; exact Or.inl (Nat.succ_pos _)
        · intro _; omega
    · rw [List.idxOf_append_of_notMem fun h => hxz (hmem.1 h).1, List.length_map,
        List.length_range, List.idxOf_cons_ne _ (Ne.symm hxz)]
      by_cases hyz : y = z
      · subst hyz
        rw [List.idxOf_append_of_mem (hmem.2 ⟨rfl, he⟩), hself y he, List.idxOf_cons_self]
        constructor
        · intro h; omega
        · rintro (h | ⟨h, -⟩)
          · omega
          · exact absurd h hxz
      · have hx' : x ∈ w := (List.mem_cons.1 hx).resolve_left hxz
        have hy' : y ∈ w := (List.mem_cons.1 hy).resolve_left hyz
        rw [List.idxOf_append_of_notMem fun h => hyz (hmem.1 h).1, List.length_map,
          List.length_range, List.idxOf_cons_ne _ (Ne.symm hyz), Nat.add_lt_add_iff_left,
          Nat.succ_lt_succ_iff]
        exact ih hx' hy'

end Position

/-! ### The matrix of a cabled word -/

section Cable

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- A copy of a letter determines the letter and the number of the copy. -/
theorem copy_eq_copy_iff {x y : ι ⊕ ι} {c e : ℕ} :
    Sum.map (fun a => (a, c)) (fun a => (a, c)) x =
        Sum.map (fun a => (a, e)) (fun a => (a, e)) y ↔ x = y ∧ c = e := by
  cases x <;> cases y <;> simp

/-- The entry of the matrix of a cabled word between copies of two different arrows is the
entry of the matrix of the word. -/
theorem spanEntry_cable_of_ne (k : ι → ℕ) {w : List (ι ⊕ ι)} {a b : ι} (hab : a ≠ b)
    (hal : Sum.inl a ∈ w) (har : Sum.inr a ∈ w) (hbr : Sum.inr b ∈ w) {c e : ℕ}
    (hc : c < k a) (he : e < k b) :
    spanEntry (cable k w) (a, c) (b, e) = spanEntry w a b := by
  have key := @idxOf_flatMap_range_lt_iff ι (ι × ℕ) _ _ (fun z => k (arrowOf z))
    (fun z c => Sum.map (fun a => (a, c)) (fun a => (a, c)) z)
    (fun _ _ _ _ h => copy_eq_copy_iff.1 h) w
  unfold spanEntry
  rw [if_neg fun h => hab (Prod.mk.inj h).1, if_neg hab]
  congr 1
  · exact if_congr ((key hbr hal (c := e) (e := c) he hc).trans (by simp)) rfl rfl
  · exact if_congr ((key hbr har (c := e) (e := c) he hc).trans (by simp [hab.symm])) rfl
      rfl

/-- The entry of the matrix of a cabled word between two different copies of one arrow. -/
theorem spanEntry_cable_self (k : ι → ℕ) {w : List (ι ⊕ ι)} {a : ι} (hal : Sum.inl a ∈ w)
    (har : Sum.inr a ∈ w) {c e : ℕ} (hc : c < k a) (he : e < k a) (hce : c ≠ e) :
    spanEntry (cable k w) (a, c) (a, e) =
      (if w.idxOf (Sum.inr a) < w.idxOf (Sum.inl a) then 1 else 0) -
        if e < c then 1 else 0 := by
  have key := @idxOf_flatMap_range_lt_iff ι (ι × ℕ) _ _ (fun z => k (arrowOf z))
    (fun z c => Sum.map (fun a => (a, c)) (fun a => (a, c)) z)
    (fun _ _ _ _ h => copy_eq_copy_iff.1 h) w
  unfold spanEntry
  rw [if_neg fun h => hce (Prod.mk.inj h).2]
  congr 1
  · exact if_congr ((key har hal (c := e) (e := c) he hc).trans (by simp)) rfl rfl
  · exact if_congr ((key har har (c := e) (e := c) he hc).trans (by simp)) rfl rfl

end Cable

namespace LongGaussDiagram

/-- The lower strand of a crossing is not within its own span. -/
theorem spanMatrix_apply_self (K : LongGaussDiagram) (i : Fin K.crossings) :
    K.spanMatrix i i = 0 := by
  simp [spanMatrix, InSpan]

/-- The direction of a crossing is `1` or `-1`. -/
theorem direction_eq (K : LongGaussDiagram) (i : ℕ) :
    K.direction i = 1 ∨ K.direction i = -1 := by
  unfold direction
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign of a crossing is the sign of its arrow. -/
theorem sign_eq_arrowAt (K : LongGaussDiagram) {i : ℕ} (hi : i < K.crossings) :
    K.sign i = (((K.arrowAt i).2 : ℤˣ) : ℤ) :=
  K.sign_fst (K.arrowAt_mem hi)

/-- The sign of a crossing is `1` or `-1`. -/
theorem sign_eq (K : LongGaussDiagram) (i : Fin K.crossings) :
    K.sign i = 1 ∨ K.sign i = -1 := by
  rw [K.sign_eq_arrowAt i.2]
  rcases Int.units_eq_one_or (K.arrowAt i).2 with e | e <;> simp [e]

/-- The arrows of a diagram in the order of their tails. -/
theorem tails_word_eq (K : LongGaussDiagram) :
    tails K.word = (List.range K.crossings).map K.arrowAt := by
  have h1 : (tails K.word).map (fun a => K.arrowAt a.1) = tails K.word := by
    conv_rhs => rw [← List.map_id (tails K.word)]
    exact List.map_congr_left fun a ha => K.arrowAt_fst ha
  have h2 : (tails K.word).map (fun a => K.arrowAt a.1) =
      ((tails K.word).map Prod.fst).map K.arrowAt := by
    rw [List.map_map]
    rfl
  rw [← h1, h2, K.isGaussWord.1]
  rfl

/-- The self-linking number of a diagram is the sum of the signs of its crossings. -/
theorem selfLinking_eq_sum (K : LongGaussDiagram) :
    K.selfLinking = ∑ i : Fin K.crossings, K.sign i := by
  unfold selfLinking
  rw [K.tails_word_eq, List.map_map, ← Finset.sum_range (fun i => K.sign i),
    ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  exact (K.sign_eq_arrowAt (List.mem_range.1 hi)).symm

/-- The arrows of a diagram are the pairs of a crossing and its sign. -/
theorem toFinset_tails_word (K : LongGaussDiagram) :
    (tails K.word).toFinset =
      (univ : Finset (Fin K.crossings)).image fun i : Fin K.crossings => K.arrowAt i := by
  ext a
  rw [K.tails_word_eq, List.mem_toFinset, List.mem_map, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, List.mem_range.1 hi⟩, mem_univ _, rfl⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, List.mem_range.2 i.2, rfl⟩

/-- The first components are injective on the arrows of a diagram. -/
theorem fst_injOn_arrows_word (K : LongGaussDiagram) :
    Set.InjOn (Prod.fst : ℕ × ℤˣ → ℕ) (arrows K.word) := fun a ha b hb e =>
  K.fst_injOn_tails_word a (K.valid_word.mem_arrows_iff.1 ha) b
    (K.valid_word.mem_arrows_iff.1 hb) e

/-- The over and the under passage of a crossing are at different places. -/
theorem position_inl_ne_inr (K : LongGaussDiagram) {i : ℕ} (hi : i < K.crossings) :
    K.position (Sum.inl i) ≠ K.position (Sum.inr i) :=
  idxOf_ne_of_ne (List.mem_map_of_mem (f := Sum.map Prod.fst Prod.fst)
    (mem_tails.1 (K.arrowAt_mem hi))) (by simp)

/-- The under passages of different crossings are at different places. -/
theorem position_inr_ne_inr (K : LongGaussDiagram) {i j : ℕ} (hj : j < K.crossings)
    (hij : i ≠ j) : K.position (Sum.inr j) ≠ K.position (Sum.inr i) :=
  idxOf_ne_of_ne (List.mem_map_of_mem (f := Sum.map Prod.fst Prod.fst)
    (K.valid_word.inr_mem_iff.2 (mem_tails.1 (K.arrowAt_mem hj)))) (by simpa using Ne.symm hij)

/-- An under passage and an over passage are at different places. -/
theorem position_inr_ne_inl (K : LongGaussDiagram) {i j : ℕ} (hj : j < K.crossings) :
    K.position (Sum.inr j) ≠ K.position (Sum.inl i) :=
  idxOf_ne_of_ne (List.mem_map_of_mem (f := Sum.map Prod.fst Prod.fst)
    (K.valid_word.inr_mem_iff.2 (mem_tails.1 (K.arrowAt_mem hj)))) (by simp)

/-- The entries of the matrix of a diagram between two different crossings: minus the
direction of the first crossing if the lower strand of the second is within the span of the
first, and `0` otherwise. -/
theorem spanEntry_word (K : LongGaussDiagram) {i j : Fin K.crossings} (hij : i ≠ j) :
    spanEntry K.word (K.arrowAt i) (K.arrowAt j) = -(K.direction i * K.spanMatrix i j) := by
  have hne : K.arrowAt i ≠ K.arrowAt j := fun h => hij (Fin.ext (K.arrowAt_injective h))
  have hil : Sum.inl (K.arrowAt i) ∈ K.word := mem_tails.1 (K.arrowAt_mem i.2)
  have hir : Sum.inr (K.arrowAt i) ∈ K.word := K.valid_word.inr_mem_iff.2 hil
  have hjr : Sum.inr (K.arrowAt j) ∈ K.word :=
    K.valid_word.inr_mem_iff.2 (mem_tails.1 (K.arrowAt_mem j.2))
  have e1 : K.position (Sum.inl (i : ℕ)) = _ := idxOf_map_letter K.fst_injOn_arrows_word hil
  have e2 : K.position (Sum.inr (i : ℕ)) = _ := idxOf_map_letter K.fst_injOn_arrows_word hir
  have e3 : K.position (Sum.inr (j : ℕ)) = _ := idxOf_map_letter K.fst_injOn_arrows_word hjr
  have n1 := K.position_inl_ne_inr i.2
  have n2 := K.position_inr_ne_inl (i := i) j.2
  have n3 := K.position_inr_ne_inr j.2 (fun h => hij (Fin.ext h))
  have hT : K.spanMatrix i j = if K.InSpan i j then 1 else 0 := rfl
  unfold spanEntry direction
  rw [if_neg hne, ← e1, ← e2, ← e3, hT]
  by_cases hS : K.InSpan i j
  · rw [if_pos hS]
    unfold InSpan at hS
    generalize K.position (Sum.inl (i : ℕ)) = pT at n1 n2 hS ⊢
    generalize K.position (Sum.inr (i : ℕ)) = pH at n1 n3 hS ⊢
    generalize K.position (Sum.inr (j : ℕ)) = q at n2 n3 hS ⊢
    split_ifs <;> omega
  · rw [if_neg hS]
    unfold InSpan at hS
    generalize K.position (Sum.inl (i : ℕ)) = pT at n1 n2 hS ⊢
    generalize K.position (Sum.inr (i : ℕ)) = pH at n1 n3 hS ⊢
    generalize K.position (Sum.inr (j : ℕ)) = q at n2 n3 hS ⊢
    split_ifs <;> omega

/-- The entries of the matrix of the cabled word of a diagram are those of the cabled matrix
of its span matrix and its directions. -/
theorem spanEntry_cable_word (K : LongGaussDiagram) (k : ℕ × ℤˣ → ℕ) {i j : Fin K.crossings}
    {c e : ℕ} (hc : c < k (K.arrowAt i)) (he : e < k (K.arrowAt j)) :
    spanEntry (cable k K.word) (K.arrowAt i, c) (K.arrowAt j, e) =
      cableMatrix (fun i j => K.spanMatrix i j) (fun i : Fin K.crossings => K.direction i)
        (i, c) (j, e) := by
  have hil : Sum.inl (K.arrowAt i) ∈ K.word := mem_tails.1 (K.arrowAt_mem i.2)
  have hir : Sum.inr (K.arrowAt i) ∈ K.word := K.valid_word.inr_mem_iff.2 hil
  have hjr : Sum.inr (K.arrowAt j) ∈ K.word :=
    K.valid_word.inr_mem_iff.2 (mem_tails.1 (K.arrowAt_mem j.2))
  by_cases hij : i = j
  · subst hij
    by_cases hce : c = e
    · subst hce
      simp [spanEntry, cableMatrix]
    · have e1 : K.position (Sum.inl (i : ℕ)) = _ := idxOf_map_letter K.fst_injOn_arrows_word hil
      have e2 : K.position (Sum.inr (i : ℕ)) = _ := idxOf_map_letter K.fst_injOn_arrows_word hir
      have n1 := K.position_inl_ne_inr i.2
      have hM : cableMatrix (fun i j => K.spanMatrix i j)
          (fun i : Fin K.crossings => K.direction i) (i, c) (i, e) =
            -(K.direction i * if K.direction i = 1 then (if e < c then 1 else 0)
              else if c < e then 1 else 0) := by
        unfold cableMatrix cableSpan
        rw [if_neg fun h => hce (Prod.mk.inj h).2, if_pos rfl]
      rw [spanEntry_cable_self k hil hir hc he hce, ← e1, ← e2, hM]
      by_cases hlt : K.position (Sum.inl (i : ℕ)) < K.position (Sum.inr (i : ℕ))
      · have hd : K.direction i = 1 := if_pos hlt
        rw [hd, if_pos rfl, if_neg (not_lt.2 hlt.le)]
        ring
      · have hd : K.direction i = -1 := if_neg hlt
        rw [hd, if_neg (show ¬((-1 : ℤ) = 1) by decide),
          if_pos (lt_of_le_of_ne (not_lt.1 hlt) n1.symm)]
        split_ifs <;> omega
  · have hne : K.arrowAt i ≠ K.arrowAt j := fun h => hij (Fin.ext (K.arrowAt_injective h))
    rw [spanEntry_cable_of_ne k hne hil hir hjr hc he, K.spanEntry_word hij]
    unfold cableMatrix cableSpan
    rw [if_neg fun h => hij (Prod.mk.inj h).1, if_neg hij]

/-- The weight of the word of a diagram with `k a` parallel arrows at every crossing `a`:
the sum over permutations of the cabled matrix of the diagram on the copies `(i, c)` with
`c < k (K.arrowAt i)`. -/
theorem wordWeight_cable (K : LongGaussDiagram) (k : ℕ × ℤˣ → ℕ) :
    wordWeight (cable k K.word) =
      cycleSum (fun n => MvPolynomial.X (n - 1))
        (fun p q => ((cableMatrix (fun i j => K.spanMatrix i j)
          (fun i : Fin K.crossings => K.direction i) p q : ℤ) : MvPolynomial ℕ ℚ))
        ((univ : Finset (Fin K.crossings)).biUnion fun i =>
          (range (k (K.arrowAt i))).image fun c => (i, c)) := by
  have hU : (tails (cable k K.word)).toFinset =
      ((univ : Finset (Fin K.crossings)).biUnion fun i =>
        (range (k (K.arrowAt i))).image fun c => (i, c)).image
          fun p : Fin K.crossings × ℕ => (K.arrowAt p.1, p.2) := by
    ext p
    rw [show cable k K.word = K.word.flatMap (cableBlock k) from rfl, tails_flatMap_cableBlock,
      K.tails_word_eq, List.mem_toFinset, List.mem_flatMap, mem_image]
    constructor
    · rintro ⟨a, ha, hp⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
      exact ⟨(⟨i, List.mem_range.1 hi⟩, c), mem_biUnion.2 ⟨⟨i, List.mem_range.1 hi⟩, mem_univ _,
        mem_image.2 ⟨c, mem_range.2 (List.mem_range.1 hc), rfl⟩⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, -, hq⟩ := mem_biUnion.1 hq
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hq
      exact ⟨K.arrowAt i, List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩,
        List.mem_map.2 ⟨c, List.mem_range.2 (mem_range.1 hc), rfl⟩⟩
  have hinj : Set.InjOn (fun p : Fin K.crossings × ℕ => (K.arrowAt p.1, p.2))
      ((univ : Finset (Fin K.crossings)).biUnion fun i =>
        (range (k (K.arrowAt i))).image fun c => (i, c) : Finset (Fin K.crossings × ℕ)) :=
    fun p _ q _ h => Prod.ext (Fin.ext (K.arrowAt_injective (Prod.mk.inj h).1)) (Prod.mk.inj h).2
  unfold wordWeight
  rw [hU, cycleSum_image hinj]
  refine cycleSum_congr fun p hp q hq => ?_
  obtain ⟨i, -, hp⟩ := mem_biUnion.1 hp
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
  obtain ⟨j, -, hq⟩ := mem_biUnion.1 hq
  obtain ⟨e, he, rfl⟩ := mem_image.1 hq
  exact congrArg _ (K.spanEntry_cable_word k (mem_range.1 hc) (mem_range.1 he))

end LongGaussDiagram

end WKnot
