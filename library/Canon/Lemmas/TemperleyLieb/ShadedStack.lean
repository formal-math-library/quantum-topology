/-
Stacking with two kinds of closed loops: the laws of `TemperleyLiebB.Diagram.shadedLoops`.
-/
import Canon.TemperleyLieb.ShadedCompose
import Canon.Lemmas.TemperleyLieb.Valid
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.Count
import Mathlib.Data.ZMod.Basic

/-!
# Stacking with two kinds of closed loops

`Diagram.shadedLoops a b` splits the closed loops of a stacking into two kinds by the parity of
the middle point at which each loop closes. This file proves that the split is a property of the
loops and not of the order in which the middle points are joined:

* `Diagram.shadedLoops_fst_add_snd`: the two counts add up to `Diagram.loops`;
* `Diagram.evenArcs`: the number of arcs of a diagram whose first end, along the boundary, is at
  an even position, and `Diagram.shadedLoops_add_evenArcs`: the difference of the two counts is
  given by this number for the two diagrams and for their composite;
* `Diagram.shadedLoops_assoc`, `shadedCompose_assoc`, `shadedCompose_id_left`,
  `shadedCompose_id_right`: composition with two loop values is associative and unital.
-/

namespace TemperleyLiebB

section Fold

variable {W : Type*} [DecidableEq W]

/-- Forgetting the kinds of the loops, the shaded joining procedure is the joining procedure
of `stack`. -/
theorem foldl_shadedJoinStep (L : List ((W × W) × Bool)) :
    ∀ (s : W → W) (e o c : ℕ), e + o = c →
      (L.foldl shadedJoinStep (s, e, o)).1 = ((L.map Prod.fst).foldl joinStep (s, c)).1 ∧
        (L.foldl shadedJoinStep (s, e, o)).2.1 + (L.foldl shadedJoinStep (s, e, o)).2.2 =
          ((L.map Prod.fst).foldl joinStep (s, c)).2 := by
  induction L with
  | nil => intro s e o c h; exact ⟨rfl, h⟩
  | cons y L ih =>
    intro s e o c h
    rw [List.foldl_cons, List.map_cons, List.foldl_cons]
    simp only [shadedJoinStep, joinStep]
    by_cases hl : s y.1.1 = y.1.2
    · rcases hb : y.2 with _ | _
      · simpa [hl, hb] using ih _ e (o + 1) (c + 1) (by omega)
      · simpa [hl, hb] using ih _ (e + 1) o (c + 1) (by omega)
    · simpa [hl] using ih _ e o c h

end Fold

section EvenStarts

variable {W : Type*} [Fintype W]

/-- The number of arcs of the pairing `s` whose first end along the positions `pos` is at an even
position. -/
def evenStarts (pos : W → ℕ) (s : W → W) : ℕ :=
  ∑ w, if pos w < pos (s w) ∧ Even (pos w) then 1 else 0

variable [DecidableEq W] {pos : W → ℕ} {s : W → W} {y y' : W}

/-- Joining the two ends of one arc removes that arc. -/
theorem evenStarts_splice_of_eq (hs : ∀ w, s (s w) = w)
    (hlt : pos y < pos y') (hl : s y = y') :
    evenStarts pos (splice s y y') + (if Even (pos y) then 1 else 0) = evenStarts pos s := by
  have hne : y ≠ y' := fun hc => by rw [hc] at hlt; exact lt_irrefl _ hlt
  have hl' : s y' = y := by rw [← hl, hs]
  unfold evenStarts
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
    ← Finset.add_sum_erase Finset.univ (fun w => if pos w < pos (s w) ∧ Even (pos w) then 1 else 0)
      (Finset.mem_univ y)]
  have h1 : ∀ w ∈ Finset.univ.erase y,
      (if pos w < pos (splice s y y' w) ∧ Even (pos w) then 1 else 0) =
        if pos w < pos (s w) ∧ Even (pos w) then 1 else 0 := by
    intro w hw
    have hwy : w ≠ y := Finset.ne_of_mem_erase hw
    by_cases hwy' : w = y'
    · subst hwy'
      rw [splice_right, hl']
      simp [lt_asymm hlt]
    · have h3 : s w ≠ y := fun hc => hwy' (by rw [← hs w, hc, hl])
      have h4 : s w ≠ y' := fun hc => hwy (by rw [← hs w, hc, hl'])
      rw [splice_of_ne hwy hwy' h3 h4]
  rw [Finset.sum_congr rfl h1, splice_left, hl]
  simp [hlt]
  omega

/-- The arithmetic behind `evenStarts_splice_of_ne`. -/
theorem evenStarts_core (Y Y' U V : ℕ) (hYY' : Y < Y') (hodd : (Y + Y') % 2 = 1)
    (hU : (Y + U) % 2 = 1) (hV : (Y' + V) % 2 = 1)
    (hU' : U < Y ∨ Y' < U) (hV' : V < Y ∨ Y' < V) (h1 : ¬(V < Y ∧ Y' < U))
    (h2 : Y' < U → Y' < V → V < U) (h3 : U < Y → V < Y → V < U) :
    (if U < V ∧ U % 2 = 0 then 1 else 0) + (if V < U ∧ V % 2 = 0 then 1 else 0) +
        (if Y % 2 = 0 then 0 else 1) =
      (if Y < U ∧ Y % 2 = 0 then 1 else 0) + (if Y' < V ∧ Y' % 2 = 0 then 1 else 0) +
        (if U < Y ∧ U % 2 = 0 then 1 else 0) + (if V < Y' ∧ V % 2 = 0 then 1 else 0) := by
  rcases Nat.mod_two_eq_zero_or_one Y with hY | hY
  · have hY2 : Y' % 2 = 1 := by omega
    have hU2 : U % 2 = 1 := by omega
    have hV2 : V % 2 = 0 := by omega
    simp only [hY, hY2, hU2, hV2, and_true, and_false, if_false, one_ne_zero]
    split_ifs <;> omega
  · have hY2 : Y' % 2 = 0 := by omega
    have hU2 : U % 2 = 0 := by omega
    have hV2 : V % 2 = 1 := by omega
    simp only [hY, hY2, hU2, hV2, and_true, and_false, if_false, one_ne_zero]
    split_ifs <;> omega

/-- Joining the ends of two arcs merges them into one arc. -/
theorem evenStarts_splice_of_ne (hpos : Function.Injective pos) (hs : ∀ w, s (s w) = w)
    (hni : NonInterlacing pos s) (hpar : ∀ w, s w ≠ w → Odd (pos w + pos (s w)))
    (hy : s y ≠ y) (hy' : s y' ≠ y') (hlt : pos y < pos y') (hodd : Odd (pos y + pos y'))
    (hadj : ∀ w, pos y < pos w → pos w < pos y' → s w = w) (hl : s y ≠ y') :
    evenStarts pos (splice s y y') + (if Even (pos y) then 0 else 1) = evenStarts pos s := by
  have hne : y ≠ y' := fun hc => by rw [hc] at hlt; exact lt_irrefl _ hlt
  have hl' : s y' ≠ y := fun hc => hl (by rw [← hc, hs])
  have huv : s y ≠ s y' := fun hc => hne (by rw [← hs y, hc, hs])
  have hU' : pos (s y) < pos y ∨ pos y' < pos (s y) := by
    have h1 : pos (s y) ≠ pos y := fun hc => hy (hpos hc)
    have h2 : pos (s y) ≠ pos y' := fun hc => hl (hpos hc)
    have h3 : ¬(pos y < pos (s y) ∧ pos (s y) < pos y') := fun hc => by
      have := hadj (s y) hc.1 hc.2
      rw [hs] at this; exact hy this.symm
    omega
  have hV' : pos (s y') < pos y ∨ pos y' < pos (s y') := by
    have h1 : pos (s y') ≠ pos y := fun hc => hl' (hpos hc)
    have h2 : pos (s y') ≠ pos y' := fun hc => hy' (hpos hc)
    have h3 : ¬(pos y < pos (s y') ∧ pos (s y') < pos y') := fun hc => by
      have := hadj (s y') hc.1 hc.2
      rw [hs] at this; exact hy' this.symm
    omega
  have h1 : ¬(pos (s y') < pos y ∧ pos y' < pos (s y)) := fun hc =>
    hni (s y') y hc.1 (by rw [hs]; exact hlt) (by rw [hs]; exact hc.2)
  have h2 : pos y' < pos (s y) → pos y' < pos (s y') → pos (s y') < pos (s y) := fun ha hb => by
    have hne' : pos (s y) ≠ pos (s y') := fun hc => huv (hpos hc)
    have : ¬ pos (s y) < pos (s y') := fun hc => hni y y' hlt ha hc
    omega
  have h3 : pos (s y) < pos y → pos (s y') < pos y → pos (s y') < pos (s y) := fun ha hb => by
    have hne' : pos (s y) ≠ pos (s y') := fun hc => huv (hpos hc)
    have : ¬ pos (s y) < pos (s y') := fun hc =>
      hni (s y) (s y') hc (by rw [hs]; exact hb) (by rw [hs, hs]; exact hlt)
    omega
  have hUp := hpar y hy
  have hVp := hpar y' hy'
  rw [Nat.odd_iff] at hodd hUp hVp
  have key := evenStarts_core (pos y) (pos y') (pos (s y)) (pos (s y')) hlt hodd hUp hVp
    hU' hV' h1 h2 h3
  -- split the four points off the two sums
  have e1 : y' ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have e2 : s y ∈ (Finset.univ.erase y).erase y' :=
    Finset.mem_erase.mpr ⟨hl, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩
  have e3 : s y' ∈ ((Finset.univ.erase y).erase y').erase (s y) :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hy', Finset.mem_erase.mpr
      ⟨hl', Finset.mem_univ _⟩⟩⟩
  have split : ∀ f : W → ℕ, ∑ w, f w = f y + (f y' + (f (s y) + (f (s y') +
      ∑ w ∈ (((Finset.univ.erase y).erase y').erase (s y)).erase (s y'), f w))) := fun f => by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ y), ← Finset.add_sum_erase _ f e1,
      ← Finset.add_sum_erase _ f e2, ← Finset.add_sum_erase _ f e3]
  have hrest : ∀ w ∈ (((Finset.univ.erase y).erase y').erase (s y)).erase (s y'),
      (if pos w < pos (splice s y y' w) ∧ Even (pos w) then 1 else 0) =
        if pos w < pos (s w) ∧ Even (pos w) then 1 else 0 := by
    intro w hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
    obtain ⟨hw4, hw3, hw2, hw1⟩ := hw
    have h3 : s w ≠ y := fun hc => hw3 (by rw [← hc, hs])
    have h4 : s w ≠ y' := fun hc => hw4 (by rw [← hc, hs])
    rw [splice_of_ne hw1 hw2 h3 h4]
  unfold evenStarts
  rw [split, split (fun w => if pos w < pos (s w) ∧ Even (pos w) then 1 else 0),
    Finset.sum_congr rfl hrest, splice_left, splice_right,
    splice_apply_left hs hy hl, splice_apply_right hs hy' hl' hne]
  simp only [hs, lt_irrefl, false_and, if_false, Nat.even_iff] at key ⊢
  omega

omit [Fintype W] in
/-- Joining two points at positions of different parity keeps the two ends of every arc at
positions of different parity. -/
theorem odd_pos_add_splice (hs : ∀ w, s (s w) = w)
    (hpar : ∀ w, s w ≠ w → Odd (pos w + pos (s w))) (hy : s y ≠ y) (hy' : s y' ≠ y')
    (hne : y ≠ y') (hodd : Odd (pos y + pos y')) (w : W) (hw : splice s y y' w ≠ w) :
    Odd (pos w + pos (splice s y y' w)) := by
  have hw1 : w ≠ y := fun hc => hw (by rw [hc, splice_left])
  have hw2 : w ≠ y' := fun hc => hw (by rw [hc, splice_right])
  have hU := hpar y hy
  have hV := hpar y' hy'
  rw [Nat.odd_iff] at hodd hU hV ⊢
  by_cases h3 : s w = y
  · have hwe : w = s y := by rw [← h3, hs]
    have hl : s y ≠ y' := fun hc => hw2 (by rw [hwe, hc])
    subst hwe
    rw [splice_apply_left hs hy hl]
    omega
  by_cases h4 : s w = y'
  · have hwe : w = s y' := by rw [← h4, hs]
    have hl : s y' ≠ y := fun hc => hw1 (by rw [hwe, hc])
    subst hwe
    rw [splice_apply_right hs hy' hl hne]
    omega
  · rw [splice_of_ne hw1 hw2 h3 h4] at hw ⊢
    exact Nat.odd_iff.mp (hpar w hw)

end EvenStarts

/-- A finite set carried into itself by an involution without fixed points on it has an even
number of elements. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  have h : ∑ _x ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => f a) (fun _ _ => by decide) (fun a ha _ => hne a ha)
      (fun a ha => hmem a ha) (fun a ha => hinv a ha)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

section Boundary

variable {m n : ℕ}

/-- Every position below `m + n` is the position of a boundary point. -/
theorem exists_boundaryPos_eq {t : ℕ} (ht : t < m + n) :
    ∃ w : Fin m ⊕ Fin n, boundaryPos w = t := by
  by_cases h : t < m
  · exact ⟨Sum.inl ⟨t, h⟩, rfl⟩
  · refine ⟨Sum.inr ⟨n - 1 - (t - m), by omega⟩, ?_⟩
    simp only [boundaryPos]
    omega

/-- The two ends of an arc of a diagram are at positions of different parity. -/
theorem IsDiagram.odd_boundaryPos_add {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    (x : Fin m ⊕ Fin n) : Odd (boundaryPos x + boundaryPos (f x)) := by
  have key : ∀ x, boundaryPos x < boundaryPos (f x) → Odd (boundaryPos x + boundaryPos (f x)) := by
    intro x hx
    have hni : NonInterlacing boundaryPos f := hf.2.2
    have hev := even_card_of_involution
      (Finset.univ.filter fun w => boundaryPos x < boundaryPos w ∧ boundaryPos w < boundaryPos
          (f x))
      f (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hni.stable boundaryPos_injective hf.1 hw.1 hw.2)
      (fun w _ => hf.1 w) (fun w _ => hf.2.1 w)
    have hcard : (Finset.univ.filter fun w : Fin m ⊕ Fin n => boundaryPos x < boundaryPos w ∧
        boundaryPos w < boundaryPos (f x)).card = boundaryPos (f x) - boundaryPos x - 1 := by
      rw [← Nat.card_Ioo, ← Finset.card_image_of_injective _ boundaryPos_injective]
      congr 1
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro ht
        obtain ⟨w, rfl⟩ := exists_boundaryPos_eq (m := m) (n := n)
          (lt_trans ht.2 (boundaryPos_lt (f x)))
        exact ⟨w, ht, rfl⟩
    rw [hcard] at hev
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at hev
    omega
  rcases lt_trichotomy (boundaryPos x) (boundaryPos (f x)) with h | h | h
  · exact key x h
  · exact absurd (boundaryPos_injective h).symm (hf.2.1 x)
  · have := key (f x) (by rw [hf.1]; exact h)
    rw [hf.1] at this
    rwa [add_comm]

end Boundary

section Stack

variable {l m p : ℕ}

/-- The joining procedure with two kinds of loops, followed on the doubled boundary: the loops
of the first kind, the arcs that start at an even position and the even middle points still to
be joined balance the loops of the second kind. -/
theorem shaded_foldl (hlm : Even (l + m)) (L : List (Fin m)) :
    ∀ (D : Fin m → Prop)
      (s : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) (e o : ℕ),
      StackInv D s → (∀ w, s w ≠ w → Odd (stackPos l m p w + stackPos l m p (s w))) →
      L.Pairwise (· < ·) → (∀ j ∈ L, ¬ D j) → (∀ j, D j ∨ j ∈ L) →
      ((L.map fun j : Fin m => ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)),
          decide (Odd (j : ℕ)))).foldl shadedJoinStep (s, e, o)).2.1 +
        evenStarts (stackPos l m p) ((L.map fun j : Fin m =>
          ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)), decide (Odd (j : ℕ)))).foldl
            shadedJoinStep (s, e, o)).1 + o + L.countP (fun j : Fin m => decide (Even (j : ℕ))) =
      ((L.map fun j : Fin m => ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)),
          decide (Odd (j : ℕ)))).foldl shadedJoinStep (s, e, o)).2.2 + e +
        evenStarts (stackPos l m p) s := by
  induction L with
  | nil => intro D s e o _ _ _ _ _; simp; omega
  | cons j L ih =>
    intro D s e o h hpar hpw hnot hall
    rw [List.pairwise_cons] at hpw
    have hj : ¬ D j := hnot j List.mem_cons_self
    have hlt : ∀ j', j' < j → D j' := fun j' hj' => by
      rcases hall j' with h' | h'
      · exact h'
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact absurd hj' (lt_irrefl _)
        · exact absurd (hpw.1 j' h'') (lt_asymm hj')
    have h' := StackInv.splice h hj hlt
    obtain ⟨hs, hfix, hni⟩ := h
    have hy : s (Sum.inl (Sum.inr j)) ≠ Sum.inl (Sum.inr j) := fun hc => by
      obtain ⟨j', hj', h' | h'⟩ := (hfix _).mp hc
      · simp only [Sum.inl.injEq, Sum.inr.injEq] at h'; exact hj (h' ▸ hj')
      · simp at h'
    have hy' : s (Sum.inr (Sum.inl j)) ≠ Sum.inr (Sum.inl j) := fun hc => by
      obtain ⟨j', hj', h' | h'⟩ := (hfix _).mp hc
      · simp at h'
      · simp only [Sum.inr.injEq, Sum.inl.injEq] at h'; exact hj (h' ▸ hj')
    have hne : (Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) ≠ Sum.inr (Sum.inl j) := by
      simp
    have hpos : stackPos l m p (Sum.inl (Sum.inr j)) < stackPos l m p (Sum.inr (Sum.inl j)) := by
      simp only [stackPos, boundaryPos]; have := j.isLt; omega
    have hY : stackPos l m p (Sum.inl (Sum.inr j)) = l + (m - 1 - j) := rfl
    have hodd : Odd (stackPos l m p (Sum.inl (Sum.inr j)) +
        stackPos l m p (Sum.inr (Sum.inl j))) := by
      simp only [stackPos, boundaryPos, Nat.odd_iff]; have := j.isLt; omega
    have hadj : ∀ w, stackPos l m p (Sum.inl (Sum.inr j)) < stackPos l m p w →
        stackPos l m p w < stackPos l m p (Sum.inr (Sum.inl j)) → s w = w := fun w h1 h2 => by
      rw [hfix]
      rcases w with (i | j') | (j' | k) <;> simp only [stackPos, boundaryPos] at h1 h2
      · have := i.isLt; have := j.isLt; omega
      · exact ⟨j', hlt j' (by rw [Fin.lt_def]; have := j.isLt; have := j'.isLt; omega), Or.inl rfl⟩
      · exact ⟨j', hlt j' (by rw [Fin.lt_def]; omega), Or.inr rfl⟩
      · have := k.isLt; have := j.isLt; omega
    have hpar' := odd_pos_add_splice hs hpar hy hy' hne hodd
    have hnot' : ∀ j' ∈ L, ¬ (D j' ∨ j' = j) := by
      rintro j' hj' (h' | rfl)
      · exact hnot j' (List.mem_cons_of_mem _ hj') h'
      · exact lt_irrefl _ (hpw.1 _ hj')
    have hall' : ∀ j', (D j' ∨ j' = j) ∨ j' ∈ L := fun j' => by
      rcases hall j' with h' | h'
      · exact Or.inl (Or.inl h')
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h''
    have hjpar : Even (stackPos l m p (Sum.inl (Sum.inr j))) ↔ Odd (j : ℕ) := by
      rw [hY, Nat.even_iff, Nat.odd_iff]
      rw [Nat.even_iff] at hlm
      have := j.isLt
      omega
    rw [List.map_cons, List.foldl_cons, List.countP_cons]
    by_cases hl : s (Sum.inl (Sum.inr j)) = Sum.inr (Sum.inl j)
    · have hE := evenStarts_splice_of_eq hs hpos hl
      by_cases hjo : Odd (j : ℕ)
      · have hje : ¬ Even (j : ℕ) := Nat.not_even_iff_odd.mpr hjo
        have := ih _ _ (e + 1) o h' hpar' hpw.2 hnot' hall'
        simp only [shadedJoinStep, hl, hjo, hje, decide_true, if_true, decide_false] at this ⊢
        rw [if_pos (hjpar.mpr hjo)] at hE
        simp at this ⊢
        omega
      · have hje : Even (j : ℕ) := Nat.not_odd_iff_even.mp hjo
        have := ih _ _ e (o + 1) h' hpar' hpw.2 hnot' hall'
        simp only [shadedJoinStep, hl, hjo, hje, decide_true, if_true, decide_false] at this ⊢
        rw [if_neg (fun hc => hjo (hjpar.mp hc))] at hE
        simp at this ⊢
        omega
    · have hE := evenStarts_splice_of_ne stackPos_injective hs hni hpar hy hy' hpos hodd hadj hl
      have := ih _ _ e o h' hpar' hpw.2 hnot' hall'
      by_cases hjo : Odd (j : ℕ)
      · have hje : ¬ Even (j : ℕ) := Nat.not_even_iff_odd.mpr hjo
        simp only [shadedJoinStep, hl, hjo, hje, decide_true, if_true, decide_false] at this ⊢
        rw [if_pos (hjpar.mpr hjo)] at hE
        simp at this ⊢
        omega
      · have hje : Even (j : ℕ) := Nat.not_odd_iff_even.mp hjo
        simp only [shadedJoinStep, hl, hjo, hje, decide_true, if_true, decide_false] at this ⊢
        rw [if_neg (fun hc => hjo (hjpar.mp hc))] at hE
        simp at this ⊢
        omega

/-- Before any middle point is joined, the arcs are those of the two diagrams. -/
theorem evenStarts_sumMap (hlm : Even (l + m)) (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m)
    (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    evenStarts (stackPos l m p) (Sum.map σ τ) =
      evenStarts boundaryPos σ + evenStarts boundaryPos τ := by
  unfold evenStarts
  rw [Fintype.sum_sum_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Sum.map_inr, stackPos, add_lt_add_iff_left, Nat.even_add, hlm, true_iff]

/-- Once all middle points are joined, the arcs are those of the stacked diagram. -/
theorem evenStarts_of_stackInv {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (h : StackInv (fun _ => True)
      (((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl joinStep
        (Sum.map σ τ, 0)).1) :
    evenStarts (stackPos l m p)
      (((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl joinStep
        (Sum.map σ τ, 0)).1 = evenStarts boundaryPos (stack σ τ).1 := by
  have hmap := map_stack_fst σ τ h
  obtain ⟨-, hfix, -⟩ := h
  unfold evenStarts
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hmid1 : ∀ j : Fin m, (if stackPos l m p (Sum.inl (Sum.inr j)) <
      stackPos l m p ((((List.finRange m).map fun j => (Sum.inl (Sum.inr j),
        Sum.inr (Sum.inl j))).foldl joinStep (Sum.map σ τ, 0)).1 (Sum.inl (Sum.inr j))) ∧
      Even (stackPos l m p (Sum.inl (Sum.inr j))) then 1 else 0) = 0 := fun j => by
    rw [(hfix _).mpr ⟨j, trivial, Or.inl rfl⟩]; simp
  have hmid2 : ∀ j : Fin m, (if stackPos l m p (Sum.inr (Sum.inl j)) <
      stackPos l m p ((((List.finRange m).map fun j => (Sum.inl (Sum.inr j),
        Sum.inr (Sum.inl j))).foldl joinStep (Sum.map σ τ, 0)).1 (Sum.inr (Sum.inl j))) ∧
      Even (stackPos l m p (Sum.inr (Sum.inl j))) then 1 else 0) = 0 := fun j => by
    rw [(hfix _).mpr ⟨j, trivial, Or.inr rfl⟩]; simp
  rw [Finset.sum_congr rfl fun j _ => hmid1 j, Finset.sum_congr rfl fun j _ => hmid2 j]
  simp only [Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← outerEmb_inl, ← hmap]
    simp only [stackPos_outerEmb_lt_iff]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← outerEmb_inr, ← hmap]
    have : Even (stackPos l m p (outerEmb l m p (Sum.inr k))) ↔
        Even (boundaryPos (Sum.inr k : Fin l ⊕ Fin p)) := by
      simp only [outerEmb, Sum.map_inr, stackPos, boundaryPos, Nat.even_iff]
      omega
    simp only [stackPos_outerEmb_lt_iff, this]

end Stack

namespace Diagram

variable {l m p q : ℕ}

/-- The loops of the two kinds together are the closed loops of the stacking. -/
theorem shadedLoops_fst_add_snd (a : Diagram l m) (b : Diagram m p) :
    (a.shadedLoops b).1 + (a.shadedLoops b).2 = a.loops b := by
  have h := (foldl_shadedJoinStep ((List.finRange m).map fun j : Fin m =>
    ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)), decide (Odd (j : ℕ))))
    (Sum.map a.1 b.1 : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → _) 0 0 0 rfl).2
  rw [List.map_map] at h
  exact h

/-- A pair of numbers of points joined by a diagram has an even sum. -/
theorem even_add (a : Diagram l m) : Even (l + m) := by
  by_contra h
  have := card_diagram l m
  rw [if_neg h] at this
  exact (Fintype.card_eq_zero_iff.mp this).false a

/-- The number of arcs of a diagram whose first end along the boundary is at an even
position. -/
def evenArcs (a : Diagram l m) : ℕ :=
  evenStarts boundaryPos a.1

/-- The difference of the numbers of loops of the two kinds, in terms of the arcs that start
at an even position and of the even middle points. -/
theorem shadedLoops_add_evenArcs (a : Diagram l m) (b : Diagram m p) :
    (a.shadedLoops b).1 + (a.comp b).evenArcs +
        (List.finRange m).countP (fun j : Fin m => decide (Even (j : ℕ))) =
      (a.shadedLoops b).2 + a.evenArcs + b.evenArcs := by
  have hlm := a.even_add
  have hpar : ∀ w, Sum.map a.1 b.1 w ≠ w →
      Odd (stackPos l m p w + stackPos l m p (Sum.map a.1 b.1 w)) := by
    rintro (x | x) -
    · exact a.2.odd_boundaryPos_add x
    · have := b.2.odd_boundaryPos_add x
      simp only [Sum.map_inr, stackPos, Nat.odd_iff] at this ⊢
      rw [Nat.even_iff] at hlm
      omega
  have key := shaded_foldl (p := p) hlm (List.finRange m) (fun _ => False) (Sum.map a.1 b.1) 0 0
    (stackInv_map a.2 b.2) hpar (List.pairwise_lt_finRange m) (fun _ _ h => h)
    fun j => Or.inr (List.mem_finRange j)
  have hfst := (foldl_shadedJoinStep ((List.finRange m).map fun j : Fin m =>
    ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)), decide (Odd (j : ℕ))))
    (Sum.map a.1 b.1 : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → _) 0 0 0 rfl).1
  rw [List.map_map] at hfst
  rw [hfst] at key
  have hfin := evenStarts_of_stackInv (stackInv_foldl_finRange a.2 b.2)
  have hinit := evenStarts_sumMap (p := p) hlm a.1 b.1
  simp only [Function.comp_def] at key
  rw [hfin, hinit] at key
  simpa [shadedLoops, evenArcs, comp, add_assoc] using key


/-- The loops of the two kinds closed when three diagrams are stacked do not depend on the order
of stacking. -/
theorem shadedLoops_assoc (a : Diagram l m) (b : Diagram m p) (c : Diagram p q) :
    (a.shadedLoops b).1 + ((a.comp b).shadedLoops c).1 =
        (b.shadedLoops c).1 + (a.shadedLoops (b.comp c)).1 ∧
      (a.shadedLoops b).2 + ((a.comp b).shadedLoops c).2 =
        (b.shadedLoops c).2 + (a.shadedLoops (b.comp c)).2 := by
  have h1 := shadedLoops_add_evenArcs a b
  have h2 := shadedLoops_add_evenArcs (a.comp b) c
  have h3 := shadedLoops_add_evenArcs b c
  have h4 := shadedLoops_add_evenArcs a (b.comp c)
  have h5 := loops_assoc a b c
  rw [comp_assoc] at h2
  rw [← shadedLoops_fst_add_snd, ← shadedLoops_fst_add_snd, ← shadedLoops_fst_add_snd,
    ← shadedLoops_fst_add_snd] at h5
  omega

/-- Stacking on the identity diagram closes no loop of either kind. -/
theorem shadedLoops_id_left (a : Diagram l m) : (Diagram.id l).shadedLoops a = (0, 0) := by
  have h := shadedLoops_fst_add_snd (Diagram.id l) a
  rw [loops_id_left] at h
  exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- Stacking the identity diagram on a diagram closes no loop of either kind. -/
theorem shadedLoops_id_right (a : Diagram l m) : a.shadedLoops (Diagram.id m) = (0, 0) := by
  have h := shadedLoops_fst_add_snd a (Diagram.id m)
  rw [loops_id_right] at h
  exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- A stacking that closes no loop closes no loop of either kind. -/
theorem shadedLoops_eq_zero {a : Diagram l m} {b : Diagram m p} (h : a.loops b = 0) :
    a.shadedLoops b = (0, 0) := by
  have h' := shadedLoops_fst_add_snd a b
  rw [h] at h'
  exact Prod.ext (by simp only; omega) (by simp only; omega)

end Diagram


variable {k : Type*} [CommRing k] {l m p q : ℕ}

/-- Composition of two diagrams with coefficients and two loop values. -/
theorem shadedCompose_single_single (δ₁ δ₂ : k) (a : Diagram l m) (b : Diagram m p) (r s : k) :
    shadedCompose δ₁ δ₂ (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a.comp b)
        (r * s * (δ₁ ^ (a.shadedLoops b).1 * δ₂ ^ (a.shadedLoops b).2)) := by
  simp [shadedCompose, mul_assoc]

/-- Composition with two loop values is associative. -/
theorem shadedCompose_assoc (δ₁ δ₂ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k)
    (z : Diagram p q →₀ k) :
    shadedCompose δ₁ δ₂ (shadedCompose δ₁ δ₂ x y) z =
      shadedCompose δ₁ δ₂ x (shadedCompose δ₁ δ₂ y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      | single c t =>
        rw [shadedCompose_single_single, shadedCompose_single_single,
          shadedCompose_single_single, shadedCompose_single_single, Diagram.comp_assoc]
        congr 1
        obtain ⟨h1, h2⟩ := Diagram.shadedLoops_assoc a b c
        calc r * s * (δ₁ ^ (a.shadedLoops b).1 * δ₂ ^ (a.shadedLoops b).2) * t *
              (δ₁ ^ ((a.comp b).shadedLoops c).1 * δ₂ ^ ((a.comp b).shadedLoops c).2)
            = r * s * t * (δ₁ ^ ((a.shadedLoops b).1 + ((a.comp b).shadedLoops c).1) *
                δ₂ ^ ((a.shadedLoops b).2 + ((a.comp b).shadedLoops c).2)) := by
              rw [pow_add, pow_add]; ring
          _ = r * s * t * (δ₁ ^ ((b.shadedLoops c).1 + (a.shadedLoops (b.comp c)).1) *
                δ₂ ^ ((b.shadedLoops c).2 + (a.shadedLoops (b.comp c)).2)) := by rw [h1, h2]
          _ = r * (s * t * (δ₁ ^ (b.shadedLoops c).1 * δ₂ ^ (b.shadedLoops c).2)) *
                (δ₁ ^ (a.shadedLoops (b.comp c)).1 * δ₂ ^ (a.shadedLoops (b.comp c)).2) := by
              rw [pow_add, pow_add]; ring

/-- The identity diagram is a left unit for composition with two loop values. -/
theorem shadedCompose_id_left (δ₁ δ₂ : k) (x : Diagram l m →₀ k) :
    shadedCompose δ₁ δ₂ (Finsupp.single (Diagram.id l) 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [shadedCompose_single_single, Diagram.id_comp, Diagram.shadedLoops_id_left]
    simp

/-- The identity diagram is a right unit for composition with two loop values. -/
theorem shadedCompose_id_right (δ₁ δ₂ : k) (x : Diagram l m →₀ k) :
    shadedCompose δ₁ δ₂ x (Finsupp.single (Diagram.id m) 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [shadedCompose_single_single, Diagram.comp_id, Diagram.shadedLoops_id_right]
    simp

/-- With one loop value for both kinds of loops, composition with two loop values is
`compose`. -/
theorem shadedCompose_self (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k) :
    shadedCompose δ δ x y = compose δ x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      rw [shadedCompose_single_single, compose_single_single, ← pow_add,
        Diagram.shadedLoops_fst_add_snd]

end TemperleyLiebB
