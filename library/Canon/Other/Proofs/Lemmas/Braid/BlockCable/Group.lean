import Canon.Other.Proofs.Lemmas.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Deletion
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Visits
import Canon.Other.Proofs.Lemmas.Braid.Closure.WordSide
import Canon.Other.Proofs.Lemmas.Braid.Garside.HalfTwistPerm
import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator

/-!
# Block cables of at most doubled strands in the braid group

The numbered letters of a block cable as an element of the braid group on all the strands. With
blocks of one or two strands the cable of the inverse word is the inverse cable, and the cable of
the mirrored word is the conjugate by the half twist.

## Main definitions

* `Canon.BraidWord.lettersValue`: the braid of numbered letters.
* `Canon.BraidWord.cableValue`: the braid of the block cable of a word.

## Main results

* `Canon.BraidWord.cableValue_inverse`, `Canon.BraidWord.cableValue_mirror`
* `Canon.BraidWord.toPerm_cableValue_apply`: the cable moves blocks as its word moves positions.
* `Canon.BraidWord.natGen_mul_grids`: a letter inside two blocks slides over a third.
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup CableFormula

variable {n N : ℕ}

/-- The braid of a numbered letter, trivial outside the range. -/
def letterElement (N : ℕ) (a : ℕ × Bool) : BraidGroup N :=
  cond a.2 (natGen N a.1) (natGen N a.1)⁻¹

/-- The braid of a list of numbered letters, the first on top. -/
def lettersValue (N : ℕ) (v : List (ℕ × Bool)) : BraidGroup N :=
  (v.map (letterElement N)).prod

/-- The braid on `N` strands of the block cable of a word. -/
def cableValue (N : ℕ) (w : BraidWord n) (s : Fin n → ℕ) : BraidGroup N :=
  lettersValue N (blockLetters w s)

theorem lettersValue_nil : lettersValue N [] = 1 := rfl

theorem lettersValue_cons (a : ℕ × Bool) (v : List (ℕ × Bool)) :
    lettersValue N (a :: v) = letterElement N a * lettersValue N v := by
  simp [lettersValue]

theorem lettersValue_append (u v : List (ℕ × Bool)) :
    lettersValue N (u ++ v) = lettersValue N u * lettersValue N v := by
  simp [lettersValue]

/-- The word of letters in range spells their braid. -/
theorem ofWord_toWord : ∀ {v : List (ℕ × Bool)}, (∀ a ∈ v, a.1 + 2 ≤ N) →
    ofWord (toWord N v) = lettersValue N v
  | [], _ => rfl
  | (i, b) :: v, h => by
    have hi : i < N - 1 := by have := h (i, b) (by simp); dsimp only at this; omega
    have hv := ofWord_toWord fun a ha => h a (List.mem_cons_of_mem _ ha)
    have he : toWord N ((i, b) :: v) = (⟨i, hi⟩, b) :: toWord N v :=
      List.filterMap_cons_some (by simp [hi])
    rw [he, ofWord_cons, hv, lettersValue_cons, letterElement, natGen_of_lt hi]

theorem cableValue_nil (s : Fin n → ℕ) : cableValue N [] s = 1 := rfl

theorem cableValue_cons (a : Fin (n - 1) × Bool) (w : BraidWord n) (s : Fin n → ℕ) :
    cableValue N (a :: w) s =
      lettersValue N (blockGrid s a) *
        cableValue N w (s ∘ Equiv.swap (left a.1) (right a.1)) := by
  rw [cableValue, blockLetters_cons, lettersValue_append]; rfl

/-- The cable of a product. -/
theorem cableValue_append (u v : BraidWord n) (s : Fin n → ℕ) :
    cableValue N (u ++ v : BraidWord n) s =
      cableValue N u s * cableValue N v (s ∘ toPerm (ofWord u)) := by
  rw [cableValue, blockLetters_append, lettersValue_append]; rfl

/-- A grid read backwards with the other signs is the inverse of the grid. -/
theorem blockGrid_mul_inverse (s : Fin n → ℕ) (hs : ∀ p, s p = 1 ∨ s p = 2)
    (a : Fin (n - 1) × Bool) :
    lettersValue N (blockGrid s a) *
      lettersValue N (blockGrid (s ∘ Equiv.swap (left a.1) (right a.1)) (a.1, !a.2)) = 1 := by
  obtain ⟨i, b⟩ := a
  have hq : blockStart (s ∘ Equiv.swap (left i) (right i)) (left i) = blockStart s (left i) := by
    refine Finset.sum_congr rfl fun q hq => congrArg s (Equiv.swap_apply_of_ne_of_ne ?_ ?_) <;>
      (intro e; subst e; simp [Fin.lt_def, left, right] at hq)
  simp only [blockGrid, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hq]
  generalize blockStart s (left i) = o
  have h : Commute (natGen N o) (natGen N (o + 2)) := commute_natGen (Or.inl le_rfl)
  rcases hs (left i) with h₁ | h₁ <;> rcases hs (right i) with h₂ | h₂ <;> cases b <;>
    simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement, h₁, h₂, mul_assoc]
  · rw [← mul_assoc (natGen N (o + 2)), h.symm.eq, mul_assoc]; simp
  · rw [← mul_assoc (natGen N (o + 2))⁻¹, h.symm.inv_inv.eq, mul_assoc]; simp

/-- The cable of the inverse word is the inverse of the cable. -/
theorem cableValue_inverse : ∀ (w : BraidWord n) (s : Fin n → ℕ), (∀ p, s p = 1 ∨ s p = 2) →
    cableValue N ((w.map fun a => (a.1, !a.2)).reverse : BraidWord n) (s ∘ toPerm (ofWord w)) =
      (cableValue N w s)⁻¹
  | [], s, _ => by simp [cableValue_nil]
  | a :: w, s, hs => by
    set t := s ∘ Equiv.swap (left a.1) (right a.1)
    have ih := cableValue_inverse w t fun p => hs _
    have hw : s ∘ toPerm (ofWord (a :: w : BraidWord n)) = t ∘ toPerm (ofWord w) := by
      rw [toPerm_ofWord_cons, Equiv.Perm.coe_mul, Function.comp_assoc]
    have hinv : ofWord ((w.map fun a => (a.1, !a.2)).reverse : BraidWord n) = (ofWord w)⁻¹ := by
      clear ih hw
      induction w with
      | nil => simp
      | cons c w ih =>
        rw [List.map_cons, List.reverse_cons, ofWord_append, ih, ofWord_cons, ofWord_cons,
          mul_inv_rev]
        obtain ⟨i, b⟩ := c
        cases b <;> simp
    rw [List.map_cons, List.reverse_cons, hw, cableValue_append, ih, cableValue_cons a w s,
      mul_inv_rev,
      hinv, map_inv]
    refine congrArg _ (eq_inv_of_mul_eq_one_right ?_)
    have hz : (t ∘ toPerm (ofWord w)) ∘ ((toPerm (ofWord w))⁻¹ : Equiv.Perm (Fin n)) = t := by
      funext p; simp
    rw [hz, cableValue_cons, cableValue_nil, mul_one]
    exact blockGrid_mul_inverse s hs a

/-- With blocks of one or two strands the mirrored word has the cable conjugate by the half
twist. -/
theorem cableValue_mirror : ∀ (w : BraidWord n) (s : Fin n → ℕ), (∀ p, s p = 1 ∨ s p = 2) →
    ∑ p, s p = N → cableValue N (w.map mirrorLetter : BraidWord n) (s ∘ Fin.rev) =
      halfTwist N * cableValue N w s * (halfTwist N)⁻¹
  | [], s, _, _ => by simp [cableValue_nil]
  | (i, b) :: w, s, hs, hN => by
    have hl : left i.rev = (right i).rev := Fin.ext (by have := i.isLt; simp [left, right]; omega)
    have hr : right i.rev = (left i).rev := Fin.ext (by have := i.isLt; simp [left, right]; omega)
    have hswap : (s ∘ Fin.rev) ∘ Equiv.swap (left i.rev) (right i.rev) =
        (s ∘ Equiv.swap (left i) (right i)) ∘ Fin.rev := by
      funext q
      simp only [Function.comp_apply, hl, hr, Equiv.swap_apply_def]
      congr 1
      split_ifs <;> simp_all [Fin.rev_eq_iff, eq_comm]
    rw [List.map_cons, cableValue_cons, cableValue_cons, mirrorLetter]
    dsimp only
    rw [hswap, cableValue_mirror w (s ∘ Equiv.swap (left i) (right i)) (fun p => hs _)
      ((sum_comp_swap s i).trans hN)]
    suffices hg : lettersValue N (blockGrid (s ∘ Fin.rev) (i.rev, b)) =
        halfTwist N * lettersValue N (blockGrid s (i, b)) * (halfTwist N)⁻¹ by
      rw [hg]; group
    have hσ : ∀ k, k + 2 ≤ N →
        MulAut.conj (halfTwist N) (natGen N k) = natGen N (N - 2 - k) := fun k hk => by
      rw [natGen_of_lt (by omega), natGen_of_lt (by omega), MulAut.conj_apply, halfTwist_mul_σ,
        mul_inv_cancel_right]
      congr 1
      ext
      simp only [Fin.val_rev]
      omega
    have ho : blockStart (s ∘ Fin.rev) (right i).rev + blockStart s (left i) + s (left i) +
        s (right i) = N := by
      have h := blockStart_rev s (right i)
      rw [blockStart_right] at h
      omega
    simp only [blockGrid, Function.comp_apply, hl, hr, Fin.rev_rev]
    generalize blockStart s (left i) = o at ho ⊢
    generalize blockStart (s ∘ Fin.rev) (right i).rev = o' at ho ⊢
    have hj : ∀ j k, o + j + o' + k + 2 = N →
        natGen N (o' + k) = MulAut.conj (halfTwist N) (natGen N (o + j)) := fun j k h => by
      rw [hσ _ (by omega)]
      congr 1
      omega
    have hc : Commute (natGen N o') (natGen N (o' + 2)) := commute_natGen (Or.inl le_rfl)
    rw [← MulAut.conj_apply]
    rcases hs (left i) with h₁ | h₁ <;> rcases hs (right i) with h₂ | h₂ <;> rw [h₁, h₂] at ho ⊢
    · have e0 := hj 0 0 (by omega)
      simp only [add_zero] at e0
      cases b <;>
        simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement, e0,
          -MulAut.conj_apply]
    · have e0 := hj 0 1 (by omega)
      have e1 := hj 1 0 (by omega)
      simp only [add_zero] at e0 e1
      cases b <;>
        simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement, map_mul, e0,
          e1, -MulAut.conj_apply]
    · have e0 := hj 0 1 (by omega)
      have e1 := hj 1 0 (by omega)
      simp only [add_zero] at e0 e1
      cases b <;>
        simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement, map_mul, e0,
          e1, -MulAut.conj_apply]
    · have e0 := hj 0 2 (by omega)
      have e1 := hj 1 1 (by omega)
      have e2 := hj 2 0 (by omega)
      simp only [add_zero] at e0 e1 e2
      rw [e0, e2] at hc
      cases b <;>
        simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement, map_mul, e0,
          e1, e2, -MulAut.conj_apply]
      · rw [← mul_assoc, hc.symm.inv_inv.eq, mul_assoc]
      · rw [← mul_assoc, hc.symm.eq, mul_assoc]

/-- The braid of numbered letters moves the positions as they do. -/
theorem toPerm_lettersValue_apply : ∀ {v : List (ℕ × Bool)}, (∀ b ∈ v, b.1 + 2 ≤ N) →
    ∀ y : Fin N, (toPerm (lettersValue N v) y : ℕ) = natPerm (v.map Prod.fst) y
  | [], _, y => by simp [lettersValue, natPerm]
  | (k, b) :: v, h, y => by
    have hk : k + 2 ≤ N := h (k, b) (by simp)
    rw [lettersValue_cons, map_mul, Equiv.Perm.mul_apply, List.map_cons, natPerm_cons,
      Equiv.Perm.mul_apply,
      ← toPerm_lettersValue_apply (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    cases b <;>
      simp [letterElement, natGen_of_lt (show k < N - 1 by omega), Equiv.swap_apply_def, left,
        right, Fin.ext_iff] <;> split_ifs <;> simp_all

/-- The cable moves the blocks as its word moves the positions. -/
theorem toPerm_cableValue_apply (u : BraidWord n) (s : Fin n → ℕ) (hN : ∑ x, s x = N) (q : Fin n)
    {k : ℕ} (hk : k < s (toPerm (ofWord u) q)) (y : Fin N)
    (hy : (y : ℕ) = blockStart (s ∘ toPerm (ofWord u)) q + k) :
    (toPerm (cableValue N u s) y : ℕ) = blockStart s (toPerm (ofWord u) q) + k := by
  rw [cableValue, toPerm_lettersValue_apply
    (fun b hb => (add_two_le_of_mem_blockLetters hb).trans hN.le)]
  have h := bottomPos_blockLetters u s _ k hk
  rw [bottomPos, Equiv.symm_apply_eq, Equiv.symm_apply_apply, ← hy] at h
  exact h.symm

/-- A generator slides over one strand. -/
theorem natGen_succ_mul_slide {p : ℕ} (h : p + 4 ≤ N) :
    natGen N (p + 1) * (natGen N (p + 2) * natGen N (p + 1) * natGen N p) =
      (natGen N (p + 2) * natGen N (p + 1) * natGen N p) * natGen N (p + 2) := by
  have hb : natGen N (p + 1) * natGen N (p + 2) * natGen N (p + 1) =
      natGen N (p + 2) * natGen N (p + 1) * natGen N (p + 2) := natGen_braid (by omega)
  have hc : Commute (natGen N (p + 2)) (natGen N p) := commute_natGen (Or.inr (by omega))
  calc natGen N (p + 1) * (natGen N (p + 2) * natGen N (p + 1) * natGen N p)
      = natGen N (p + 1) * natGen N (p + 2) * natGen N (p + 1) * natGen N p := by group
    _ = natGen N (p + 2) * natGen N (p + 1) * (natGen N (p + 2) * natGen N p) := by
        rw [hb]; group
    _ = _ := by rw [hc.eq]; group

/-- A letter inside two blocks slides over a third block of one or two strands. -/
theorem natGen_mul_grids {q r : ℕ} (hr : r = 1 ∨ r = 2) (h : q + 3 + r ≤ N) :
    natGen N (q + 1) *
        (lettersValue N ((gridLetters 1 r).map fun k => (q + 2 + k, true)) *
          lettersValue N ((gridLetters 2 r).map fun k => (q + k, true))) =
      lettersValue N ((gridLetters 1 r).map fun k => (q + 2 + k, true)) *
          lettersValue N ((gridLetters 2 r).map fun k => (q + k, true)) *
        natGen N (q + r + 1) := by
  rcases hr with rfl | rfl <;>
    simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement, add_assoc]
  · simpa [mul_assoc] using natGen_succ_mul_slide (N := N) (p := q) (by omega)
  · have s₁ := natGen_succ_mul_slide (N := N) (p := q) (by omega)
    have s₂ : natGen N (q + 2) * (natGen N (q + 3) * natGen N (q + 2) * natGen N (q + 1)) =
        (natGen N (q + 3) * natGen N (q + 2) * natGen N (q + 1)) * natGen N (q + 3) :=
      natGen_succ_mul_slide (N := N) (p := q + 1) (by omega)
    have c₁ : Commute (natGen N (q + 3)) (natGen N (q + 1)) := commute_natGen (Or.inr (by omega))
    have c₂ : Commute (natGen N (q + 3)) (natGen N q) := commute_natGen (Or.inr (by omega))
    have c₃ : Commute (natGen N (q + 2)) (natGen N q) := commute_natGen (Or.inr (by omega))
    have hG : natGen N (q + 2) * natGen N (q + 3) * (natGen N (q + 1) * natGen N (q + 2) *
        (natGen N q * natGen N (q + 1))) = natGen N (q + 2) * natGen N (q + 1) * natGen N q *
          (natGen N (q + 3) * natGen N (q + 2) * natGen N (q + 1)) := by
      calc _ = natGen N (q + 2) * (natGen N (q + 3) * natGen N (q + 1)) *
            (natGen N (q + 2) * natGen N q) * natGen N (q + 1) := by group
        _ = natGen N (q + 2) * natGen N (q + 1) * (natGen N (q + 3) * natGen N q) *
            natGen N (q + 2) * natGen N (q + 1) := by rw [c₁.eq, c₃.eq]; group
        _ = _ := by rw [c₂.eq]; group
    calc _ = natGen N (q + 1) * (natGen N (q + 2) * natGen N (q + 3) * (natGen N (q + 1) *
          natGen N (q + 2) * (natGen N q * natGen N (q + 1)))) := by group
      _ = (natGen N (q + 1) * (natGen N (q + 2) * natGen N (q + 1) * natGen N q)) *
            (natGen N (q + 3) * natGen N (q + 2) * natGen N (q + 1)) := by rw [hG]; group
      _ = natGen N (q + 2) * natGen N (q + 1) * natGen N q *
            (natGen N (q + 2) * (natGen N (q + 3) * natGen N (q + 2) * natGen N (q + 1))) := by
          rw [s₁]; group
      _ = natGen N (q + 2) * natGen N (q + 3) * (natGen N (q + 1) * natGen N (q + 2) *
            (natGen N q * natGen N (q + 1))) * natGen N (q + 3) := by rw [s₂, hG]; group
      _ = _ := by group

end Canon.BraidWord

end
