import Canon.Other.Proofs.Lemmas.Braid.BlockCable

/-!
# The crossings along the strands of a block cable

The crossings that the strand from a position at the top of a word passes are listed from the top.
The list of a strand of the block cable is that of its strand in the word, each crossing replaced
by the crossings in its grid.

## Main results

* `Canon.BraidWord.strandVisits_blockLetters`
-/

noncomputable section

namespace Canon

namespace CableFormula

/-- The crossings, numbered from `o`, that the strand from position `p` at the top passes, each
with whether it passes above. -/
def strandVisits : List (ℕ × Bool) → ℕ → ℕ → List (ℕ × Bool)
  | [], _, _ => []
  | a :: v, o, p =>
    (if p = a.1 then [(o, !a.2)] else if p = a.1 + 1 then [(o, a.2)] else []) ++
      strandVisits v (o + 1) (Equiv.swap a.1 (a.1 + 1) p)

/-- The position at the bottom of the strand from position `p` at the top. -/
def bottomPos (v : List (ℕ × Bool)) (p : ℕ) : ℕ := (natPerm (v.map Prod.fst)).symm p

@[simp] theorem bottomPos_nil (p : ℕ) : bottomPos [] p = p := rfl

theorem bottomPos_cons (a : ℕ × Bool) (v : List (ℕ × Bool)) (p : ℕ) :
    bottomPos (a :: v) p = bottomPos v (Equiv.swap a.1 (a.1 + 1) p) := by
  rw [bottomPos, bottomPos, Equiv.symm_apply_eq, List.map_cons, natPerm_cons, Equiv.Perm.mul_apply,
    Equiv.apply_symm_apply, Equiv.swap_apply_self]

theorem strandVisits_append : ∀ (u v : List (ℕ × Bool)) (o p : ℕ),
    strandVisits (u ++ v) o p = strandVisits u o p ++ strandVisits v (o + u.length) (bottomPos u p)
  | [], v, o, p => by simp [strandVisits]
  | a :: u, v, o, p => by
    rw [List.cons_append, strandVisits, strandVisits, strandVisits_append u v, bottomPos_cons,
        List.length_cons,
      List.append_assoc, Nat.add_assoc o 1, Nat.add_comm 1]

theorem bottomPos_append : ∀ (u v : List (ℕ × Bool)) (p : ℕ),
    bottomPos (u ++ v) p = bottomPos v (bottomPos u p)
  | [], _, _ => rfl
  | a :: u, v, p => by
    rw [List.cons_append, bottomPos_cons, bottomPos_append u v, bottomPos_cons]

theorem strandVisits_add : ∀ (v : List (ℕ × Bool)) (d o p : ℕ),
    strandVisits v (d + o) p = (strandVisits v o p).map (Prod.map (d + ·) id)
  | [], _, _, _ => rfl
  | a :: v, d, o, p => by
    rw [strandVisits, strandVisits, List.map_append, Nat.add_assoc, strandVisits_add v d]
    congr 1
    split_ifs <;> rfl

/-- Shifted letters pass shifted positions and no others. -/
theorem strandVisits_shift : ∀ (v : List (ℕ × Bool)) (d o p : ℕ),
    strandVisits (v.map (Prod.map (d + ·) id)) o p = if d ≤ p then strandVisits v o (p - d) else []
  | [], _, _, _ => by simp [strandVisits]
  | a :: v, d, o, p => by
    rw [List.map_cons, strandVisits, strandVisits_shift v d, strandVisits]
    simp only [Prod.map_fst, Prod.map_snd, id]
    rcases Nat.lt_or_ge p d with h | h
    · rw [Equiv.swap_apply_of_ne_of_ne (show p ≠ d + a.1 by omega)
          (show p ≠ d + a.1 + 1 by omega), if_neg (show ¬ p = d + a.1 by omega),
        if_neg (show ¬ p = d + a.1 + 1 by omega), if_neg (show ¬ d ≤ p by omega)]
      simp [if_neg (show ¬ d ≤ p by omega)]
    · rw [if_pos (show d ≤ Equiv.swap (d + a.1) (d + a.1 + 1) p by
        rw [Equiv.swap_apply_def]; split_ifs <;> omega), if_pos h]
      refine congrArg₂ (· ++ ·) ?_ (congrArg _ ?_)
      · split_ifs <;> first | rfl | omega
      · rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs <;> omega

/-- A row of crossings. -/
theorem strandVisits_row (s : Bool) : ∀ b o p : ℕ,
    strandVisits ((rowLetters b).map (·, s)) o p =
      if p = 0 then (List.range b).map fun k => (o + k, !s)
      else if p ≤ b then [(o + (p - 1), s)] else []
  | 0, o, p => by
    simp only [rowLetters, List.range_zero, List.map_nil, strandVisits]
    split_ifs <;> simp_all
  | b + 1, o, p => by
    have hrow : (rowLetters (b + 1)).map (·, s) = (0, s) ::
        ((rowLetters b).map (·, s)).map (Prod.map (1 + ·) id) := by
      simp [rowLetters, List.range_succ_eq_map, Function.comp_def, add_comm]
    rw [hrow, strandVisits, strandVisits_shift, strandVisits_row s b]
    rcases p with _ | p
    · simp only [if_true, Equiv.swap_apply_left, le_refl, Nat.sub_self, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    · rcases p with _ | p
      · simp
      · simp only [Equiv.swap_apply_def, if_neg (show p + 1 + 1 ≠ 0 by omega),
          if_neg (show p + 1 + 1 ≠ 0 + 1 by omega), List.nil_append,
          if_pos (show 1 ≤ p + 1 + 1 by omega)]
        rw [if_neg (show p + 1 + 1 - 1 ≠ 0 by omega)]
        split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- In a grid the left strand `p` meets all right strands in turn, and a right strand all left
strands. -/
theorem strandVisits_gridLetters (s : Bool) : ∀ a b o p : ℕ,
    strandVisits ((gridLetters a b).map (·, s)) o p =
      if p < a then (List.range b).map fun k => (o + ((a - 1 - p) * b + k), !s)
      else if p < a + b then (List.range a).map fun m => (o + (m * b + (p - a)), s) else []
  | 0, b, o, p => by
    simp only [gridLetters, List.map_nil, strandVisits, List.range_zero]
    split_ifs <;> first | rfl | omega
  | a + 1, b, o, p => by
    have hlen : ∀ a' b' : ℕ, (gridLetters a' b').length = a' * b' := by
      intro a' b'
      induction a' with
      | zero => simp [gridLetters]
      | succ a' ih =>
        simp only [gridLetters, rowLetters, List.length_append, List.length_map, ih,
          List.length_range]
        ring
    have hg : (gridLetters (a + 1) b).map (·, s) =
        ((gridLetters a b).map (·, s)).map (Prod.map (1 + ·) id) ++
          (rowLetters b).map (·, s) := by
      simp [gridLetters, Function.comp_def]
    have hexit : bottomPos (((gridLetters a b).map (·, s)).map (Prod.map (1 + ·) id)) p =
        if 1 ≤ p then (if p - 1 < a then p + b else if p - 1 < a + b then p - a else p) else p := by
      rw [bottomPos, Equiv.symm_apply_eq]
      simp only [List.map_map, Function.comp_def, Prod.map_fst]
      rw [natPerm_shift, natPerm_gridLetters]
      split_ifs <;> omega
    rw [hg, strandVisits_append, strandVisits_shift, strandVisits_gridLetters s a b,
        strandVisits_row, hexit]
    simp only [List.length_map, hlen]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [Nat.add_assoc]
    · simp only [show 1 ≤ p from hp, if_true]
      rcases Nat.lt_or_ge (p - 1) a with h1 | h1
      · simp only [h1, if_true, show p + b ≠ 0 by omega, show ¬ p + b ≤ b by omega,
          show p < a + 1 by omega, if_false, List.append_nil,
          show a - 1 - (p - 1) = a + 1 - 1 - p by omega]
      · rcases Nat.lt_or_ge (p - 1) (a + b) with h2 | h2
        · simp only [show ¬ p - 1 < a by omega, h2, if_true, if_false,
            show p - a ≠ 0 by omega, show p - a ≤ b by omega,
            show ¬ p < a + 1 by omega, show p < a + (1 + b) by omega, List.range_succ,
            List.map_append, List.map_cons, List.map_nil, Nat.add_assoc,
            show p - 1 - a = p - (a + 1) by omega, show p - a - 1 = p - (a + 1) by omega]
        · simp only [show ¬ p - 1 < a by omega, show ¬ p - 1 < a + b by omega, if_false,
            show p ≠ 0 by omega, show ¬ p ≤ b by omega, show ¬ p < a + 1 by omega,
            show ¬ p < a + 1 + b by omega, List.append_nil]

end CableFormula

namespace BraidWord

open BraidGroup CableFormula Finset

variable {n : ℕ}

theorem length_blockGrid (s : Fin n → ℕ) (a : Fin (n - 1) × Bool) :
    (blockGrid s a).length = s (left a.1) * s (right a.1) := by
  simp [blockGrid, length_gridLetters]

/-- The crossings that stand for crossing number `c` on the parallel in place `i` of its block,
from the top. -/
def blockRun : BraidWord n → (Fin n → ℕ) → ℕ → ℕ → ℕ × Bool → List (ℕ × Bool)
  | [], _, _, _, _ => []
  | a :: _, s, o, i, (0, b) =>
    if b = a.2 then (List.range (s (left a.1))).map fun m => (o + (m * s (right a.1) + i), b)
    else (List.range (s (right a.1))).map fun k =>
      (o + ((s (left a.1) - 1 - i) * s (right a.1) + k), b)
  | a :: w, s, o, i, (c + 1, b) =>
    blockRun w (s ∘ Equiv.swap (left a.1) (right a.1)) (o + (blockGrid s a).length) i (c, b)

theorem blockStart_comp_swap_left (s : Fin n → ℕ) (i : Fin (n - 1)) :
    blockStart (s ∘ Equiv.swap (left i) (right i)) (left i) = blockStart s (left i) := by
  refine Finset.sum_congr rfl fun q hq => ?_
  have h : q < left i := Finset.mem_Iio.1 hq
  refine congrArg s (Equiv.swap_apply_of_ne_of_ne h.ne ?_)
  intro e
  simp [e, Fin.lt_def, left, right] at h

theorem blockStart_add_le (s : Fin n → ℕ) {p q : Fin n} (h : p < q) :
    blockStart s p + s p ≤ blockStart s q := by
  rw [blockStart, blockStart, add_comm, ← Finset.sum_insert (show p ∉ Iio p by simp)]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_Iio] at hx ⊢
  rcases hx with rfl | hx
  · exact h
  · exact hx.trans h

/-- A position is that of its place in its block. -/
theorem eq_blockStart_add (s : Fin n → ℕ) (P : Fin (∑ p, s p)) :
    (P : ℕ) = blockStart s (finSigmaFinEquiv.symm P).1 + (finSigmaFinEquiv.symm P).2 := by
  conv_lhs => rw [← finSigmaFinEquiv.apply_symm_apply P, finSigmaFinEquiv_apply]
  refine congrArg (· + _) ?_
  refine Finset.sum_bij (fun q _ => Fin.castLE (finSigmaFinEquiv.symm P).1.2.le q)
    (fun q _ => Finset.mem_Iio.2 (Fin.lt_def.2 q.isLt))
    (fun q _ q' _ h => Fin.castLE_injective _ h)
    (fun q hq => ⟨⟨q, Fin.lt_def.1 (Finset.mem_Iio.1 hq)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun q _ => rfl

/-- The places of the blocks are all positions. -/
theorem exists_blockStart_add (s : Fin n → ℕ) (P : Fin (∑ p, s p)) :
    ∃ p i, i < s p ∧ blockStart s p + i = (P : ℕ) :=
  ⟨_, _, (finSigmaFinEquiv.symm P).2.2, (eq_blockStart_add s P).symm⟩

theorem blockStart_comp_swap_right (s : Fin n → ℕ) (i : Fin (n - 1)) :
    blockStart (s ∘ Equiv.swap (left i) (right i)) (right i) =
      blockStart s (left i) + s (right i) := by
  rw [blockStart_right, blockStart_comp_swap_left, Function.comp_apply, Equiv.swap_apply_left]

/-- A block beside the two of a letter lies on one side of them. -/
theorem blockStart_outside (s : Fin n → ℕ) (e : Fin (n - 1)) {p : Fin n} (hl : p ≠ left e)
    (hr : p ≠ right e) {i : ℕ} (hi : i < s p) :
    blockStart s p + i < blockStart s (left e) ∨
      blockStart s (left e) + s (left e) + s (right e) ≤ blockStart s p + i := by
  rcases lt_trichotomy p (right e) with h | h | h
  · left
    have : p < left e := by
      simp only [Fin.lt_def, Fin.ext_iff, ne_eq, left, right] at h hl ⊢
      simp at h hl ⊢
      omega
    have := blockStart_add_le s this
    omega
  · exact absurd h hr
  · right
    have := blockStart_add_le s h
    rw [blockStart_right] at this
    omega

/-- A grid moves the blocks as its letter moves the positions. -/
theorem bottomPos_blockGrid (s : Fin n → ℕ) (a : Fin (n - 1) × Bool) (p : Fin n) {i : ℕ}
    (hi : i < s p) : bottomPos (blockGrid s a) (blockStart s p + i) =
      blockStart (s ∘ Equiv.swap (left a.1) (right a.1))
        (Equiv.swap (left a.1) (right a.1) p) + i := by
  obtain ⟨e, sg⟩ := a
  dsimp only
  have h : (blockGrid s (e, sg)).map Prod.fst =
      (gridLetters (s (left e)) (s (right e))).map (blockStart s (left e) + ·) := by
    simp [blockGrid, Function.comp_def]
  rw [bottomPos, Equiv.symm_apply_eq, h, natPerm_shift, natPerm_gridLetters]
  rcases eq_or_ne p (left e) with rfl | hl
  · rw [Equiv.swap_apply_left, blockStart_comp_swap_right]
    split_ifs <;> omega
  rcases eq_or_ne p (right e) with rfl | hr
  · rw [Equiv.swap_apply_right, blockStart_comp_swap_left, blockStart_right]
    split_ifs <;> omega
  · rw [Equiv.swap_apply_of_ne_of_ne hl hr, blockStart_comp_swap s e hr]
    have := blockStart_outside s e hl hr hi
    split_ifs <;> omega

/-- The block cable moves the blocks as the word moves the positions. -/
theorem bottomPos_blockLetters : ∀ (w : BraidWord n) (s : Fin n → ℕ) (p : Fin n) (i : ℕ),
    i < s p → bottomPos (blockLetters w s) (blockStart s p + i) =
      blockStart (s ∘ toPerm (ofWord w)) ((toPerm (ofWord w)).symm p) + i
  | [], s, p, i, _ => by
    rw [ofWord_nil, map_one]
    rfl
  | a :: w, s, p, i, hi => by
    rw [blockLetters_cons, bottomPos_append, bottomPos_blockGrid s a p hi,
      bottomPos_blockLetters w _ _ i (by simpa using hi), toPerm_ofWord_cons,
      Equiv.Perm.coe_mul, Function.comp_assoc]
    rfl

/-- The strand in place `i` of a block meets in turn the grids of the crossings of its strand. -/
theorem strandVisits_blockLetters : ∀ (w : BraidWord n) (s : Fin n → ℕ) (o : ℕ) (p : Fin n) (i : ℕ),
    i < s p → strandVisits (blockLetters w s) o (blockStart s p + i) =
      (strandVisits (natLetters w) 0 p).flatMap (blockRun w s o i)
  | [], _, _, _, _, _ => rfl
  | a :: w, s, o, p, i, hi => by
    obtain ⟨e, sg⟩ := a
    set t := s ∘ Equiv.swap (left e) (right e) with ht
    have hrun : ∀ q : Fin n, i < t q →
        (strandVisits (natLetters w) (0 + 1) q).flatMap (blockRun ((e, sg) :: w) s o i) =
          strandVisits (blockLetters w t) (o + (blockGrid s (e, sg)).length)
              (blockStart t q + i) := by
      intro q hq
      have h1 : strandVisits (natLetters w) (0 + 1) q =
          (strandVisits (natLetters w) 0 q).map (Prod.map (1 + ·) id) :=
        strandVisits_add (natLetters w) 1 0 q
      rw [strandVisits_blockLetters w t _ q i hq, h1, List.flatMap_map]
      refine congrArg (List.flatMap · _) (funext fun x => ?_)
      obtain ⟨c, b⟩ := x
      simp only [Prod.map_apply, id, Nat.add_comm 1 c]
      rfl
    have hvis : strandVisits (natLetters ((e, sg) :: w)) 0 p =
        (if (p : ℕ) = e then [(0, !sg)] else if (p : ℕ) = e + 1 then [(0, sg)] else []) ++
          strandVisits (natLetters w) (0 + 1) (Equiv.swap (left e) (right e) p : Fin n) := by
      show strandVisits (((e : ℕ), sg) :: natLetters w) 0 p = _
      rw [strandVisits]
      refine congrArg₂ (· ++ ·) rfl (congrArg _ ?_)
      simp only [Equiv.swap_apply_def, Fin.ext_iff, left, right]
      split_ifs <;> simp
    rw [hvis, List.flatMap_append, hrun _ (by simpa [t] using hi), blockLetters_cons,
      strandVisits_append]
    have hG : strandVisits (blockGrid s (e, sg)) o (blockStart s p + i) =
        if blockStart s (left e) ≤ blockStart s p + i then
          strandVisits ((gridLetters (s (left e)) (s (right e))).map (·, sg)) o
            (blockStart s p + i - blockStart s (left e)) else [] := strandVisits_shift _ _ _ _
    rw [hG, strandVisits_gridLetters, bottomPos_blockGrid s (e, sg) p hi]
    refine congrArg₂ (· ++ ·) ?_ rfl
    rcases eq_or_ne p (left e) with rfl | hl
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by simp [left])]
      simp only [List.flatMap_singleton, blockRun, Nat.add_sub_cancel_left]
      rw [if_neg (by cases sg <;> simp)]
    rcases eq_or_ne p (right e) with rfl | hr
    · have hs := blockStart_right s e
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by simp [right]), if_pos (by simp [right])]
      simp only [List.flatMap_singleton, blockRun, if_true]
      rw [show blockStart s (right e) + i - blockStart s (left e) - s (left e) = i by omega]
    · rw [if_neg (show ¬ (p : ℕ) = e from fun h => hl (Fin.ext (h.trans (by simp [left])))),
        if_neg (show ¬ (p : ℕ) = e + 1 from fun h => hr (Fin.ext (h.trans (by simp [right]))))]
      rcases blockStart_outside s e hl hr hi with h | h
      · rw [if_neg (by omega)]; rfl
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; rfl

end BraidWord

end Canon

end
