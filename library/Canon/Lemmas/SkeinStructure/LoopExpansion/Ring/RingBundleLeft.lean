/-
The levels of a ring at the left of a bundle of bracketed strands and their element.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.RingBundle

/-!
# A ring round a bundle, closed on the left

At a cut with the bundle `P` in the place of the leaf `i` of `t`, a ring may also have its maximum
and its minimum at the left of the bundle: from the top, the right side of the ring passes the
bundle to the right and returns.  This is one winding of a strand kept at the far left, as the
gathering of windings produces it.  Its element is that of a ring round one strand, cabled with
the places read from the right.

* `SkeinStructure.LoopExpansion.ringBundleLeftMiddle`, `ringBundleLeftShapes`: the levels.
* `SkeinStructure.LoopExpansion.chain_ringBundleLeftShapes`: their brackets join up.
* `SkeinStructure.LoopExpansion.steps_ringBundleLeftMiddle`: their element.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct
open Kontsevich (Level)
open Kontsevich.Level.Shape

namespace SkeinStructure.LoopExpansion

/-- The leaf of the right side of a ring in the pair grafted at a leaf. -/
theorem succ_lt_pairTree (t : FreeMagma Unit) {i : ℕ} (hi : i < t.length) :
    i + 1 < (graftLeaf (.of () * .of ()) t i).length :=
  add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)

/-- The leaf of the two sides of a ring before the bundle. -/
theorem leaf_lt_leftRingTree (P t : FreeMagma Unit) {i : ℕ} (hi : i < t.length) :
    i < (graftLeaf (.of () * P) t i).length :=
  add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)

/-- The levels of a ring at the left of a bundle strictly between its maximum and its minimum: a
move of brackets, the right side passing the bundle to the right and to the left, and the move
back. -/
def ringBundleLeftMiddle (pos : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    List Level.Shape :=
  .move true t i (.of ()) (.of ()) P (hi := hi) ::
    (passRight pos P (graftLeaf (.of () * .of ()) t i) (i + 1) (succ_lt_pairTree t hi) ++
      (passLeft pos P (graftLeaf (.of () * .of ()) t i) (i + 1) (succ_lt_pairTree t hi) ++
        [.move false t i (.of ()) (.of ()) P (hi := hi)]))

/-- The levels of a ring at the left of the bundle `P` in the place of the leaf `i` of `t`, from
the top down. -/
def ringBundleLeftShapes (pos : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    List Level.Shape :=
  .cap (graftLeaf (.of () * P) t i) i (hi := leaf_lt_leftRingTree P t hi) ::
    (ringBundleLeftMiddle pos P t i hi ++
      [.cup (graftLeaf (.of () * P) t i) i (hi := leaf_lt_leftRingTree P t hi)])

/-- A word put at the leaf before the bundle. -/
theorem substAt_leftRingTree (v : NonAssocWord Unit) (P t : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) :
    NonAssocWord.substAt v (graftLeaf (.of () * P) t i) i =
      NonAssocWord.substAt (v * (P : NonAssocWord Unit)) t i := by
  have := substAt_graftLeaf v (.of () * P) t hi (FreeMagma.length_pos (.of () * P))
  rw [Nat.add_zero] at this
  rw [this]
  rfl

/-- The middle levels of a ring at the left join `(x x) P` to itself. -/
theorem chain_ringBundleLeftMiddle (pos : Bool) (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) :
    IsChain (NonAssocWord.substAt ((.of () * .of () * P : FreeMagma Unit) : NonAssocWord Unit) t i)
      (ringBundleLeftMiddle pos P t i hi)
      (NonAssocWord.substAt
        ((.of () * .of () * P : FreeMagma Unit) : NonAssocWord Unit) t i) := by
  have hr := chain_passRight pos P (graftLeaf (.of () * .of ()) t i) (i + 1)
    (succ_lt_pairTree t hi)
  have hl := chain_passLeft pos P (graftLeaf (.of () * .of ()) t i) (i + 1)
    (succ_lt_pairTree t hi)
  have e : ∀ v : FreeMagma Unit,
      NonAssocWord.substAt (v : NonAssocWord Unit) (graftLeaf (.of () * .of ()) t i) (i + 1) =
        NonAssocWord.substAt ((.of () * v : FreeMagma Unit) : NonAssocWord Unit) t i :=
    fun v => substAt_graftLeaf_right v (.of ()) t hi
  rw [e, e] at hl hr
  exact IsChain.cons rfl (hr.append (hl.append (IsChain.cons rfl (IsChain.nil _))))

/-- **The levels of a ring at the left of a bundle join the cut to itself.** -/
theorem chain_ringBundleLeftShapes (pos : Bool) (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) :
    IsChain (NonAssocWord.substAt (P : NonAssocWord Unit) t i)
      (ringBundleLeftShapes pos P t i hi)
      (NonAssocWord.substAt (P : NonAssocWord Unit) t i) := by
  have hm := chain_ringBundleLeftMiddle pos P t i hi
  refine IsChain.cons ?_ (IsChain.append
    (y := NonAssocWord.substAt
      ((.of () * .of () * P : FreeMagma Unit) : NonAssocWord Unit) t i) ?_ (IsChain.cons ?_ ?_))
  · show NonAssocWord.substAt 1 _ _ = _
    rw [substAt_leftRingTree _ _ _ hi, one_mul]
  · show IsChain (NonAssocWord.substAt Level.Shape.pair _ _) _ _
    rw [substAt_leftRingTree _ _ _ hi]
    exact hm
  · show NonAssocWord.substAt Level.Shape.pair _ _ = _
    rw [substAt_leftRingTree _ _ _ hi]
    rfl
  · show IsChain (NonAssocWord.substAt 1 _ _) _ _
    rw [substAt_leftRingTree _ _ _ hi, one_mul]
    exact IsChain.nil _

/-- The middle levels of a ring at the left end no pair of edges. -/
theorem deadBelow_of_mem_ringBundleLeftMiddle (pos : Bool) (d : ℕ) (P t : FreeMagma Unit)
    (i : ℕ) (hi : i < t.length) :
    ∀ l ∈ ringBundleLeftMiddle pos P t i hi, l.deadBelow d = d := by
  intro l hl
  simp only [ringBundleLeftMiddle, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    at hl
  rcases hl with rfl | hl | hl | rfl
  all_goals first
    | rfl
    | exact deadBelow_of_mem_passRight pos d _ _ _ _ _ hl
    | exact deadBelow_of_mem_passLeft pos d _ _ _ _ _ hl

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} {N : ℕ}

/-- **The element of a ring at the left of a bundle** is that of a ring round one strand, cabled
with the bundle over the strand, the near side of the ring next and its far side last. -/
theorem steps_ringBundleLeftMiddle (h : IsAssociator R Φ) (pos : Bool) (P t : FreeMagma Unit)
    (i : ℕ) (hi : i < t.length) (o : List (List Bool)) (d : ℕ)
    (hN : 2 * d + t.length + P.length + 1 ≤ N) :
    steps h N (ringBundleLeftMiddle pos P t i hi) o d =
      inl (pullU R (fun c => (cable N (2 * d + i) (2 * d + i + 1) (2 * d + i + 2)
        (2 * d + i + 2 + P.length) c).bind ![some 2, some 1, some 0]) (ringElement h pos)) := by
  have hlen := length_graftLeaf (.of () * .of () : FreeMagma Unit) t hi
  have e2 : ((.of () * .of ()) : FreeMagma Unit).length = 2 := rfl
  have e1 : ((.of () : FreeMagma Unit)).length = 1 := rfl
  rw [ringBundleLeftMiddle, steps_cons_move, steps_append,
    steps_passRight h pos P _ _ _ _ d (by omega),
    deadAt_eq_self (deadBelow_of_mem_passRight pos d _ _ _ _), steps_append,
    steps_passLeft h pos P _ _ _ _ d (by omega),
    deadAt_eq_self (deadBelow_of_mem_passLeft pos d _ _ _ _), steps_cons_move]
  simp only [steps, mul_one, if_true, Bool.false_eq_true, if_false, e1, ringElement,
    show 2 * d + (i + 1) = 2 * d + i + 1 by omega]
  have hs : 2 * d + i + 1 + P.length < N := by omega
  generalize 2 * d + i = s at hs ⊢
  have hswap : permAut R (Fin N) (movePerm N (s + 1) P.length)⁻¹
      (pullU R (twoBlocks N (s + 1) P.length 1) (crossElement R pos)) =
        pullU R (twoBlocks N (s + 1) 1 P.length) (crossElement R pos) := by
    conv_rhs => rw [← pullU_swap_crossElement h pos]
    rw [permAut_pullU]
    refine (pullU_pullU_eq R _ _ _ (fun c => ?_) _).symm
    have := movePerm_apply (s + 1) P.length hs c
    show _ = twoBlocks N (s + 1) P.length 1 (movePerm N (s + 1) P.length c)
    unfold twoBlocks
    split_ifs at this ⊢ <;> first | rfl | omega
  have hpair : pullU R (twoBlocks N (s + 1) 1 P.length) (crossElement R pos) =
      pullU R (fun c => (cable N s (s + 1) (s + 2) (s + 2 + P.length) c).bind
          ![some 2, some 1, some 0])
        (pullU R ![some 0, some 1, none] (crossElement R pos)) := by
    conv_lhs => rw [← pullU_swap_crossElement h pos, pullU_pullU]
    rw [pullU_pullU]
    refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
    unfold twoBlocks cable
    split_ifs <;> first | rfl | omega
  have hrev : assocAt h N s 1 1 P.length = (pullU R
      (fun c => (cable N s (s + 1) (s + 2) (s + 2 + P.length) c).bind ![some 2, some 1, some 0])
        h.unit)⁻¹ := by
    rw [← map_inv, ← h.pullU_reverse_unit, pullU_pullU, assocAt]
    refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
    unfold cable
    split_ifs <;> rfl
  calc _ = inl (assocAt h N s 1 1 P.length)⁻¹ *
        (inl (pullU R (twoBlocks N (s + 1) 1 P.length) (crossElement R pos)) *
          (inr (movePerm N (s + 1) P.length)⁻¹ *
            inl (pullU R (twoBlocks N (s + 1) P.length 1) (crossElement R pos))) *
          inr (movePerm N (s + 1) P.length)) * inl (assocAt h N s 1 1 P.length) := by
        simp only [mul_assoc]
    _ = _ := by
      rw [inr_mul_inl, hswap, hpair, hrev]
      simp only [map_mul, map_inv, inv_inv, mul_assoc, inv_mul_cancel_left]

end SkeinStructure.LoopExpansion
