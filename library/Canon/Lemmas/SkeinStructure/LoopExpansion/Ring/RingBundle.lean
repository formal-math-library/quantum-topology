/-
The levels of a ring round a bundle of bracketed strands and their element.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.BundleCrossing

/-!
# A ring round a bundle

At a cut with the bracketing `t`, with a bundle of strands bracketed as `P` in the place of the
leaf `i`, a ring round the bundle is a maximum at the right of the bundle, the left side of the
ring passing the bundle to the left and back to the right, and a minimum.  Between the maximum and
the minimum the element of these levels is that of a ring round one strand with the strand cabled
by the bundle: it does not depend on the bundle, its brackets or its directions.

* `SkeinStructure.LoopExpansion.ringBundleMiddle`, `ringBundleShapes`: the levels.
* `SkeinStructure.LoopExpansion.chain_ringBundleShapes`: their brackets join up.
* `SkeinStructure.LoopExpansion.ringElement`: the element of a ring round one strand.
* `SkeinStructure.LoopExpansion.steps_ringBundleMiddle`, `steps_ringBundleShapes`: the element of
  a ring round a bundle is this one cabled.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct
open Kontsevich (Level)
open Kontsevich.Level.Shape

namespace SkeinStructure.LoopExpansion

/-- The bundle with the pair of the two sides of a ring at its right, grafted at a leaf. -/
theorem leaf_lt_ringTree (P t : FreeMagma Unit) {i : ℕ} (hi : i < t.length) :
    i + P.length < (graftLeaf (P * .of ()) t i).length :=
  add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)

/-- The levels of a ring round a bundle strictly between its maximum and its minimum: a move of
brackets, the left side passing the bundle to the left and to the right, and the move back. -/
def ringBundleMiddle (pos : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    List Level.Shape :=
  .move false t i P (.of ()) (.of ()) (hi := hi) ::
    (passLeft pos P (graftLeaf (.of () * .of ()) t i) i
        (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) ++
      (passRight pos P (graftLeaf (.of () * .of ()) t i) i
          (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) ++
        [.move true t i P (.of ()) (.of ()) (hi := hi)]))

/-- The levels of a ring round the bundle `P` in the place of the leaf `i` of `t`, from the top
down. -/
def ringBundleShapes (pos : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    List Level.Shape :=
  .cap (graftLeaf (P * .of ()) t i) (i + P.length) (hi := leaf_lt_ringTree P t hi) ::
    (ringBundleMiddle pos P t i hi ++
      [.cup (graftLeaf (P * .of ()) t i) (i + P.length) (hi := leaf_lt_ringTree P t hi)])

/-- The middle levels of a ring join `P (x x)` to itself. -/
theorem chain_ringBundleMiddle (pos : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    IsChain (NonAssocWord.substAt ((P * (.of () * .of ()) : FreeMagma Unit) :
        NonAssocWord Unit) t i)
      (ringBundleMiddle pos P t i hi)
      (NonAssocWord.substAt
        ((P * (.of () * .of ()) : FreeMagma Unit) : NonAssocWord Unit) t i) := by
  have hl := chain_passLeft pos P (graftLeaf (.of () * .of ()) t i) i
    (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _))
  have hr := chain_passRight pos P (graftLeaf (.of () * .of ()) t i) i
    (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _))
  rw [substAt_graftLeaf_left _ _ _ hi, substAt_graftLeaf_left _ _ _ hi] at hl hr
  exact IsChain.cons rfl (hl.append (hr.append (IsChain.cons rfl (IsChain.nil _))))

/-- A word put at the leaf of the ring stands at the right of the bundle. -/
theorem substAt_ringTree (v : NonAssocWord Unit) (P t : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) :
    NonAssocWord.substAt v (graftLeaf (P * .of ()) t i) (i + P.length) =
      NonAssocWord.substAt ((P : NonAssocWord Unit) * v) t i := by
  rw [substAt_graftLeaf v _ t hi (Nat.lt_succ_self _), substAt_mul, if_neg (lt_irrefl _),
    Nat.sub_self]
  rfl

/-- **The levels of a ring round a bundle join the cut to itself.** -/
theorem chain_ringBundleShapes (pos : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    IsChain (NonAssocWord.substAt (P : NonAssocWord Unit) t i) (ringBundleShapes pos P t i hi)
      (NonAssocWord.substAt (P : NonAssocWord Unit) t i) := by
  have hm := chain_ringBundleMiddle pos P t i hi
  refine IsChain.cons ?_ (IsChain.append
    (y := NonAssocWord.substAt
      ((P * (.of () * .of ()) : FreeMagma Unit) : NonAssocWord Unit) t i) ?_ (IsChain.cons ?_ ?_))
  · show NonAssocWord.substAt 1 _ _ = _
    rw [substAt_ringTree _ _ _ hi, mul_one]
  · show IsChain (NonAssocWord.substAt Level.Shape.pair _ _) _ _
    rw [substAt_ringTree _ _ _ hi]
    exact hm
  · show NonAssocWord.substAt Level.Shape.pair _ _ = _
    rw [substAt_ringTree _ _ _ hi]
    rfl
  · show IsChain (NonAssocWord.substAt 1 _ _) _ _
    rw [substAt_ringTree _ _ _ hi, mul_one]
    exact IsChain.nil _

/-- The middle levels of a ring end no pair of edges. -/
theorem deadBelow_of_mem_ringBundleMiddle (pos : Bool) (d : ℕ) (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) :
    ∀ l ∈ ringBundleMiddle pos P t i hi, l.deadBelow d = d := by
  intro l hl
  simp only [ringBundleMiddle, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | hl | hl | rfl
  all_goals first
    | rfl
    | exact deadBelow_of_mem_passLeft pos d _ _ _ _ _ hl
    | exact deadBelow_of_mem_passRight pos d _ _ _ _ _ hl

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The element of a ring round one strand between its maximum and its minimum, on the three
places of the strand, the left side and the right side of the ring: the associator, two crossings
of the sign `pos`, and the inverse associator. -/
noncomputable def ringElement (h : IsAssociator R Φ) (pos : Bool) :
    (CompletedChordAlgebra R (Fin 3))ˣ :=
  h.unit * pullU R ![some 0, some 1, none] (crossElement R pos * crossElement R pos) * h.unit⁻¹

variable {N : ℕ}

/-- **The element of a ring round a bundle** is that of a ring round one strand, cabled. -/
theorem steps_ringBundleMiddle (h : IsAssociator R Φ) (pos : Bool) (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) (o : List (List Bool)) (d : ℕ)
    (hN : 2 * d + t.length + P.length + 1 ≤ N) :
    steps h N (ringBundleMiddle pos P t i hi) o d =
      inl (pullU R (cable N (2 * d + i) (2 * d + i + P.length) (2 * d + i + P.length + 1)
        (2 * d + i + P.length + 2)) (ringElement h pos)) := by
  have hlen := length_graftLeaf (.of () * .of () : FreeMagma Unit) t hi
  have e2 : ((.of () * .of ()) : FreeMagma Unit).length = 2 := rfl
  have e1 : ((.of () : FreeMagma Unit)).length = 1 := rfl
  rw [ringBundleMiddle, steps_cons_move, steps_append,
    steps_passLeft h pos P _ _ _ _ d (by omega),
    deadAt_eq_self (deadBelow_of_mem_passLeft pos d _ _ _ _), steps_append,
    steps_passRight h pos P _ _ _ _ d (by omega),
    deadAt_eq_self (deadBelow_of_mem_passRight pos d _ _ _ _), steps_cons_move]
  simp only [steps, mul_one, if_true, Bool.false_eq_true, if_false, e1, ringElement]
  have hs : 2 * d + i + P.length < N := by omega
  generalize 2 * d + i = s at hs ⊢
  have hswap : permAut R (Fin N) (movePerm N s P.length)
      (pullU R (twoBlocks N s 1 P.length) (crossElement R pos)) =
        pullU R (twoBlocks N s P.length 1) (crossElement R pos) := by
    conv_rhs => rw [← pullU_swap_crossElement h pos]
    rw [permAut_pullU]
    refine (pullU_pullU_eq R _ _ _ (fun c => ?_) _).symm
    have := movePerm_symm_apply s P.length hs c
    unfold twoBlocks
    split_ifs at this ⊢ <;> first | rfl | omega
  have hpair : pullU R (twoBlocks N s P.length 1) (crossElement R pos) =
      pullU R (cable N s (s + P.length) (s + P.length + 1) (s + P.length + 2))
        (pullU R ![some 0, some 1, none] (crossElement R pos)) := by
    refine (pullU_pullU_eq R _ _ _ (fun c => ?_) _).symm
    unfold twoBlocks cable
    split_ifs <;> rfl
  calc _ = inl (assocAt h N s P.length 1 1) *
        (inl (pullU R (twoBlocks N s P.length 1) (crossElement R pos)) *
          (inr (movePerm N s P.length) *
            inl (pullU R (twoBlocks N s 1 P.length) (crossElement R pos))) *
          inr (movePerm N s P.length)⁻¹) * inl (assocAt h N s P.length 1 1)⁻¹ := by
        simp only [mul_assoc]
    _ = _ := by
      rw [inr_mul_inl, hswap, hpair]
      simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
      simp only [assocAt, Nat.add_assoc, Nat.reduceAdd]

/-- **A ring round a bundle on the edges**: the permutations of its maximum and of its minimum
round the cabled element of a ring round one strand. -/
theorem steps_ringBundleShapes (h : IsAssociator R Φ) (pos : Bool) (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) (o : List (List Bool)) (d : ℕ)
    (hN : 2 * d + t.length + P.length + 1 ≤ N) :
    steps h N (ringBundleShapes pos P t i hi) o d =
      inr (stepPerm N (.cap (graftLeaf (P * .of ()) t i) (i + P.length)
          (hi := leaf_lt_ringTree P t hi)) o.headI o.tail.headI d) *
        inl (pullU R (cable N (2 * d + i) (2 * d + i + P.length) (2 * d + i + P.length + 1)
          (2 * d + i + P.length + 2)) (ringElement h pos)) *
        inr (stepPerm N (.cup (graftLeaf (P * .of ()) t i) (i + P.length)
            (hi := leaf_lt_ringTree P t hi))
          (o.tail.drop (ringBundleMiddle pos P t i hi).length).headI
          (o.tail.drop (ringBundleMiddle pos P t i hi).length).tail.headI d) := by
  rw [ringBundleShapes, steps, steps_append,
    show Level.Shape.deadBelow
      (.cap (graftLeaf (P * .of ()) t i) (i + P.length) (hi := leaf_lt_ringTree P t hi)) d = d
      from rfl,
    steps_ringBundleMiddle h pos P t i hi _ d hN,
    deadAt_eq_self (deadBelow_of_mem_ringBundleMiddle pos d P t i hi)]
  simp only [steps, stepEl, chordsEl, map_one, one_mul, mul_one, mul_assoc]

end SkeinStructure.LoopExpansion
