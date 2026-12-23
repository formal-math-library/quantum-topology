/-
A strand crossing a bundle of bracketed strands, level by level.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Graft
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Hexagon
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPrefix

/-!
# A strand crossing a bundle

At a cut with the bracketing `t`, let a bundle of strands bracketed as `P` and one more strand
stand at the leaf `i`.  Passing the strand through the bundle one strand at a time, all crossings
of one sign and the moves of brackets in between, takes the levels `passLeft` or `passRight`.  By
the hexagon relations their element is the crossing of two strands cabled, with the bundle over
one of them; the directions of the strands do not enter.

* `SkeinStructure.LoopExpansion.passLeft`, `passRight`: the levels.
* `SkeinStructure.LoopExpansion.chain_passLeft`, `chain_passRight`: their brackets join up.
* `SkeinStructure.LoopExpansion.steps_passLeft`, `steps_passRight`: their element is the crossing
  of two strands, cabled.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct
open Kontsevich (Level)
open Kontsevich.Level.Shape

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The elements of two runs of levels multiply, the second run starting where the first ends. -/
theorem steps_append (h : IsAssociator R Φ) (N : ℕ) (l l' : List Level.Shape)
    (o : List (List Bool)) (d : ℕ) :
    steps h N (l ++ l') o d =
      steps h N l o d * steps h N l' (o.drop l.length) (deadAt l d l.length) := by
  induction l generalizing o d with
  | nil => simp [steps, deadAt]
  | cons a l ih =>
    rw [List.cons_append, steps, steps, ih, mul_assoc, List.drop_tail]
    rfl

/-- The levels that carry the strand at the right of the bundle `P` to its left: the cut above
has `P x` at the leaf `i` of `t` and the cut below has `x P`. -/
def passLeft (pos : Bool) :
    (P t : FreeMagma Unit) → (i : ℕ) → i < t.length → List Level.Shape
  | .of _, t, i, hi => [.crossing pos t i (hi := hi)]
  | .mul A B, t, i, hi =>
    .move true t i A B (.of ()) (hi := hi) ::
      (passLeft pos B (graftLeaf (A * .of ()) t i) (i + A.length)
          (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)) ++
        .move false t i A (.of ()) B (hi := hi) ::
          (passLeft pos A (graftLeaf (.of () * B) t i) i
              (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) ++
            [.move true t i (.of ()) A B (hi := hi)]))

/-- The levels that carry the strand at the left of the bundle `P` to its right: the cut above
has `x P` at the leaf `i` of `t` and the cut below has `P x`. -/
def passRight (pos : Bool) :
    (P t : FreeMagma Unit) → (i : ℕ) → i < t.length → List Level.Shape
  | .of _, t, i, hi => [.crossing pos t i (hi := hi)]
  | .mul A B, t, i, hi =>
    .move false t i (.of ()) A B (hi := hi) ::
      (passRight pos A (graftLeaf (.of () * B) t i) i
          (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) ++
        .move true t i A (.of ()) B (hi := hi) ::
          (passRight pos B (graftLeaf (A * .of ()) t i) (i + A.length)
              (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)) ++
            [.move false t i A B (.of ()) (hi := hi)]))

/-- The brackets of a run of levels join up from `y` above to `z` below. -/
def IsChain (y : NonAssocWord Unit) (l : List Level.Shape) (z : NonAssocWord Unit) : Prop :=
  l.map Level.Shape.above ++ [z] = y :: l.map Level.Shape.below

/-- No level is a run from a cut to itself. -/
theorem IsChain.nil (y : NonAssocWord Unit) : IsChain y [] y := rfl

/-- A level before a run. -/
theorem IsChain.cons {l : List Level.Shape} {a : Level.Shape} {y z : NonAssocWord Unit}
    (ha : a.above = y) (h : IsChain a.below l z) : IsChain y (a :: l) z := by
  unfold IsChain at h ⊢
  rw [List.map_cons, List.cons_append, List.map_cons, h, ha]

/-- Two runs that share their middle cut. -/
theorem IsChain.append {l l' : List Level.Shape} {x y z : NonAssocWord Unit}
    (h : IsChain x l y) (h' : IsChain y l' z) : IsChain x (l ++ l') z := by
  unfold IsChain at h h' ⊢
  rw [List.map_append, List.map_append, List.append_assoc, h', ← List.singleton_append (x := y),
    ← List.append_assoc, h]
  rfl

/-- The word of a pair inside a product grafted at a leaf, on the left. -/
theorem substAt_graftLeaf_left (v : FreeMagma Unit) (B t : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) :
    NonAssocWord.substAt (v : NonAssocWord Unit) (graftLeaf (.of () * B) t i) i =
      NonAssocWord.substAt ((v * B : FreeMagma Unit) : NonAssocWord Unit) t i := by
  have := substAt_graftLeaf (v : NonAssocWord Unit) (.of () * B) t hi
    (FreeMagma.length_pos (.of () * B))
  rw [Nat.add_zero] at this
  rw [this]
  rfl

/-- The word of a pair inside a product grafted at a leaf, on the right. -/
theorem substAt_graftLeaf_right (v : FreeMagma Unit) (A t : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) :
    NonAssocWord.substAt (v : NonAssocWord Unit) (graftLeaf (A * .of ()) t i) (i + A.length) =
      NonAssocWord.substAt ((A * v : FreeMagma Unit) : NonAssocWord Unit) t i := by
  rw [substAt_graftLeaf (v : NonAssocWord Unit) (A * .of ()) t hi (Nat.lt_succ_self _),
    substAt_mul, if_neg (lt_irrefl _), Nat.sub_self]
  rfl

/-- The levels `passLeft` join `P x` above to `x P` below. -/
theorem chain_passLeft (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
    IsChain (NonAssocWord.substAt ((P * .of () : FreeMagma Unit) : NonAssocWord Unit) t i)
      (passLeft pos P t i hi)
      (NonAssocWord.substAt ((.of () * P : FreeMagma Unit) : NonAssocWord Unit) t i)
  | .of _, _, _, _ => IsChain.cons rfl (IsChain.nil _)
  | .mul A B, t, i, hi => by
    have hB := chain_passLeft pos B (graftLeaf (A * .of ()) t i) (i + A.length)
      (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _))
    have hA := chain_passLeft pos A (graftLeaf (.of () * B) t i) i
      (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _))
    rw [substAt_graftLeaf_right _ _ _ hi, substAt_graftLeaf_right _ _ _ hi] at hB
    rw [substAt_graftLeaf_left _ _ _ hi, substAt_graftLeaf_left _ _ _ hi] at hA
    exact IsChain.cons rfl (hB.append (IsChain.cons rfl
      (hA.append (IsChain.cons rfl (IsChain.nil _)))))

/-- The levels `passRight` join `x P` above to `P x` below. -/
theorem chain_passRight (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
    IsChain (NonAssocWord.substAt ((.of () * P : FreeMagma Unit) : NonAssocWord Unit) t i)
      (passRight pos P t i hi)
      (NonAssocWord.substAt ((P * .of () : FreeMagma Unit) : NonAssocWord Unit) t i)
  | .of _, _, _, _ => IsChain.cons rfl (IsChain.nil _)
  | .mul A B, t, i, hi => by
    have hB := chain_passRight pos B (graftLeaf (A * .of ()) t i) (i + A.length)
      (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _))
    have hA := chain_passRight pos A (graftLeaf (.of () * B) t i) i
      (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _))
    rw [substAt_graftLeaf_right _ _ _ hi, substAt_graftLeaf_right _ _ _ hi] at hB
    rw [substAt_graftLeaf_left _ _ _ hi, substAt_graftLeaf_left _ _ _ hi] at hA
    exact IsChain.cons rfl (hA.append (IsChain.cons rfl
      (hB.append (IsChain.cons rfl (IsChain.nil _)))))

/-- Levels none of which is a minimum end no pair of edges. -/
theorem deadAt_eq_self {l : List Level.Shape} {d : ℕ} (hl : ∀ a ∈ l, a.deadBelow d = d) (j : ℕ) :
    deadAt l d j = d := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      show deadAt l (a.deadBelow d) j = d
      rw [hl a List.mem_cons_self]
      exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) j

/-- No pair of edges ends in `passLeft`. -/
theorem deadBelow_of_mem_passLeft (pos : Bool) (d : ℕ) : ∀ (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length), ∀ l ∈ passLeft pos P t i hi, l.deadBelow d = d
  | .of _, _, _, _, l, hl => by
    obtain rfl := List.mem_singleton.1 hl
    rfl
  | .mul A B, t, i, hi, l, hl => by
    simp only [passLeft, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl | hl | rfl
    all_goals first | rfl | exact deadBelow_of_mem_passLeft pos d _ _ _ _ _ hl

/-- No pair of edges ends in `passRight`. -/
theorem deadBelow_of_mem_passRight (pos : Bool) (d : ℕ) : ∀ (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length), ∀ l ∈ passRight pos P t i hi, l.deadBelow d = d
  | .of _, _, _, _, l, hl => by
    obtain rfl := List.mem_singleton.1 hl
    rfl
  | .mul A B, t, i, hi, l, hl => by
    simp only [passRight, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl | hl | rfl
    all_goals first | rfl | exact deadBelow_of_mem_passRight pos d _ _ _ _ _ hl

variable (N : ℕ)

/-- The permutation of the places when the strand at the right of the `m` places from `s` on
passes to their left: below, the strand stands at `s` and comes from `s + m`. -/
noncomputable def movePerm (s : ℕ) : ℕ → Equiv.Perm (Fin N)
  | 0 => 1
  | m + 1 => movePerm (s + 1) m * sw N s

/-- The `a` places from `s` on lie over the strand `0` and the next `b` over the strand `1`. -/
def twoBlocks (s a b : ℕ) : Fin N → Option (Fin 2) := fun c =>
  if c.val < s then none else if c.val < s + a then some 0 else if c.val < s + a + b then some 1
  else none

/-- Passing two runs of places one after the other is passing their union. -/
theorem movePerm_add (s a b : ℕ) :
    movePerm N s (a + b) = movePerm N (s + a) b * movePerm N s a := by
  induction a generalizing s with
  | zero => simp [movePerm]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show movePerm N (s + 1) (a + b) * sw N s = _
    rw [ih, show s + 1 + a = s + (a + 1) by omega, mul_assoc]
    rfl

variable {N}

/-- Where the strand passing a run of places and the places of the run go. -/
theorem movePerm_symm_apply (s m : ℕ) (hm : s + m < N) (c : Fin N) :
    ((movePerm N s m).symm c).val =
      if c.val < s then c.val else if c.val < s + m then c.val + 1
      else if c.val = s + m then s else c.val := by
  induction m generalizing s with
  | zero =>
    show c.val = _
    split_ifs <;> omega
  | succ m ih =>
    show (((movePerm N (s + 1) m * sw N s).symm) c).val = _
    rw [show (movePerm N (s + 1) m * sw N s).symm c =
      (sw N s).symm ((movePerm N (s + 1) m).symm c) from rfl, sw_symm, sw_apply (by omega),
      ih (s + 1) (by omega)]
    split_ifs <;> omega

/-- Where the places below come from. -/
theorem movePerm_apply (s m : ℕ) (hm : s + m < N) (c : Fin N) :
    (movePerm N s m c).val =
      if c.val < s then c.val else if c.val = s then s + m
      else if c.val ≤ s + m then c.val - 1 else c.val := by
  have := movePerm_symm_apply s m hm (movePerm N s m c)
  rw [Equiv.symm_apply_apply] at this
  split_ifs at this ⊢ <;> omega

/-- The element of a crossing, pulled back to two neighbouring places, is the element of that
pair or its inverse. -/
theorem pullU_crossElement (N p : ℕ) (pos : Bool) :
    pullU R (twoBlocks N p 1 1) (crossElement R pos) =
      if pos then rPair N p else (rPair N p)⁻¹ := by
  have : twoBlocks N p 1 1 = BraidRep.pair N p := by
    funext c
    unfold twoBlocks BraidRep.pair
    split_ifs <;> first | rfl | omega
  rw [this]
  cases pos <;> simp [crossElement, rPair]

/-- A level that is one crossing. -/
theorem steps_singleton_crossing (h : IsAssociator R Φ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) (o : List (List Bool)) (d : ℕ) :
    steps h N [.crossing pos t i (hi := hi)] o d =
      inl (pullU R (twoBlocks N (2 * d + i) 1 1) (crossElement R pos)) *
        inr (sw N (2 * d + i)) := by
  rw [pullU_crossElement]
  exact mul_one _

/-- The element of a run in which the levels carry chords but move no strand. -/
theorem steps_cons_move (h : IsAssociator R Φ) (rev : Bool) (t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) (A B C : FreeMagma Unit) (l : List Level.Shape) (o : List (List Bool))
    (d : ℕ) :
    steps h N (.move rev t i A B C (hi := hi) :: l) o d =
      inl (if rev then (assocAt h N (2 * d + i) A.length B.length C.length)⁻¹
        else assocAt h N (2 * d + i) A.length B.length C.length) * steps h N l o.tail d := by
  show (inl _ * inr (1 : Equiv.Perm (Fin N))) * _ = _
  rw [map_one, mul_one]
  rfl

/-- Two steps that move strands, with three that move none between and around them, in normal
form. -/
theorem inl_inr_five {G M : Type*} [Group G] [Group M] {φ : G →* MulAut M} (a b c e f : M)
    (σ τ : G) :
    (inl a * ((inl b * inr σ) * (inl c * ((inl e * inr τ) * inl f))) : M ⋊[φ] G) =
      inl (a * b * φ σ c * φ σ e * φ σ (φ τ f)) * inr (σ * τ) := by
  apply SemidirectProduct.ext <;> simp [mul_assoc]

/-- **A strand crossing a bundle to the left** carries the crossing with the bundle cabled. -/
theorem steps_passLeft (h : IsAssociator R Φ) (pos : Bool) :
    ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (o : List (List Bool)) (d : ℕ),
      2 * d + t.length + P.length ≤ N →
        steps h N (passLeft pos P t i hi) o d =
          inl (pullU R (twoBlocks N (2 * d + i) P.length 1) (crossElement R pos)) *
            inr (movePerm N (2 * d + i) P.length)
  | .of _, t, i, hi, o, d, _ => by
    rw [passLeft, steps_singleton_crossing h pos t i hi o d]
    exact congrArg (inl _ * ·) (congrArg inr (one_mul _).symm)
  | .mul A B, t, i, hi, o, d, hN => by
    have hl : (A * B).length = A.length + B.length := rfl
    change 2 * d + t.length + (A * B).length ≤ N at hN
    have hlA := length_graftLeaf (A * .of ()) t hi
    have hlB := length_graftLeaf (.of () * B) t hi
    have e1 : (A * .of ()).length = A.length + 1 := rfl
    have e2 : ((.of () * B) : FreeMagma Unit).length = 1 + B.length := rfl
    have hb := FreeMagma.length_pos B
    have e3 : ((.of () : FreeMagma Unit)).length = 1 := rfl
    rw [passLeft, steps_cons_move, steps_append,
      steps_passLeft h pos B _ _ _ _ d (by omega),
      deadAt_eq_self (deadBelow_of_mem_passLeft pos d _ _ _ _), steps_cons_move, steps_append,
      steps_passLeft h pos A _ _ _ _ d (by omega),
      deadAt_eq_self (deadBelow_of_mem_passLeft pos d _ _ _ _), steps_cons_move]
    simp only [steps, mul_one, if_true, Bool.false_eq_true, if_false, e3]
    show _ = inl (pullU R (twoBlocks N (2 * d + i) (A.length + B.length) 1) _) *
      inr (movePerm N (2 * d + i) (A.length + B.length))
    rw [← Nat.add_assoc (2 * d) i A.length, movePerm_add N (2 * d + i) A.length B.length]
    have hs : 2 * d + i + A.length + B.length < N := by omega
    clear hlA hlB hN e1 e2 e3 hl
    generalize 2 * d + i = s at hs ⊢
    simp only [inl_inr_five, assocAt, map_inv (permAut R (Fin N) _),
      permAut_pullU R]
    refine congrArg₂ (fun x y => inl x * inr y) ?_ rfl
    have key := congrArg
      (pullU R (cable N s (s + A.length) (s + A.length + B.length) (s + A.length + B.length + 1)))
      (hexagon_left h pos)
    simp only [map_mul, map_inv, pullU_pullU] at key
    refine Eq.trans ?_ (key.trans ?_)
    · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_)
        ?_) (congrArg Inv.inv ?_)
      all_goals refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
      · unfold twoBlocks cable
        split_ifs <;> first | rfl | omega
      · have := movePerm_symm_apply (s + A.length) B.length hs c
        unfold cable
        split_ifs at this ⊢ <;> first | rfl | omega
      · have := movePerm_symm_apply (s + A.length) B.length hs c
        unfold cable twoBlocks
        split_ifs at this ⊢ <;> first | rfl | omega
      · show cable N s (s + 1) (s + 1 + A.length) (s + 1 + A.length + B.length)
          ((movePerm N s A.length).symm ((movePerm N (s + A.length) B.length).symm c)) = _
        have := movePerm_symm_apply s (A.length + B.length) (by omega) c
        rw [movePerm_add] at this
        change ((movePerm N s A.length).symm ((movePerm N (s + A.length) B.length).symm c)).val = _
          at this
        unfold cable
        split_ifs at this ⊢ <;> first | rfl | omega
    · refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
      unfold twoBlocks cable
      split_ifs <;> first | rfl | omega

/-- **A strand crossing a bundle to the right** carries the crossing with the bundle cabled. -/
theorem steps_passRight (h : IsAssociator R Φ) (pos : Bool) :
    ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (o : List (List Bool)) (d : ℕ),
      2 * d + t.length + P.length ≤ N →
        steps h N (passRight pos P t i hi) o d =
          inl (pullU R (twoBlocks N (2 * d + i) 1 P.length) (crossElement R pos)) *
            inr (movePerm N (2 * d + i) P.length)⁻¹
  | .of _, t, i, hi, o, d, _ => by
    rw [passRight, steps_singleton_crossing h pos t i hi o d]
    refine congrArg (inl _ * ·) (congrArg inr ?_)
    show sw N (2 * d + i) = (1 * sw N (2 * d + i))⁻¹
    rw [one_mul]
    exact (sw_symm _).symm
  | .mul A B, t, i, hi, o, d, hN => by
    have hl : (A * B).length = A.length + B.length := rfl
    change 2 * d + t.length + (A * B).length ≤ N at hN
    have hlA := length_graftLeaf (A * .of ()) t hi
    have hlB := length_graftLeaf (.of () * B) t hi
    have e1 : (A * .of ()).length = A.length + 1 := rfl
    have e2 : ((.of () * B) : FreeMagma Unit).length = 1 + B.length := rfl
    have hb := FreeMagma.length_pos B
    have e3 : ((.of () : FreeMagma Unit)).length = 1 := rfl
    rw [passRight, steps_cons_move, steps_append,
      steps_passRight h pos A _ _ _ _ d (by omega),
      deadAt_eq_self (deadBelow_of_mem_passRight pos d _ _ _ _), steps_cons_move, steps_append,
      steps_passRight h pos B _ _ _ _ d (by omega),
      deadAt_eq_self (deadBelow_of_mem_passRight pos d _ _ _ _), steps_cons_move]
    simp only [steps, mul_one, if_true, Bool.false_eq_true, if_false, e3]
    show _ = inl (pullU R (twoBlocks N (2 * d + i) 1 (A.length + B.length)) _) *
      inr (movePerm N (2 * d + i) (A.length + B.length))⁻¹
    rw [← Nat.add_assoc (2 * d) i A.length, movePerm_add N (2 * d + i) A.length B.length,
      mul_inv_rev]
    have hs : 2 * d + i + A.length + B.length < N := by omega
    clear hlA hlB hN e1 e2 e3 hl
    generalize 2 * d + i = s at hs ⊢
    simp only [inl_inr_five, assocAt, map_inv (permAut R (Fin N) _),
      permAut_pullU R]
    refine congrArg₂ (fun x y => inl x * inr y) ?_ rfl
    have key := congrArg
      (pullU R (cable N s (s + 1) (s + 1 + A.length) (s + 1 + A.length + B.length)))
      (hexagon_right h pos)
    simp only [map_mul, map_inv, pullU_pullU] at key
    refine Eq.trans ?_ (key.trans ?_)
    · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_)
        (congrArg Inv.inv ?_)) ?_) ?_
      all_goals refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
      · unfold twoBlocks cable
        split_ifs <;> rfl
      · have := movePerm_apply s A.length (by omega) c
        show cable N s (s + A.length) (s + A.length + 1) (s + A.length + 1 + B.length)
          (movePerm N s A.length c) = _
        unfold cable
        split_ifs at this ⊢ <;> first | rfl | omega
      · have := movePerm_apply s A.length (by omega) c
        show twoBlocks N (s + A.length) 1 B.length (movePerm N s A.length c) = _
        unfold cable twoBlocks
        split_ifs at this ⊢ <;> first | rfl | omega
      · show cable N s (s + A.length) (s + A.length + B.length) (s + A.length + B.length + 1)
          (movePerm N (s + A.length) B.length (movePerm N s A.length c)) = _
        have := movePerm_apply s (A.length + B.length) (by omega) c
        rw [movePerm_add] at this
        change (movePerm N (s + A.length) B.length (movePerm N s A.length c)).val = _ at this
        unfold cable
        split_ifs at this ⊢ <;> first | rfl | omega
    · refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
      unfold twoBlocks cable
      split_ifs <;> first | rfl | omega

end SkeinStructure.LoopExpansion
