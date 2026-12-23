import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove

/-!
# One shape of triangle suffices

A triangle comes in sixteen shapes, by the directions of its three strands, the signs of its
crossings and the side that is slid. With one bigon put in beside it, a triangle contains a
triangle of another shape, whose slide followed by the removal of a bigon slides the first one.
So a relation of codes kept by splicing and holding for the second move holds for every shape of
triangle as soon as it holds for the one with all crossings positive and the boundary strands
entering side by side.
-/

namespace Canon.VirtualTangleDiagram

open Sum Function

variable {b : ℕ}

/-- The place `x` is met when walking from end `i` by edges and straight passages. -/
def IsMetFrom (D : VirtualTangleDiagram b) (i : Fin b)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) : Prop :=
  ∃ k : Fin 8, (fun y => D.opposite (D.edge y))^[(k : ℕ)] (inr i) = x ∨
    D.edge ((fun y => D.opposite (D.edge y))^[(k : ℕ)] (inr i)) = x

instance (D : VirtualTangleDiagram b) (i : Fin b) (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    Decidable (IsMetFrom D i x) := by
  unfold IsMetFrom; infer_instance

/-- Three strands from the first three ends fill the code. -/
def HasThreeStrands (D : VirtualTangleDiagram 6) : Prop :=
  D.numFreeCircles = 0 ∧ (∀ x, ∃ i : Fin 3, D.IsMetFrom (Fin.castLE (by omega) i) x) ∧
    (∀ (i : Fin 3) x, D.IsMetFrom (Fin.castLE (by omega) i) x →
      D.IsMetFrom (Fin.castLE (by omega) i) (D.edge x) ∧
        D.IsMetFrom (Fin.castLE (by omega) i) (D.opposite x)) ∧
    ∀ i j : Fin 3, D.IsMetFrom (Fin.castLE (by omega) i) (inr (Fin.castLE (by omega) j)) → i = j

instance (D : VirtualTangleDiagram 6) : Decidable D.HasThreeStrands := by
  unfold HasThreeStrands; infer_instance

/-- Such a code has three components. -/
lemma HasThreeStrands.numComponents_eq {D : VirtualTangleDiagram 6} (h : D.HasThreeStrands) :
    D.numComponents = 3 := by
  obtain ⟨hfree, hcover, hinv, hsep⟩ := h
  rw [numComponents_eq_card_wiredSetoid, hfree, add_zero]
  let R := D.wiredSetoid (· + 2) fun _ _ => False
  have hback : ∀ (i : Fin 3) x y, R x y →
      (D.IsMetFrom (Fin.castLE (by omega) i) x ↔ D.IsMetFrom (Fin.castLE (by omega) i) y) := by
    intro i x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with (h | h) | ⟨_, _, hf, -, -⟩
      · subst h
        exact ⟨fun hx => (hinv i x hx).1, fun hx => by
          simpa [D.edge_edge] using (hinv i _ hx).1⟩
      · subst h
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · rcases x with ⟨c, s⟩ | j <;> exact (hinv i _ hx).2
        · rcases x with ⟨c, s⟩ | j
          · simpa [UnorientedVirtualTangleDiagram.opposite, add_assoc] using (hinv i _ hx).2
          · exact hx
      · exact hf.elim
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hmet : ∀ (i : Fin 6) x, D.IsMetFrom i x → R (inr i) x := by
    rintro i x ⟨k, rfl | rfl⟩
    · exact (wiredSetoid_iterate D k (inr i)).1
    · exact (wiredSetoid_iterate D k (inr i)).2
  have hbij : Bijective fun i : Fin 3 =>
      (⟦inr (Fin.castLE (by omega) i)⟧ : Quotient R) := by
    refine ⟨fun i j hij => hsep i j ((hback i _ _ (Quotient.exact hij)).1 ?_), fun q => ?_⟩
    · exact ⟨0, .inl rfl⟩
    · induction q using Quotient.inductionOn with
      | h x =>
        obtain ⟨i, hi⟩ := hcover x
        exact ⟨i, Quotient.sound (hmet _ x hi)⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- `D'` is `D` with the bigon at the crossings `c`, `d` and slots `s`, `t` taken out, both being
three strands from end to end. -/
def IsBigonRemoval (D D' : VirtualTangleDiagram 6) (c d : Fin D.numCrossings) (s t : Fin 4)
    (e : Fin D'.numCrossings → Fin D.numCrossings) : Prop :=
  (c ≠ d ∧ D.edge (inl (c, s)) = inl (d, t) ∧ D.edge (inl (c, s + 3)) = inl (d, t + 1) ∧
      (s : ℕ) % 2 = (t : ℕ) % 2) ∧
    D.HasThreeStrands ∧ D'.HasThreeStrands ∧ D'.isInward = D.isInward ∧
    (∀ x, D'.isPositive x = D.isPositive (e x)) ∧ (∀ x y, e x = e y → x = y) ∧
    (∀ v, (∃ x, e x = v) ↔ v ≠ c ∧ v ≠ d) ∧
    ∀ x, ∃ k : Fin 6, (fun z => D.edge (D.passThrough {c, d} z))^[(k : ℕ)]
      (D.edge (Sum.map (Prod.map e id) id x)) = Sum.map (Prod.map e id) id (D'.edge x)

instance (D D' : VirtualTangleDiagram 6) (c d : Fin D.numCrossings) (s t : Fin 4)
    (e : Fin D'.numCrossings → Fin D.numCrossings) : Decidable (IsBigonRemoval D D' c d s t e) := by
  unfold IsBigonRemoval; infer_instance

/-- Such a removal is a second move. -/
lemma IsBigonRemoval.isReidemeisterTwo {D D' : VirtualTangleDiagram 6} {c d : Fin D.numCrossings}
    {s t : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : IsBigonRemoval D D' c d s t e) : D.IsReidemeisterTwo D' := by
  obtain ⟨hbigon, hD, hD', hin, hsign, hinj, hrange, hwalk⟩ := h
  refine ⟨hin, c, d, s, t, e, hbigon, ⟨fun x y => hinj x y, fun v => ?_, fun x => ?_,
    hD'.numComponents_eq.trans hD.numComponents_eq.symm⟩, hsign⟩
  · simpa [Set.mem_range] using hrange v
  · rw [mem_closureUnder_iff D.edge.injective (D.passThrough_involutive _).injective]
    obtain ⟨k, hk⟩ := hwalk x
    rw [← hk]
    generalize (k : ℕ) = n
    induction n with
    | zero => exact .rel _ _ (.inl rfl)
    | succ n ih =>
      rw [iterate_succ_apply']
      exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl rfl)))

/-- The slot of a bigon by the side of a triangle that faces the slot `u`. -/
abbrev crossedSlot (u : Fin 4) : Fin 4 := ![1, 0, 3, 2] u

/-- The partners of the slots of a triangle with a bigon across two outer strands at the ends of
its first side. -/
def firstBigonSlots (s t u : Fin 4) (a : Fin 5 × Fin 4) : (Fin 5 × Fin 4) ⊕ Fin 6 :=
  ![![inl (1, t), inl (4, crossedSlot u), inr 1, inl (2, u + 1)] (a.2 - s),
    ![inl (0, s), inl (2, u), inr 4, inl (4, crossedSlot u + 1)] (a.2 - t),
    ![inl (1, t + 1), inl (0, s + 3), inr 2, inr 3] (a.2 - u),
    ![inr 5, inr 0, inl (4, crossedSlot u + 3), inl (4, crossedSlot u + 2)] (a.2 - u),
    ![inl (0, s + 1), inl (1, t + 3), inl (3, u + 3), inl (3, u + 2)] (a.2 - crossedSlot u)] a.1

/-- The ends of a triangle with a bigon beside its first side. -/
def firstBigonEnds (s t u : Fin 4) : Fin 6 → Fin 5 × Fin 4 :=
  ![(3, u + 1), (0, s + 2), (2, u + 2), (2, u + 3), (1, t + 2), (3, u)]

/-- A triangle with a bigon across two outer strands at the ends of its first side. -/
def firstBigon (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    VirtualTangleDiagram 6 :=
  ofSlotTable 5 ![p, q, w, w, !w] (firstBigonSlots s t u) (firstBigonEnds s t u)
    (by clear h; revert s t u; decide +kernel) (by clear h; revert s t u; decide +kernel)
    (by clear h; revert s t u; decide +kernel) (by revert h; revert p q w s t u; decide +kernel)

/-- The partners of the slots of a triangle with a bigon across two outer strands at the ends of
its second side. -/
def secondBigonSlots (s t u : Fin 4) (a : Fin 5 × Fin 4) : (Fin 5 × Fin 4) ⊕ Fin 6 :=
  ![![inl (1, t), inr 0, inr 1, inl (2, u + 1)] (a.2 - s),
    ![inl (0, s), inl (2, u), inl (3, s), inr 5] (a.2 - t),
    ![inl (1, t + 1), inl (0, s + 3), inr 2, inl (3, s + 1)] (a.2 - u),
    ![inl (1, t + 2), inl (2, u + 3), inl (4, s + 2), inl (4, s + 1)] (a.2 - s),
    ![inr 4, inl (3, s + 3), inl (3, s + 2), inr 3] (a.2 - s)] a.1

/-- The ends of a triangle with a bigon beside its second side. -/
def secondBigonEnds (s t u : Fin 4) : Fin 6 → Fin 5 × Fin 4 :=
  ![(0, s + 1), (0, s + 2), (2, u + 2), (4, s + 3), (4, s), (1, t + 3)]

/-- A triangle with a bigon across two outer strands at the ends of its second side. -/
def secondBigon (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    VirtualTangleDiagram 6 :=
  ofSlotTable 5 ![p, q, w, !p, p] (secondBigonSlots s t u) (secondBigonEnds s t u)
    (by clear h; revert s t u; decide +kernel) (by clear h; revert s t u; decide +kernel)
    (by clear h; revert s t u; decide +kernel) (by revert h; revert p q w s t u; decide +kernel)

instance (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    NeZero (firstBigon p q w s t u h).numCrossings := inferInstanceAs (NeZero 5)

instance (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    NeZero (secondBigon p q w s t u h).numCrossings := inferInstanceAs (NeZero 5)

instance (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    NeZero (slidTriangle p q w s t u h).numCrossings := inferInstanceAs (NeZero 3)

instance (L : VirtualTangleDiagram b) (σ : Equiv.Perm (Fin L.numCrossings × Fin 4))
    (hσ : ∀ a, L.leaves (inl (σ a)) = L.leaves (inl a)) [NeZero L.numCrossings] :
    NeZero (L.relabelSlots σ hσ).numCrossings := ‹NeZero L.numCrossings›

variable (r : ∀ {b : ℕ}, VirtualTangleDiagram b → VirtualTangleDiagram b → Prop)

/-- The relation holds between the triangle of this shape and the slid one. -/
def RelatesSlide (p q w : Bool) (s t u : Fin 4) : Prop :=
  ∀ h : IsTriangleShape p q w s t u, r (triangleAt p q w s t u h) (slidTriangle p q w s t u h)

variable (hr : ∀ b, Equivalence (r (b := b)))
  (hiso : ∀ {b} {D D' : VirtualTangleDiagram b}, D.IsIso D' → r D D')
  (hsplice : ∀ {b m} (O : VirtualTangleDiagram (b + m)) {L L' : VirtualTangleDiagram m}
    (h : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j)
    (h' : ∀ j, O.isInward (Fin.natAdd b j) ≠ L'.isInward j),
    r L L' → r (splice O L h) (splice O L' h'))
  (htwo : ∀ {b} {D D' : VirtualTangleDiagram b}, D.IsReidemeisterTwo D' → r D D')

include hr hiso hsplice in
/-- Sliding a triangle of a shape for which the relation holds keeps it. -/
lemma rel_relabelSlots {D : VirtualTangleDiagram b} {a d c : Fin D.numCrossings} {s t u : Fin 4}
    (hsign : RelatesSlide r (D.isPositive a) (D.isPositive d) (D.isPositive c) s t u)
    (h : D.IsTriangle a d c s t u)
    (hσ : ∀ x, D.leaves (inl (slideSlots a d c s t u x)) = D.leaves (inl x)) :
    r D (D.relabelSlots (slideSlots a d c s t u) hσ) := by
  have hmap : ∀ x : (Fin D.numCrossings × Fin 4) ⊕ Fin b,
      Sum.map (Prod.map (Equiv.refl (Fin D.numCrossings)) id) id x = x := by
    rintro (x | i) <;> rfl
  obtain ⟨hs, O, h₁, h₂, hD, hD'⟩ := exists_splice_of_isTriangle h
    (D' := D.relabelSlots (slideSlots a d c s t u) hσ) (Equiv.refl _) rfl rfl (fun _ => rfl)
    fun x => (hmap _).trans (((congrArg ((slideSlots a d c s t u).sumCongr (Equiv.refl _))
      (congrArg D.edge (Equiv.symm_apply_apply _ x))).symm).trans
        (congrArg (D.relabelSlots (slideSlots a d c s t u) hσ).edge (hmap _).symm))
  exact (hr b).trans (hiso hD) ((hr b).trans (hsplice O h₁ h₂ (hsign hs)) ((hr b).symm (hiso hD')))

include hr hiso hsplice htwo in
/-- A bigon beside the first side leads to another shape. -/
lemma relatesSlide_of_first (p q w : Bool) (s t u : Fin 4)
    (hy : RelatesSlide r q p (!w) t s (crossedSlot u)) : RelatesSlide r p q w s t u := by
  intro h
  have hσ : ∀ x, (firstBigon p q w s t u h).leaves
      (inl (slideSlots (1 : Fin (firstBigon p q w s t u h).numCrossings) 0 4 t s (crossedSlot u)
      x)) =
      (firstBigon p q w s t u h).leaves (inl x) := by
    clear hy; revert h; revert p q w s t u; decide +kernel
  have htri : (1 : Fin (firstBigon p q w s t u h).numCrossings) ≠ 0 ∧
      (0 : Fin (firstBigon p q w s t u h).numCrossings) ≠ 4 ∧
      (4 : Fin (firstBigon p q w s t u h).numCrossings) ≠ 1 ∧
      (firstBigon p q w s t u h).edge (inl (1, t)) = inl (0, s) ∧
      (firstBigon p q w s t u h).edge (inl (0, s + 1)) = inl (4, crossedSlot u) ∧
      (firstBigon p q w s t u h).edge (inl (4, crossedSlot u + 1)) = inl (1, t + 3) ∧
      (t : ℕ) % 2 = 1 ∧ (s : ℕ) % 2 = 1 := by
    clear hy hσ; revert h; revert p q w s t u; decide +kernel
  have h₁ : IsBigonRemoval (firstBigon p q w s t u h) (triangleAt p q w s t u h) 3 4 (u + 3)
      (crossedSlot u + 2) (fun i => ![0, 1, 2] (Fin.cast (m := 3) rfl i)) := by
    clear hy hσ htri; revert h; revert p q w s t u; decide +kernel
  have h₂ : IsBigonRemoval
      ((firstBigon p q w s t u h).relabelSlots
      (slideSlots (1 : Fin (firstBigon p q w s t u h).numCrossings) 0 4 t s (crossedSlot u)) hσ)
      (slidTriangle p q w s t u h) 2 4 (u + 1) (crossedSlot u)
      (fun i => ![0, 1, 3] (Fin.cast (m := 3) rfl i)) := by
    clear hy htri h₁; revert hσ; revert h; revert p q w s t u; decide +kernel
  exact (hr 6).trans ((hr 6).symm (htwo h₁.isReidemeisterTwo))
    ((hr 6).trans (rel_relabelSlots r hr hiso hsplice (D := (firstBigon p q w s t u h))
      (a := 1) (d := 0) (c := 4) hy htri hσ) (htwo h₂.isReidemeisterTwo))

include hr hiso hsplice htwo in
/-- A bigon beside the second side leads to another shape. -/
lemma relatesSlide_of_second (p q w : Bool) (s t u : Fin 4)
    (hy : RelatesSlide r q (!p) w (t + 2) s (u + 3)) : RelatesSlide r p q w s t u := by
  intro h
  have hσ : ∀ x, (secondBigon p q w s t u h).leaves
      (inl (slideSlots (1 : Fin (secondBigon p q w s t u h).numCrossings) 3 2 (t + 2) s (u + 3) x))
      =
      (secondBigon p q w s t u h).leaves (inl x) := by
    clear hy; revert h; revert p q w s t u; decide +kernel
  have htri : (1 : Fin (secondBigon p q w s t u h).numCrossings) ≠ 3 ∧
      (3 : Fin (secondBigon p q w s t u h).numCrossings) ≠ 2 ∧
      (2 : Fin (secondBigon p q w s t u h).numCrossings) ≠ 1 ∧
      (secondBigon p q w s t u h).edge (inl (1, t + 2)) = inl (3, s) ∧
      (secondBigon p q w s t u h).edge (inl (3, s + 1)) = inl (2, u + 3) ∧
      (secondBigon p q w s t u h).edge (inl (2, u + 3 + 1)) = inl (1, t + 2 + 3) ∧
      ((t + 2 : Fin 4) : ℕ) % 2 = 1 ∧ (s : ℕ) % 2 = 1 := by
    clear hy hσ; revert h; revert p q w s t u; decide +kernel
  have h₁ : IsBigonRemoval (secondBigon p q w s t u h) (triangleAt p q w s t u h) 3 4 (s + 3)
      (s + 1)
      (fun i => ![0, 1, 2] (Fin.cast (m := 3) rfl i)) := by
    clear hy hσ htri; revert h; revert p q w s t u; decide +kernel
  have h₂ : IsBigonRemoval
      ((secondBigon p q w s t u h).relabelSlots
      (slideSlots (1 : Fin (secondBigon p q w s t u h).numCrossings) 3 2 (t + 2) s (u + 3)) hσ)
      (slidTriangle p q w s t u h) 0 3 s s
      (fun i => ![4, 1, 2] (Fin.cast (m := 3) rfl i)) := by
    clear hy htri h₁; revert hσ; revert h; revert p q w s t u; decide +kernel
  exact (hr 6).trans ((hr 6).symm (htwo h₁.isReidemeisterTwo))
    ((hr 6).trans (rel_relabelSlots r hr hiso hsplice (D := (secondBigon p q w s t u h))
      (a := 1) (d := 3) (c := 2) hy htri hσ) (htwo h₂.isReidemeisterTwo))

include hr hiso hsplice in
/-- A slid triangle is a triangle that slides back. -/
lemma relatesSlide_of_reverse (p q w : Bool) (s t u : Fin 4)
    (hy : RelatesSlide r p q w (s + 2) (t + 2) (u + 2)) : RelatesSlide r p q w s t u := by
  intro h
  have hσ : ∀ x, (slidTriangle p q w s t u h).leaves
      (inl (slideSlots (0 : Fin (slidTriangle p q w s t u h).numCrossings) 1 2 (s + 2) (t + 2)
      (u + 2) x)) =
      (slidTriangle p q w s t u h).leaves (inl x) := by
    clear hy; revert h; revert p q w s t u; decide +kernel
  have htri : (0 : Fin (slidTriangle p q w s t u h).numCrossings) ≠ 1 ∧
      (1 : Fin (slidTriangle p q w s t u h).numCrossings) ≠ 2 ∧
      (2 : Fin (slidTriangle p q w s t u h).numCrossings) ≠ 0 ∧
      (slidTriangle p q w s t u h).edge (inl (0, s + 2)) = inl (1, t + 2) ∧
      (slidTriangle p q w s t u h).edge (inl (1, t + 2 + 1)) = inl (2, u + 2) ∧
      (slidTriangle p q w s t u h).edge (inl (2, u + 2 + 1)) = inl (0, s + 2 + 3) ∧
      ((s + 2 : Fin 4) : ℕ) % 2 = 1 ∧ ((t + 2 : Fin 4) : ℕ) % 2 = 1 := by
    clear hy hσ; revert h; revert p q w s t u; decide +kernel
  have hback : (triangleAt p q w s t u h).IsIso
      ((slidTriangle p q w s t u h).relabelSlots
          (slideSlots (0 : Fin (slidTriangle p q w s t u h).numCrossings) 1 2 (s + 2) (t + 2)
          (u + 2)) hσ) := by
    refine ⟨rfl, rfl, Equiv.refl _, fun _ => rfl, ?_⟩
    clear hy htri; revert hσ; revert h; revert p q w s t u; decide +kernel
  exact (hr 6).trans (hiso hback)
      ((hr 6).symm (rel_relabelSlots r hr hiso hsplice (D := slidTriangle p q w s t u h)
      (a := 0) (d := 1) (c := 2) hy htri hσ))

include hr hiso hsplice htwo in
/-- A relation kept by splicing and holding for the second move holds for the slide of every
triangle if it holds for the slide of the positive triangle whose strands enter side by side. -/
theorem relatesSlide_all (hbase : RelatesSlide r true true true 1 3 1) (p q w : Bool)
    (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    r (triangleAt p q w s t u h) (slidTriangle p q w s t u h) := by
  have hA := relatesSlide_of_first r hr hiso hsplice htwo
  have hC := relatesSlide_of_second r hr hiso hsplice htwo
  have hR := relatesSlide_of_reverse r hr hiso hsplice
  have h₁ : RelatesSlide r false true true 3 3 2 := hC _ _ _ _ _ _ hbase
  have h₂ : RelatesSlide r true false false 3 3 3 := hA _ _ _ _ _ _ h₁
  have h₃ : RelatesSlide r true true false 3 1 0 := hA _ _ _ _ _ _ hbase
  have h₄ : RelatesSlide r true true true 3 1 3 := hR _ _ _ _ _ _ hbase
  have h₅ : RelatesSlide r false false true 3 1 3 := hC _ _ _ _ _ _ h₁
  have h₆ : RelatesSlide r false true false 1 1 1 := hC _ _ _ _ _ _ h₃
  have h₇ : RelatesSlide r false true false 3 3 3 := hR _ _ _ _ _ _ h₆
  have h₈ : RelatesSlide r false true true 1 1 0 := hR _ _ _ _ _ _ h₁
  have h₉ : RelatesSlide r true false false 1 1 1 := hR _ _ _ _ _ _ h₂
  have h₁₀ : RelatesSlide r true false true 1 1 0 := hA _ _ _ _ _ _ h₆
  have h₁₁ : RelatesSlide r true false true 3 3 2 := hR _ _ _ _ _ _ h₁₀
  have h₁₂ : RelatesSlide r true true false 1 3 2 := hR _ _ _ _ _ _ h₃
  have h₁₃ : RelatesSlide r false false false 1 3 2 := hA _ _ _ _ _ _ h₅
  have h₁₄ : RelatesSlide r false false false 3 1 0 := hR _ _ _ _ _ _ h₁₃
  have h₁₅ : RelatesSlide r false false true 1 3 1 := hR _ _ _ _ _ _ h₅
  have hall : ∀ (p q w : Bool) (s t u : Fin 4), IsTriangleShape p q w s t u →
      (p, q, w, s, t, u) ∈ [(true, true, true, (1 : Fin 4), (3 : Fin 4), (1 : Fin 4)),
        (false, true, true, 3, 3, 2), (true, false, false, 3, 3, 3), (true, true, false, 3, 1, 0),
        (true, true, true, 3, 1, 3), (false, false, true, 3, 1, 3), (false, true, false, 1, 1, 1),
        (false, true, false, 3, 3, 3), (false, true, true, 1, 1, 0), (true, false, false, 1, 1, 1),
        (true, false, true, 1, 1, 0), (true, false, true, 3, 3, 2), (true, true, false, 1, 3, 2),
        (false, false, false, 1, 3, 2), (false, false, false, 3, 1, 0),
        (false, false, true, 1, 3, 1)] := by decide +kernel
  have hmem := hall p q w s t u h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | hmem
  · exact hbase h
  rcases hmem with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exacts [h₁ h, h₂ h, h₃ h, h₄ h, h₅ h, h₆ h, h₇ h, h₈ h, h₉ h, h₁₀ h, h₁₁ h, h₁₂ h, h₁₃ h, h₁₄ h,
    h₁₅ h]

end Canon.VirtualTangleDiagram
