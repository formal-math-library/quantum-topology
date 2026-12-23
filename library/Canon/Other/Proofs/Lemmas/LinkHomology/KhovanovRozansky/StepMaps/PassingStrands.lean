import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.CycleNames

/-!
# Strands that pass through erased crossings

Crossings are erased, and each strand through one of them meets one of the given sides, so that
it runs from one end outside the sides, along a side, to another. The names of the marks of the
larger diagram off the sides then go round the edges and circles of the smaller one: along an
edge, and through the erased crossings to the other end of the strand.

## Main definitions

* `Passing`: the data; `Passing.next`: the permutation of the names.

## Main results

* `Passing.sameCycle_retract`: joined through the erased crossings, two slots go round together;
* `Passing.eq_or_eq_of_sameCycle`: one round meets two slots of old crossings at most.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Equiv (Perm)

/-- A diagram `D` obtained from `D'` by erasing crossings, every strand through which meets one of
the sides. -/
structure Passing (D D' : LinkDiagram) where
  /-- The erased crossings. -/
  erased : Finset (Fin D'.numCrossings)
  /-- The other crossings. -/
  old : Fin D.numCrossings → Fin D'.numCrossings
  isErasure : D'.IsErasure erased D.toUnorientedDiagram old
  isPositive_eq : ∀ c, D'.isPositive (old c) = D.isPositive c
  /-- Both ends of a side. -/
  IsEnd : Fin D'.numCrossings × Fin 4 → Prop
  isEnd_edge : ∀ y, IsEnd (D'.edge y) ↔ IsEnd y
  fst_mem : ∀ y, IsEnd y → y.1 ∈ erased
  isEnd_opposite : ∀ y, y.1 ∈ erased → (IsEnd (D'.opposite y) ↔ ¬ IsEnd y)

namespace Passing

variable {D D' : LinkDiagram} (P : Passing D D')

/-- A slot off the sides. -/
abbrev FreeSlot : Type := {y : Fin D'.numCrossings × Fin 4 // ¬ P.IsEnd y}

/-- A slot of the smaller diagram, seen in the larger one. -/
def oldSlot (x : Fin D.numCrossings × Fin 4) : Fin D'.numCrossings × Fin 4 :=
  Prod.map P.old id x

lemma oldSlot_fst_not_mem (x : Fin D.numCrossings × Fin 4) : (P.oldSlot x).1 ∉ P.erased :=
  P.isErasure.apply_not_mem _

lemma oldSlot_injective : Function.Injective P.oldSlot := P.isErasure.map_injective

lemma isOutgoing_oldSlot (x : Fin D.numCrossings × Fin 4) :
    D'.isOutgoing (P.oldSlot x) = D.isOutgoing x := by
  simp [oldSlot, LinkDiagram.isOutgoing, P.isPositive_eq]

/-- The slot of the smaller diagram as a slot off the sides. -/
def oldFree (x : Fin D.numCrossings × Fin 4) : P.FreeSlot :=
  ⟨P.oldSlot x, fun h => P.oldSlot_fst_not_mem x (P.fst_mem _ h)⟩

lemma exists_oldFree {y : P.FreeSlot} (h : y.1.1 ∉ P.erased) : ∃ x, P.oldFree x = y :=
  have ⟨x, hx⟩ := (P.isErasure.mem_range_map y.1).2 h
  ⟨x, Subtype.ext hx⟩

lemma opposite_opposite (y : Fin D'.numCrossings × Fin 4) :
    D'.opposite (D'.opposite y) = y :=
  D'.opposite_involutive y

/-- Beyond the side on the strand of a slot off the sides is another. -/
lemma not_isEnd_partner (y : P.FreeSlot) (h : y.1.1 ∈ P.erased) :
    ¬ P.IsEnd (D'.opposite (D'.edge (D'.opposite y.1))) := by
  have h₂ : P.IsEnd (D'.edge (D'.opposite y.1)) :=
    (P.isEnd_edge _).2 ((P.isEnd_opposite y.1 h).2 y.2)
  intro h₃
  exact ((P.isEnd_opposite _ (P.fst_mem _ h₂)).1 h₃) h₂

lemma fst_partner (y : P.FreeSlot) (h : y.1.1 ∈ P.erased) :
    (D'.opposite (D'.edge (D'.opposite y.1))).1 ∈ P.erased :=
  show (D'.edge (D'.opposite y.1)).1 ∈ P.erased from
    P.fst_mem _ ((P.isEnd_edge _).2 ((P.isEnd_opposite y.1 h).2 y.2))

/-- Where a strand goes on from a slot off the sides other than along its edge: through the
erased crossings, or along the edge of the smaller diagram. -/
def beyond (y : P.FreeSlot) : P.FreeSlot := by
  classical
  exact if h : y.1.1 ∈ P.erased then
    ⟨D'.opposite (D'.edge (D'.opposite y.1)), P.not_isEnd_partner y h⟩
  else P.oldFree (D.edge (P.exists_oldFree h).choose)

lemma beyond_of_mem {y : P.FreeSlot} (h : y.1.1 ∈ P.erased) :
    (P.beyond y).1 = D'.opposite (D'.edge (D'.opposite y.1)) := by
  classical
  rw [beyond, dif_pos h]

lemma beyond_oldFree (x : Fin D.numCrossings × Fin 4) :
    P.beyond (P.oldFree x) = P.oldFree (D.edge x) := by
  classical
  have h : (P.oldFree x).1.1 ∉ P.erased := P.oldSlot_fst_not_mem x
  rw [beyond, dif_neg h]
  exact congrArg (fun w => P.oldFree (D.edge w))
    (P.oldSlot_injective (congrArg Subtype.val (P.exists_oldFree h).choose_spec))

lemma beyond_beyond (y : P.FreeSlot) : P.beyond (P.beyond y) = y := by
  by_cases h : y.1.1 ∈ P.erased
  · have h' : (P.beyond y).1.1 ∈ P.erased := by
      rw [P.beyond_of_mem h]
      exact P.fst_partner y h
    refine Subtype.ext ?_
    rw [P.beyond_of_mem h', P.beyond_of_mem h, opposite_opposite, D'.edge_edge, opposite_opposite]
  · obtain ⟨x, rfl⟩ := P.exists_oldFree h
    rw [P.beyond_oldFree, P.beyond_oldFree, D.edge_edge]

lemma isOutgoing_beyond (y : P.FreeSlot) :
    D'.isOutgoing (P.beyond y).1 = !D'.isOutgoing y.1 := by
  by_cases h : y.1.1 ∈ P.erased
  · rw [P.beyond_of_mem h, D'.isOutgoing_opposite, D'.isOutgoing_edge, D'.isOutgoing_opposite]
    simp
  · obtain ⟨x, rfl⟩ := P.exists_oldFree h
    rw [P.beyond_oldFree]
    show D'.isOutgoing (P.oldSlot (D.edge x)) = !D'.isOutgoing (P.oldSlot x)
    rw [P.isOutgoing_oldSlot, P.isOutgoing_oldSlot, D.isOutgoing_edge]

/-- The other end of the edge at a slot off the sides. -/
def across (y : P.FreeSlot) : P.FreeSlot :=
  ⟨D'.edge y.1, fun h => y.2 ((P.isEnd_edge _).1 h)⟩

/-- The name after a name: along the edge from where a strand leaves, beyond from where it
arrives, and on a free circle the same. -/
def next : Perm (P.FreeSlot ⊕ Fin D'.numFreeCircles) :=
  Equiv.sumCongr
    { toFun := fun y => if D'.isOutgoing y.1 = true then P.across y else P.beyond y
      invFun := fun y => if D'.isOutgoing y.1 = true then P.beyond y else P.across y
      left_inv := fun y => by
        cases hy : D'.isOutgoing y.1
        · simp [P.isOutgoing_beyond, hy, P.beyond_beyond]
        · simp [across, D'.isOutgoing_edge, hy, D'.edge_edge]
      right_inv := fun y => by
        cases hy : D'.isOutgoing y.1
        · simp [across, D'.isOutgoing_edge, hy, D'.edge_edge]
        · simp [P.isOutgoing_beyond, hy, P.beyond_beyond] }
    (Equiv.refl _)

lemma next_inr (f : Fin D'.numFreeCircles) : P.next (.inr f) = .inr f := rfl

lemma next_of_isOutgoing {y : P.FreeSlot} (h : D'.isOutgoing y.1 = true) :
    P.next (.inl y) = .inl (P.across y) :=
  congrArg Sum.inl (if_pos h)

lemma next_of_not_isOutgoing {y : P.FreeSlot} (h : ¬ D'.isOutgoing y.1 = true) :
    P.next (.inl y) = .inl (P.beyond y) :=
  congrArg Sum.inl (if_neg h)

lemma next_symm_of_isOutgoing {y : P.FreeSlot} (h : D'.isOutgoing y.1 = true) :
    P.next.symm (.inl y) = .inl (P.beyond y) :=
  congrArg Sum.inl (if_pos h)

lemma sameCycle_across (y : P.FreeSlot) : P.next.SameCycle (.inl y) (.inl (P.across y)) := by
  by_cases h : D'.isOutgoing y.1 = true
  · exact P.next_of_isOutgoing h ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  · have h' : D'.isOutgoing (P.across y).1 = true := by
      simpa [across, D'.isOutgoing_edge] using h
    have := P.next_of_isOutgoing h'
    rw [show P.across (P.across y) = y from Subtype.ext (D'.edge_edge _)] at this
    exact (this ▸ Equiv.Perm.sameCycle_apply_right.2
      (Equiv.Perm.SameCycle.refl P.next (Sum.inl (P.across y)))).symm

lemma sameCycle_beyond (y : P.FreeSlot) : P.next.SameCycle (.inl y) (.inl (P.beyond y)) := by
  by_cases h : D'.isOutgoing y.1 = true
  · have h' : ¬ D'.isOutgoing (P.beyond y).1 = true := by simp [P.isOutgoing_beyond, h]
    have := P.next_of_not_isOutgoing h'
    rw [P.beyond_beyond] at this
    exact (this ▸ Equiv.Perm.sameCycle_apply_right.2
      (Equiv.Perm.SameCycle.refl P.next (Sum.inl (P.beyond y)))).symm
  · exact P.next_of_not_isOutgoing h ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)

/-- Joined by a relation along the steps, slots stay joined round a cycle. -/
lemma rel_of_sameCycle_inl (r : Setoid (Fin D'.numCrossings × Fin 4))
    (hedge : ∀ y : P.FreeSlot, r y.1 (D'.edge y.1))
    (hbeyond : ∀ y : P.FreeSlot, r y.1 (P.beyond y).1) {y : P.FreeSlot}
    {a : P.FreeSlot ⊕ Fin D'.numFreeCircles} (h : P.next.SameCycle (.inl y) a) :
    ∃ z, a = .inl z ∧ r y.1 z.1 := by
  let s : Setoid (P.FreeSlot ⊕ Fin D'.numFreeCircles) :=
    Setoid.comap (Sum.elim (fun z => (Quotient.mk r z.1 : Quotient r) |> Sum.inl)
      (Sum.inr : Fin D'.numFreeCircles → Quotient r ⊕ Fin D'.numFreeCircles))
      (Setoid.ker id)
  have key : s (.inl y) a := rel_of_sameCycle s (fun x => by
    rcases x with z | f
    · show Sum.inl (Quotient.mk r z.1) = Sum.elim _ _ (P.next (Sum.inl z))
      by_cases hz : D'.isOutgoing z.1 = true
      · rw [P.next_of_isOutgoing hz]
        exact congrArg Sum.inl (Quotient.sound (hedge z))
      · rw [P.next_of_not_isOutgoing hz]
        exact congrArg Sum.inl (Quotient.sound (hbeyond z))
    · rfl) h
  rcases a with z | f
  · exact ⟨z, rfl, Quotient.exact (Sum.inl.inj key)⟩
  · exact absurd key Sum.inl_ne_inr

/-- A free circle goes round alone. -/
lemma eq_of_sameCycle_inr {f : Fin D'.numFreeCircles} {a : P.FreeSlot ⊕ Fin D'.numFreeCircles}
    (h : P.next.SameCycle (.inr f) a) : a = .inr f := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow]
  exact Function.iterate_fixed (P.next_inr f) n

/-- One round stays within the slots joined through the erased crossings. -/
lemma throughSetoid_of_sameCycle {y z : P.FreeSlot}
    (h : P.next.SameCycle (.inl y) (.inl z)) :
    D'.toUnorientedDiagram.throughSetoid P.erased y.1 z.1 := by
  have hthrough : ∀ y : P.FreeSlot,
      D'.toUnorientedDiagram.throughSetoid P.erased y.1 (P.beyond y).1 := fun y => by
    by_cases h : y.1.1 ∈ P.erased
    · rw [P.beyond_of_mem h]
      have hend := (P.isEnd_edge _).2 ((P.isEnd_opposite y.1 h).2 y.2)
      refine Relation.EqvGen.trans _ (D'.opposite y.1) _
        (Relation.EqvGen.rel _ _ (.inr (show D'.passThrough P.erased y.1 = _ from if_pos h))) ?_
      refine Relation.EqvGen.trans _ (D'.edge (D'.opposite y.1)) _
        (Relation.EqvGen.rel _ _ (.inl rfl)) ?_
      exact Relation.EqvGen.rel _ _ (.inr (show D'.passThrough P.erased _ = _ from
        if_pos (P.fst_mem _ hend)))
    · obtain ⟨x, rfl⟩ := P.exists_oldFree h
      rw [P.beyond_oldFree]
      exact P.isErasure.rel x
  obtain ⟨w, hw, hrel⟩ := P.rel_of_sameCycle_inl _ (fun y => Relation.EqvGen.rel _ _ (.inl rfl))
    hthrough h
  exact Sum.inl.inj hw ▸ hrel

/-- One round meets only the two ends of one edge of the smaller diagram. -/
lemma eq_or_eq_of_sameCycle {x z : Fin D.numCrossings × Fin 4}
    (h : P.next.SameCycle (.inl (P.oldFree x)) (.inl (P.oldFree z))) :
    z = x ∨ z = D.edge x := by
  by_cases hzx : z = x
  · exact .inl hzx
  · exact .inr (P.isErasure.edge_eq hzx (P.throughSetoid_of_sameCycle h)).symm

variable {P}

/-- A slot, or if it is on a side the slot that `ρ` puts in its place. -/
def retract (P : Passing D D') (ρ : Fin D'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4)
    (hρ : ∀ y, P.IsEnd y → ¬ P.IsEnd (ρ y)) (y : Fin D'.numCrossings × Fin 4) : P.FreeSlot := by
  classical
  exact if h : P.IsEnd y then ⟨ρ y, hρ y h⟩ else ⟨y, h⟩

lemma retract_of_not_isEnd {ρ : Fin D'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    {hρ : ∀ y, P.IsEnd y → ¬ P.IsEnd (ρ y)} {y : Fin D'.numCrossings × Fin 4}
    (h : ¬ P.IsEnd y) : P.retract ρ hρ y = ⟨y, h⟩ := by
  classical
  exact dif_neg h

lemma retract_of_isEnd {ρ : Fin D'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    {hρ : ∀ y, P.IsEnd y → ¬ P.IsEnd (ρ y)} {y : Fin D'.numCrossings × Fin 4}
    (h : P.IsEnd y) : P.retract ρ hρ y = ⟨ρ y, hρ y h⟩ := by
  classical
  exact dif_pos h

variable (P)

/-- Slots joined by edges and by an involution at the erased crossings that agrees with straight
passage on the ends off the sides go round together. -/
lemma sameCycle_retract (ρ : Fin D'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4)
    (hinv : ∀ y, ρ (ρ y) = y) (hfst : ∀ y, (ρ y).1 = y.1)
    (hend : ∀ y, y.1 ∈ P.erased → (P.IsEnd (ρ y) ↔ ¬ P.IsEnd y))
    (hpartner : ∀ y, y.1 ∈ P.erased → ¬ P.IsEnd y →
      ρ (D'.edge (ρ y)) = D'.opposite (D'.edge (D'.opposite y)))
    {y z : Fin D'.numCrossings × Fin 4}
    (h : generatedSetoid D'.edge (fun y => if y.1 ∈ P.erased then ρ y else y) y z) :
    P.next.SameCycle (.inl (P.retract ρ (fun y hy h' => (hend y (P.fst_mem y hy)).1 h' hy) y))
      (.inl (P.retract ρ (fun y hy h' => (hend y (P.fst_mem y hy)).1 h' hy) z)) := by
  have hρ : ∀ y, P.IsEnd y → ¬ P.IsEnd (ρ y) := fun y hy h' =>
    (hend y (P.fst_mem y hy)).1 h' hy
  induction h with
  | rel a b r =>
    rcases r with rfl | rfl
    · by_cases ha : P.IsEnd a
      · rw [retract_of_isEnd ha, retract_of_isEnd ((P.isEnd_edge a).2 ha)]
        have hmem : (ρ a).1 ∈ P.erased := by rw [hfst]; exact P.fst_mem a ha
        have hb : P.beyond ⟨ρ a, hρ a ha⟩ = ⟨ρ (D'.edge a), hρ _ ((P.isEnd_edge a).2 ha)⟩ :=
          Subtype.ext (by
            rw [P.beyond_of_mem (y := ⟨ρ a, hρ a ha⟩) hmem, ← hpartner _ hmem (hρ a ha), hinv])
        exact hb ▸ P.sameCycle_beyond _
      · rw [retract_of_not_isEnd ha, retract_of_not_isEnd (fun h => ha ((P.isEnd_edge a).1 h))]
        exact P.sameCycle_across ⟨a, ha⟩
    · dsimp only
      split
      · rename_i hmem
        by_cases ha : P.IsEnd a
        · rw [retract_of_isEnd ha, retract_of_not_isEnd (hρ a ha)]
        · rw [retract_of_not_isEnd ha, retract_of_isEnd ((hend a hmem).2 ha)]
          simp only [hinv]
          exact .refl _ _
      · exact .refl _ _
  | refl a => exact .refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end Passing

end Canon.LinkHomology.KhovanovRozansky
