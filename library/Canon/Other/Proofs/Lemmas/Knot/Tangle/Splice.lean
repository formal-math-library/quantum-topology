import Canon.Other.Proofs.Knot.Tangle.Diagram
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Joining ends of tangle codes

Two codes are put side by side, the ends of a code are renumbered, and the last two ends of a code
are joined. A strand that closes up without a crossing becomes a free circle. Joining pair after
pair splices a code into another one, as a tangle in a small disc is put back into a diagram.
-/

namespace Canon.VirtualTangleDiagram

open Sum

variable {b b' : ℕ}

/-- The places of two codes side by side as places of one code. -/
def juxtaposePlace (N M b b' : ℕ) :
    ((Fin N × Fin 4) ⊕ Fin b) ⊕ ((Fin M × Fin 4) ⊕ Fin b') ≃
      (Fin (N + M) × Fin 4) ⊕ Fin (b + b') :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (((Equiv.sumProdDistrib _ _ _).symm.trans
      (finSumFinEquiv.prodCongr (Equiv.refl _))).sumCongr finSumFinEquiv)

/-- Two codes side by side: crossings and ends of the first come first. -/
def juxtapose (O : VirtualTangleDiagram b) (L : VirtualTangleDiagram b') :
    VirtualTangleDiagram (b + b') where
  numCrossings := O.numCrossings + L.numCrossings
  numFreeCircles := O.numFreeCircles + L.numFreeCircles
  edge := (juxtaposePlace _ _ b b').permCongr (O.edge.sumCongr L.edge)
  edge_edge x := by
    obtain ⟨y, rfl⟩ := (juxtaposePlace _ _ b b').surjective x
    rcases y with y | y <;> simp [O.edge_edge, L.edge_edge]
  edge_ne x := by
    obtain ⟨y, rfl⟩ := (juxtaposePlace _ _ b b').surjective x
    rcases y with y | y <;> simp [O.edge_ne, L.edge_ne]
  isPositive := Fin.append O.isPositive L.isPositive
  isInward := Fin.append O.isInward L.isInward
  edge_outgoing x := by
    obtain ⟨y, rfl⟩ := (juxtaposePlace _ _ b b').surjective x
    rcases y with y | y
    · have h := O.edge_outgoing y
      rcases hy : O.edge y with z | z <;> rw [hy] at h <;> rcases y with y | y <;>
        simp [juxtaposePlace, hy, Fin.append_left] at h ⊢ <;> exact h
    · have h := L.edge_outgoing y
      rcases hy : L.edge y with z | z <;> rw [hy] at h <;> rcases y with y | y <;>
        simp [juxtaposePlace, hy, Fin.append_right] at h ⊢ <;> exact h

/-- The ends renumbered along a bijection. -/
def renumberEnds (e : Fin b ≃ Fin b') (D : VirtualTangleDiagram b) : VirtualTangleDiagram b' where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := ((Equiv.refl _).sumCongr e).permCongr D.edge
  edge_edge x := by simp [D.edge_edge]
  edge_ne x := by
    obtain ⟨y, rfl⟩ := ((Equiv.refl (Fin D.numCrossings × Fin 4)).sumCongr e).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq]
    exact D.edge_ne y
  isPositive := D.isPositive
  isInward := D.isInward ∘ e.symm
  edge_outgoing x := by
    have h := D.edge_outgoing (((Equiv.refl _).sumCongr e).symm x)
    rcases x with y | i
    · rcases hy : D.edge (inl y) with z | z <;> simp [hy] at h ⊢ <;> exact h
    · rcases hy : D.edge (inr (e.symm i)) with z | z <;> simp [hy] at h ⊢ <;> exact h

section Join

variable (E : VirtualTangleDiagram (b + 2))

/-- A place of the code with the last two ends joined, in the code before. -/
def unjoinPlace : (Fin E.numCrossings × Fin 4) ⊕ Fin b → (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2) :=
  Sum.map id (Fin.castAdd 2)

/-- A strand that comes to one of the last two ends goes on from the other. -/
def jumpEnds (y : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)) :
    (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2) :=
  if y = inr (Fin.natAdd b 0) then E.edge (inr (Fin.natAdd b 1))
  else if y = inr (Fin.natAdd b 1) then E.edge (inr (Fin.natAdd b 0)) else y

/-- A place that is not one of the last two ends, as a place of the joined code. -/
def joinPlace (x : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2) → (Fin E.numCrossings × Fin 4) ⊕ Fin b
  | inl y => inl y
  | inr i => if h : (i : ℕ) < b then inr ⟨i, h⟩ else x

/-- The edge at a place of the code with the last two ends joined. -/
def joinPartner (x : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    (Fin E.numCrossings × Fin 4) ⊕ Fin b :=
  E.joinPlace x (E.jumpEnds (E.edge (E.unjoinPlace x)))

variable {E}

/-- Reading a place of the joined code in the code before joining is injective. -/
lemma unjoinPlace_injective : Function.Injective E.unjoinPlace :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castAdd_injective _ _⟩

/-- A place of the joined code is none of the two joined ends. -/
lemma unjoinPlace_ne (x : (Fin E.numCrossings × Fin 4) ⊕ Fin b) (j : Fin 2) :
    E.unjoinPlace x ≠ inr (Fin.natAdd b j) := by
  rcases x with y | i
  · exact fun h => Sum.inl_ne_inr h
  · intro h
    have := congrArg Fin.val (Sum.inr_injective h)
    simp at this
    omega

/-- Every place other than the two joined ends comes from the joined code. -/
lemma exists_unjoinPlace {y : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)}
    (h : ∀ j, y ≠ inr (Fin.natAdd b j)) : ∃ x, E.unjoinPlace x = y := by
  rcases y with y | i
  · exact ⟨inl y, rfl⟩
  · induction i using Fin.addCases with
    | left i => exact ⟨inr i, rfl⟩
    | right j => exact absurd rfl (h j)

/-- Passing to the joined code undoes reading a place before joining. -/
lemma joinPlace_unjoinPlace (x z : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    E.joinPlace x (E.unjoinPlace z) = z := by
  rcases z with y | i
  · rfl
  · exact dif_pos i.2

/-- The edge of the joined code is the edge before, continued through the join. -/
lemma unjoinPlace_joinPartner (x : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    E.unjoinPlace (E.joinPartner x) = E.jumpEnds (E.edge (E.unjoinPlace x)) := by
  suffices h : ∃ z, E.unjoinPlace z = E.jumpEnds (E.edge (E.unjoinPlace x)) by
    obtain ⟨z, hz⟩ := h
    rw [joinPartner, ← hz, joinPlace_unjoinPlace]
  refine exists_unjoinPlace fun j => ?_
  have hne : ∀ i : Fin 2, E.edge (inr (Fin.natAdd b i)) = inr (Fin.natAdd b j) →
      E.edge (E.unjoinPlace x) = inr (Fin.natAdd b (1 - i)) → False := by
    intro i hi hx
    fin_cases i <;> fin_cases j
    · exact E.edge_ne _ hi
    · exact unjoinPlace_ne x 0 (E.edge.injective (hx.trans hi.symm))
    · exact unjoinPlace_ne x 1 (E.edge.injective (hx.trans hi.symm))
    · exact E.edge_ne _ hi
  unfold jumpEnds
  split_ifs with h₀ h₁
  · exact fun h => hne 1 h h₀
  · exact fun h => hne 0 h h₁
  · fin_cases j
    exacts [h₀, h₁]

/-- Jumping across the joined pair fixes every other place. -/
lemma jumpEnds_of_ne {y : (Fin E.numCrossings × Fin 4) ⊕ Fin (b + 2)}
    (h : ∀ j, y ≠ inr (Fin.natAdd b j)) : E.jumpEnds y = y := by
  simp [jumpEnds, h 0, h 1]

/-- The edge involution of the joined code is an involution. -/
lemma joinPartner_joinPartner (x : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    E.joinPartner (E.joinPartner x) = x := by
  refine unjoinPlace_injective ?_
  rw [unjoinPlace_joinPartner, unjoinPlace_joinPartner]
  by_cases h₀ : E.edge (E.unjoinPlace x) = inr (Fin.natAdd b 0)
  · have h : E.edge (inr (Fin.natAdd b 0)) = E.unjoinPlace x := by rw [← h₀, E.edge_edge]
    simp [jumpEnds, h₀, E.edge_edge, h]
  by_cases h₁ : E.edge (E.unjoinPlace x) = inr (Fin.natAdd b 1)
  · have h : E.edge (inr (Fin.natAdd b 1)) = E.unjoinPlace x := by rw [← h₁, E.edge_edge]
    simp [jumpEnds, h₁, E.edge_edge, h]
  · have hj : E.jumpEnds (E.edge (E.unjoinPlace x)) = E.edge (E.unjoinPlace x) :=
      jumpEnds_of_ne (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    rw [hj, E.edge_edge, jumpEnds_of_ne (unjoinPlace_ne x)]

/-- Whether a strand leaves at a place of a code. -/
abbrev leaves (D : VirtualTangleDiagram b) : (Fin D.numCrossings × Fin 4) ⊕ Fin b → Bool :=
  Sum.elim (fun y => ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2) D.isInward

/-- Joining an inward end to an outward one keeps exactly one start on each edge. -/
lemma joinPartner_outgoing (hE : E.isInward (Fin.natAdd b 0) ≠ E.isInward (Fin.natAdd b 1))
    (x : (Fin E.numCrossings × Fin 4) ⊕ Fin b) :
    E.leaves (E.unjoinPlace (E.joinPartner x)) = !E.leaves (E.unjoinPlace x) := by
  rw [unjoinPlace_joinPartner]
  have hout : ∀ y, E.leaves (E.edge y) = !E.leaves y := E.edge_outgoing
  have hb : ∀ u v : Bool, u ≠ v → u = !v := by decide
  unfold jumpEnds
  split_ifs with h₀ h₁
  · rw [hout, show E.leaves (inr (Fin.natAdd b 1)) = !E.leaves (inr (Fin.natAdd b 0)) from
      hb _ _ hE.symm, ← h₀, hout, Bool.not_not]
  · rw [hout, show E.leaves (inr (Fin.natAdd b 0)) = !E.leaves (inr (Fin.natAdd b 1)) from
      hb _ _ hE, ← h₁, hout, Bool.not_not]
  · exact hout _

/-- The code with its last two ends joined, one running in and the other out. -/
def joinEnds (E : VirtualTangleDiagram (b + 2))
    (hE : E.isInward (Fin.natAdd b 0) ≠ E.isInward (Fin.natAdd b 1)) : VirtualTangleDiagram b where
  numCrossings := E.numCrossings
  numFreeCircles := E.numFreeCircles +
    if E.edge (inr (Fin.natAdd b 0)) = inr (Fin.natAdd b 1) then 1 else 0
  edge := Function.Involutive.toPerm E.joinPartner joinPartner_joinPartner
  edge_edge := joinPartner_joinPartner
  edge_ne x h := by
    have h₁ := congrArg E.leaves (congrArg E.unjoinPlace h)
    have h₂ := joinPartner_outgoing hE x
    change E.leaves (E.unjoinPlace (E.joinPartner x)) = _ at h₁
    rw [h₂] at h₁
    cases E.leaves (E.unjoinPlace x) <;> simp at h₁
  isPositive := E.isPositive
  isInward i := E.isInward (Fin.castAdd 2 i)
  edge_outgoing x := by
    have h := joinPartner_outgoing hE x
    change Sum.elim _ _ (E.joinPartner x) = !Sum.elim _ _ x
    rcases hy : E.joinPartner x with z | z <;> rw [hy] at h <;> rcases x with y | i <;>
      simpa [leaves, unjoinPlace] using h

end Join

/-- All of `m` pairs of ends joined, the last pair first. -/
def joinPairs : ∀ (m : ℕ) (E : VirtualTangleDiagram (b + 2 * m)),
    (∀ j : Fin m, E.isInward (Fin.natAdd b ⟨2 * j, by omega⟩) ≠
      E.isInward (Fin.natAdd b ⟨2 * j + 1, by omega⟩)) → VirtualTangleDiagram b
  | 0, E, _ => E
  | m + 1, E, h =>
    joinPairs m (joinEnds (b := b + 2 * m) E
      (by simpa [Fin.ext_iff, Fin.natAdd, Fin.castAdd, add_assoc] using h (Fin.last m)))
      fun j => h j.castSucc

/-- The ends of a code and of one spliced into it, listed pair by pair. -/
def pairEnds (b m : ℕ) : Fin (b + m + m) ≃ Fin (b + 2 * m) :=
  (finSumFinEquiv.symm.trans <| (finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <| (Equiv.refl _).sumCongr <|
      (((Equiv.sumProdDistrib _ _ _).trans
        ((Equiv.uniqueProd _ Unit).sumCongr (Equiv.uniqueProd _ Unit))).symm.trans <|
        ((Equiv.boolEquivPUnitSumPUnit.symm.trans finTwoEquiv.symm).prodCongr (Equiv.refl _)).trans
          ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (mul_comm m 2)))))).trans
    finSumFinEquiv

/-- The even members of the paired ends are the last ends of the first code. -/
lemma pairEnds_left (b m : ℕ) (j : Fin m) :
    (pairEnds b m).symm (Fin.natAdd b ⟨2 * j, by omega⟩) = Fin.castAdd m (Fin.natAdd b j) := by
  rw [Equiv.symm_apply_eq]
  simp [pairEnds, Fin.ext_iff, finTwoEquiv, Equiv.boolEquivPUnitSumPUnit]

/-- The odd members of the paired ends are the ends of the second code. -/
lemma pairEnds_right (b m : ℕ) (j : Fin m) :
    (pairEnds b m).symm (Fin.natAdd b ⟨2 * j + 1, by omega⟩) = Fin.natAdd (b + m) j := by
  rw [Equiv.symm_apply_eq]
  simp [pairEnds, Fin.ext_iff, finTwoEquiv, Equiv.boolEquivPUnitSumPUnit, add_comm]

/-- Pairing keeps the ends that are not joined. -/
lemma pairEnds_castAdd (b m : ℕ) (i : Fin b) :
    pairEnds b m (Fin.castAdd m (Fin.castAdd m i)) = Fin.castAdd (2 * m) i := by
  simp [pairEnds]

/-- The code `L` spliced into `O`: the `j`th of the last `m` ends of `O` is joined to the `j`th end
of `L`. -/
def splice {b m : ℕ} (O : VirtualTangleDiagram (b + m)) (L : VirtualTangleDiagram m)
    (h : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j) : VirtualTangleDiagram b :=
  joinPairs m (renumberEnds (pairEnds b m) (juxtapose O L)) fun j => by
    change Fin.append _ _ ((pairEnds b m).symm _) ≠ Fin.append _ _ ((pairEnds b m).symm _)
    rw [pairEnds_left, pairEnds_right, Fin.append_left, Fin.append_right]
    exact h j

end Canon.VirtualTangleDiagram
