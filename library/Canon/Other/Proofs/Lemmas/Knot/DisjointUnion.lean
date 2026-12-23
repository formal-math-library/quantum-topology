import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ClassesSum
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Mathlib.Data.Finset.Sum

/-!
# The classes and circles of a split union

The slots, the states and the circles of a split union are the pairs, respectively the sums, of
those of its two parts, so a split union of planar diagrams is planar and its components are
those of the parts.
-/

open Finset

namespace Canon

section Classes

variable {α α' : Type*} {f g : α → α} {f' g' : α' → α'}

variable [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']

/-- The classes of a sum are those of the two parts. -/
theorem numClassesUnder_sumMap (hf : f.Injective) (hg : g.Injective) (hf' : f'.Injective)
    (hg' : g'.Injective) :
    numClassesUnder (Sum.map f f') (Sum.map g g') =
      numClassesUnder f g + numClassesUnder f' g' := by
  rw [numClassesUnder_eq_card_quotient (hf.sumMap hf') (hg.sumMap hg'),
    numClassesUnder_eq_card_quotient hf hg, numClassesUnder_eq_card_quotient hf' hg',
    ← Nat.card_sum]
  exact Nat.card_congr quotientSumMapEquiv

end Classes

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- The crossings of the parts, numbered as in the split union. -/
def unionCrossing :
    Fin D.numCrossings ⊕ Fin D'.numCrossings ≃ Fin (D.disjointUnion D').numCrossings :=
  finSumFinEquiv

/-- The slots of the parts, numbered as in the split union. -/
def unionSlot : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) ≃
    Fin (D.disjointUnion D').numCrossings × Fin 4 :=
  D.sumSlots D'

/-- A slot lies at the crossing with the part's number. -/
lemma unionSlot_apply (z : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    unionSlot z = (unionCrossing (z.map Prod.fst Prod.fst), z.elim Prod.snd Prod.snd) := by
  rcases z with z | z <;> rfl

/-- The edges of a split union are those of the parts. -/
lemma unionSlot_edge (z : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    unionSlot (Sum.map D.edge D'.edge z) = (D.disjointUnion D').edge (unionSlot z) := by
  show _ = D.sumSlots D' (D.edge.sumCongr D'.edge ((D.sumSlots D').symm (D.sumSlots D' z)))
  rw [Equiv.symm_apply_apply]
  rfl

/-- A turn in a split union is a turn in the part. -/
lemma unionSlot_turn (z : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    unionSlot (Sum.map D.turn D'.turn z) = (D.disjointUnion D').turn (unionSlot z) := by
  rcases z with z | z <;> rfl

/-- Passing straight through a crossing of a split union is done in the part. -/
lemma unionSlot_opposite (z : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    unionSlot (Sum.map D.opposite D'.opposite z) = (D.disjointUnion D').opposite (unionSlot z) := by
  rcases z with z | z <;> rfl

/-- A split union has the components of its parts. -/
theorem numComponents_disjointUnion (D D' : UnorientedDiagram) :
    (D.disjointUnion D').numComponents = D.numComponents + D'.numComponents := by
  simp only [numComponents]
  rw [← numClassesUnder_congr unionSlot unionSlot_edge unionSlot_opposite,
    numClassesUnder_sumMap D.edge_injective D.opposite_involutive.injective D'.edge_injective
      D'.opposite_involutive.injective]
  show _ + (D.numFreeCircles + D'.numFreeCircles) = _
  omega

/-- A split union of planar diagrams is planar. -/
theorem IsPlanar.disjointUnion (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (D.disjointUnion D').IsPlanar := by
  have inj : ∀ E : UnorientedDiagram, Function.Injective fun x => E.turn (E.edge x) :=
    fun E => E.turn_injective.comp E.edge_injective
  have hface : ∀ z, unionSlot
      (Sum.map (fun x => D.turn (D.edge x)) (fun x => D'.turn (D'.edge x)) z) =
      (D.disjointUnion D').turn ((D.disjointUnion D').edge (unionSlot z)) := fun z => by
    rw [← unionSlot_edge, ← unionSlot_turn]
    rcases z with z | z <;> rfl
  simp only [IsPlanar, numFaces] at hD hD' ⊢
  rw [← numClassesUnder_congr unionSlot (f := Sum.map (fun x => D.turn (D.edge x))
      (fun x => D'.turn (D'.edge x))) (g := Sum.map id id) hface (by rintro (z | z) <;> rfl),
    ← numClassesUnder_congr unionSlot unionSlot_edge unionSlot_turn,
    numClassesUnder_sumMap (inj D) Function.injective_id (inj D') Function.injective_id,
    numClassesUnder_sumMap D.edge_injective D.turn_injective D'.edge_injective D'.turn_injective,
    hD, hD']
  show _ = D.numCrossings + D'.numCrossings + _
  omega

/-- The state of a split union given by states of the parts. -/
def joinState (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    Finset (Fin (D.disjointUnion D').numCrossings) :=
  (B.disjSum B').map unionCrossing.toEmbedding

/-- A crossing of a part has the smoothing of the part's state. -/
lemma unionCrossing_mem_joinState {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (c : Fin D.numCrossings ⊕ Fin D'.numCrossings) :
    unionCrossing c ∈ joinState B B' ↔ c ∈ B.disjSum B' :=
  Finset.mem_map' _

/-- Every state of a split union comes from one pair of states. -/
lemma exists_joinState (S : Finset (Fin (D.disjointUnion D').numCrossings)) :
    ∃ B B', joinState (D := D) (D' := D') B B' = S := by
  refine ⟨(S.map unionCrossing.symm.toEmbedding).toLeft,
    (S.map unionCrossing.symm.toEmbedding).toRight, ?_⟩
  rw [joinState, toLeft_disjSum_toRight]
  ext c
  simp [Finset.mem_map_equiv]

/-- The pair of states is determined by the state of the union. -/
lemma joinState_inj {B C : Finset (Fin D.numCrossings)} {B' C' : Finset (Fin D'.numCrossings)} :
    joinState B B' = joinState C C' ↔ B = C ∧ B' = C' := by
  rw [joinState, joinState, Finset.map_inj]
  simp [Finset.ext_iff]

/-- The smoothings of a split union are those of the parts. -/
lemma unionSlot_smoothPartner (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings))
    (z : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    unionSlot (Sum.map (D.smoothPartner B) (D'.smoothPartner B') z) =
      (D.disjointUnion D').smoothPartner (joinState B B') (unionSlot z) := by
  rcases z with ⟨c, s⟩ | ⟨c, s⟩ <;>
    simp [unionSlot_apply, smoothPartner, unionCrossing_mem_joinState]

/-- The free circles of the parts, numbered as in the split union. -/
def unionFree :
    Fin D.numFreeCircles ⊕ Fin D'.numFreeCircles ≃ Fin (D.disjointUnion D').numFreeCircles :=
  finSumFinEquiv

/-- The slots and free circles of the parts, numbered as in the split union. -/
def unionPoint :
    ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) ⊕
      ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles) ≃
    (Fin (D.disjointUnion D').numCrossings × Fin 4) ⊕ Fin (D.disjointUnion D').numFreeCircles :=
  (Equiv.sumSumSumComm _ _ _ _).trans (unionSlot.sumCongr unionFree)

/-- A slot of the first part as a point. -/
lemma unionPoint_inl_inl (x : Fin D.numCrossings × Fin 4) :
    unionPoint (D' := D') (.inl (.inl x)) = .inl (unionSlot (.inl x)) := rfl

/-- A slot of the second part as a point. -/
lemma unionPoint_inr_inl (x : Fin D'.numCrossings × Fin 4) :
    unionPoint (D := D) (.inr (.inl x)) = .inl (unionSlot (.inr x)) := rfl

/-- A free circle of the first part as a point. -/
lemma unionPoint_inl_inr (i : Fin D.numFreeCircles) :
    unionPoint (D' := D') (.inl (.inr i)) = .inr (unionFree (.inl i)) := rfl

/-- A free circle of the second part as a point. -/
lemma unionPoint_inr_inr (i : Fin D'.numFreeCircles) :
    unionPoint (D := D) (.inr (.inr i)) = .inr (unionFree (.inr i)) := rfl

/-- Two points of a split union are on one circle exactly when they are so in a part. -/
lemma circleOf_unionPoint_eq_iff (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings))
    (u v : ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) ⊕
      ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)) :
    (D.disjointUnion D').circleOf (joinState B B') (unionPoint u) =
        (D.disjointUnion D').circleOf (joinState B B') (unionPoint v) ↔
      Sum.map (D.circleOf B) (D'.circleOf B') u = Sum.map (D.circleOf B) (D'.circleOf B') v := by
  have hslot : ∀ a b, (D.disjointUnion D').circleThrough (joinState B B') (unionSlot a) =
      (D.disjointUnion D').circleThrough (joinState B B') (unionSlot b) ↔
        Sum.map (D.circleThrough B) (D'.circleThrough B') a =
          Sum.map (D.circleThrough B) (D'.circleThrough B') b := fun a b => by
    rw [circleThrough_eq_iff, generatedSetoid_map_iff unionSlot unionSlot_edge
      (unionSlot_smoothPartner B B'), generatedSetoid_sumMap_iff]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [circleThrough_eq_iff, Quotient.eq]
  rcases u with (u | u) | (u | u) <;> rcases v with (v | v) | (v | v) <;>
    simp only [unionPoint_inl_inl, unionPoint_inr_inl, unionPoint_inl_inr, unionPoint_inr_inr,
      Sum.map_inl, Sum.map_inr, circleOf, Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact (hslot (.inl _) (.inl _)).trans (by simp)
    | exact (hslot (.inl _) (.inr _)).trans (by simp)
    | exact (hslot (.inr _) (.inl _)).trans (by simp)
    | exact (hslot (.inr _) (.inr _)).trans (by simp)
    | simp [circleThrough]

/-- The circles of a state of a split union are those of the two states. -/
noncomputable def circleUnion (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    D.Circle B ⊕ D'.Circle B' ≃ (D.disjointUnion D').Circle (joinState B B') :=
  Equiv.ofBijective (fun C => (D.disjointUnion D').circleOf (joinState B B') (unionPoint
      (C.map (Function.surjInv (D.circleOf_surjective B))
        (Function.surjInv (D'.circleOf_surjective B'))))) <| by
    refine ⟨fun C C' h => ?_, fun C => ?_⟩
    · have h' := (circleOf_unionPoint_eq_iff B B' _ _).1 h
      rcases C with C | C <;> rcases C' with C' | C' <;>
        simp [Function.surjInv_eq] at h' ⊢ <;> exact h'
    · obtain ⟨z, rfl⟩ := (D.disjointUnion D').circleOf_surjective (joinState B B') C
      obtain ⟨u, rfl⟩ := (unionPoint (D := D) (D' := D')).surjective z
      refine ⟨Sum.map (D.circleOf B) (D'.circleOf B') u, (circleOf_unionPoint_eq_iff B B' _ _).2 ?_⟩
      rcases u with u | u <;> simp [Function.surjInv_eq]

/-- The circle through a point of a part, in the union. -/
lemma circleUnion_circleOf (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings))
    (u : ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) ⊕
      ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)) :
    circleUnion B B' (Sum.map (D.circleOf B) (D'.circleOf B') u) =
      (D.disjointUnion D').circleOf (joinState B B') (unionPoint u) := by
  refine (circleOf_unionPoint_eq_iff B B' _ _).2 ?_
  rcases u with u | u <;> simp [Function.surjInv_eq]

end UnorientedDiagram

end Canon
