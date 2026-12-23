import Canon.Other.Proofs.LinkHomology.BarNatan.Cut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Renaming

/-!
# Cuts refined piece by piece

A cut of a diagram whose pieces are cut in turn gives one along the composite arc diagram. A cut
along the composite refines the two levels when it has the same crossings and each free circle of
the diagram runs along the same component on either side. Then it carries the components of every
state as the two levels do.

## Main definitions

* `Canon.BarNatan.Cut.IsRefinement`.

## Main results

* `Canon.BarNatan.Cut.IsRefinement.stateComponent_circleEquiv`
-/

noncomputable section

namespace Canon.BarNatan

open UnorientedVirtualTangleDiagram Sum Smoothing

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

namespace Cut

variable {A : ArcCode k l} {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}
  (c : Cut A T D)

theorem crossing_mem_state {B : ∀ i, Finset (Fin (T i).numCrossings)} {i : Fin d}
    {a : Fin (T i).numCrossings} : c.crossing ⟨i, a⟩ ∈ c.state B ↔ a ∈ B i := by
  rw [Finset.mem_map_equiv, ← A.mem_joinedState c.pieces (B := B)]
  simp [renumber]

theorem fillPlace_symm_crossing (i : Fin d) (a : Fin (T i).numCrossings) (r : Fin 4) :
    (A.fillPlace c.pieces).symm (inl (A.fillCrossing c.pieces ⟨i, a⟩, r)) = inl ⟨i, (a, r)⟩ :=
  (Equiv.symm_apply_eq _).2 rfl

theorem fillPlace_symm_rim (o : Fin l) :
    (A.fillPlace c.pieces).symm (inr o) = inr o :=
  (Equiv.symm_apply_eq _).2 rfl

/-- A place of a crossing as a point of the filling. -/
theorem spot_crossing (i : Fin d) (a : Fin (T i).numCrossings) (r : Fin 4) :
    c.spot (inl (inl (c.crossing ⟨i, a⟩, r))) = inl (inl ⟨i, inl (inl (a, r))⟩) := by
  simp [spot, renumber, ArcCode.fillSpot, ArcCode.pieceSpot, ArcCode.remainingIncl,
    c.fillPlace_symm_crossing]

/-- A place of the rim as a point of the filling. -/
theorem spot_rim (o : Fin l) : c.spot (inl (inr o)) = inl (inr (inr o)) := by
  simp [spot, renumber, ArcCode.fillSpot, ArcCode.pieceSpot, ArcCode.remainingIncl,
    c.fillPlace_symm_rim]

end Cut

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {A : ArcCode k l}
  {E : ∀ i, ArcCode (k' i) (k i)} {S : ∀ i j, VirtualTangleDiagram (k' i j)}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}

/-- The pieces of two levels of cuts, listed level by level. -/
abbrev flatPieces (S : ∀ i j, VirtualTangleDiagram (k' i j)) (p : Fin (∑ i, d' i)) :
    VirtualTangleDiagram (ArcCode.compHoles k' p) :=
  S (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

/-- States of the pieces of two levels, listed level by level. -/
abbrev flatStates (B : ∀ i j, Finset (Fin (S i j).numCrossings)) (p : Fin (∑ i, d' i)) :
    Finset (Fin (flatPieces S p).numCrossings) :=
  B (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

namespace Cut

variable (cA : Cut A T D) (cE : ∀ i, Cut (E i) (S i) (T i))
  (cC : Cut (A.comp E) (flatPieces S) D)

/-- A point of the diagram as a point of the two levels of cuts. -/
def refinedSpot (y : D.Spot) :
    A.FillSpot fun i => (E i).FillSpot fun j => (S i j).toUnorientedVirtualTangleDiagram.Spot :=
  Sum.map (Sum.map (Sigma.map id fun i => (cE i).spot) id) id (cA.spot y)

/-- A cut along the composite diagram refines the two levels of cuts. -/
structure IsRefinement : Prop where
  /-- The crossings are the same. -/
  crossing_eq : ∀ p a, cC.crossing ⟨p, a⟩ =
    cA.crossing ⟨(finSigmaFinEquiv.symm p).1,
      (cE (finSigmaFinEquiv.symm p).1).crossing ⟨(finSigmaFinEquiv.symm p).2, a⟩⟩
  /-- A free circle is on the same component on either side, at every state. -/
  linked : ∀ (f : Fin D.numFreeCircles) (hS : ∀ i j, (S i j).IsPlanar)
    (B : ∀ i j, Finset (Fin (S i j).numCrossings)),
    A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
        (fun i j => stateComponent (hS i j) (B i j))
        (A.nestSpot E (cC.spot (inr f))) =
      A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
        (fun i j => stateComponent (hS i j) (B i j)) (refinedSpot cA cE (inr f))

variable {cA cE cC} (h : IsRefinement cA cE cC)

include h

/-- The states correspond. -/
theorem IsRefinement.state_eq (B : ∀ i j, Finset (Fin (S i j).numCrossings)) :
    cC.state (flatStates B) = cA.state fun i => (cE i).state (B i) := by
  refine Finset.ext fun z => ?_
  obtain ⟨⟨p, a⟩, rfl⟩ := cC.crossing.surjective z
  rw [cC.crossing_mem_state, h.crossing_eq, cA.crossing_mem_state, (cE _).crossing_mem_state]

/-- The places of the diagram are the same points of the two levels. -/
theorem IsRefinement.spot_place (x : D.Place) :
    A.nestSpot E (cC.spot (inl x)) = refinedSpot cA cE (inl x) := by
  rcases x with ⟨z, r⟩ | o
  · obtain ⟨⟨p, a⟩, rfl⟩ := cC.crossing.surjective z
    rw [cC.spot_crossing, refinedSpot, h.crossing_eq, cA.spot_crossing]
    simp [ArcCode.nestSpot, Sigma.map, (cE _).spot_crossing]
  · simp [cC.spot_rim, refinedSpot, cA.spot_rim, ArcCode.nestSpot, ArcCode.nestPointSpot,
      ArcCode.compPoint, ArcCode.compPointEquiv, ArcCode.remainingIncl]

theorem IsRefinement.component_eq (y : D.Spot) (hS : ∀ i j, (S i j).IsPlanar)
    (B : ∀ i j, Finset (Fin (S i j).numCrossings)) :
    A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
        (fun i j => stateComponent (hS i j) (B i j))
        (A.nestSpot E (cC.spot y)) =
      A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
        (fun i j => stateComponent (hS i j) (B i j)) (refinedSpot cA cE y) := by
  rcases y with x | f
  · rw [h.spot_place]
  · exact h.linked f hS B

omit h

variable (hS : ∀ i j, (S i j).IsPlanar) (hT : ∀ i, (T i).IsPlanar) (hD : D.IsPlanar)
  (B : ∀ i j, Finset (Fin (S i j).numCrossings))

variable (cA cE) in
/-- The renaming of circles of two levels of cuts. -/
def levelsCircleEquiv :
    (A.fillSmoothing (ArcCode.innerFill E fun i j => stateSmoothing (hS i j) (B i j))).Circle ≃
      (stateSmoothing hD (cA.state fun i => (cE i).state (B i))).Circle :=
  (A.circleEquiv (fun i => (cE i).circleEquiv (hS i) (hT i) (B i))
    fun i => (cE i).matching_eq (hS i) (hT i) (B i)).trans
    (cA.circleEquiv hT hD fun i => (cE i).state (B i))

variable (cA cE) in
include hT in
theorem levels_matching_eq :
    (stateSmoothing hD (cA.state fun i => (cE i).state (B i))).matching =
      (A.fillSmoothing
        (ArcCode.innerFill E fun i j => stateSmoothing (hS i j) (B i j))).matching :=
  (cA.matching_eq hT hD _).trans
    (A.fillSmoothing_matching_eq fun i => (cE i).matching_eq (hS i) (hT i) (B i))

variable (cA cE) in
/-- Two levels of cuts carry the component through each point to that through the same point. -/
theorem stateComponent_levelsCircleEquiv (y : D.Spot) :
    Component.map (levelsCircleEquiv cA cE hS hT hD B) (levels_matching_eq cA cE hS hT hD B)
        (A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
          (fun i j => stateComponent (hS i j) (B i j)) (refinedSpot cA cE y)) =
      stateComponent hD (cA.state fun i => (cE i).state (B i)) y := by
  refine (Component.map_map (A.circleEquiv (fun i => (cE i).circleEquiv (hS i) (hT i) (B i))
      fun i => (cE i).matching_eq (hS i) (hT i) (B i))
    (A.fillSmoothing_matching_eq fun i => (cE i).matching_eq (hS i) (hT i) (B i))
    (cA.circleEquiv hT hD fun i => (cE i).state (B i)) (cA.matching_eq hT hD _) _).symm.trans ?_
  refine (congrArg _ (A.fillComponent_relabel (fun i => (cE i).circleEquiv (hS i) (hT i) (B i))
    (fun i => (cE i).matching_eq (hS i) (hT i) (B i)) _ _ (fun i => (cE i).spot)
    (fun i q => (cE i).stateComponent_circleEquiv (hS i) (hT i) (B i) q) (cA.spot y))).trans ?_
  exact cA.stateComponent_circleEquiv hT hD _ y

include h in
/-- The refined cut carries the component through each point to that through the same point of
the two levels. -/
theorem IsRefinement.stateComponent_circleEquiv (y : D.Spot) :
    Component.map ((A.nestEquiv E fun i j => stateSmoothing (hS i j) (B i j)).symm.trans
        (cC.circleEquiv (fun p => hS _ _) hD (flatStates B)))
        ((cC.matching_eq (fun p => hS _ _) hD (flatStates B)).trans
          (A.nest_matching E fun i j => stateSmoothing (hS i j) (B i j)).symm)
        (A.innerComponent E (fun i j => stateSmoothing (hS i j) (B i j))
          (fun i j => stateComponent (hS i j) (B i j)) (refinedSpot cA cE y)) =
      stateComponent hD (cC.state (flatStates B)) y := by
  rw [← h.component_eq y hS B]
  refine (congrArg _ (A.fillComponent_nest E (fun i j => stateSmoothing (hS i j) (B i j))
      (Q := fun i j => (S i j).toUnorientedVirtualTangleDiagram.Spot)
      (fun i j => stateComponent (hS i j) (B i j)) (cC.spot y)).symm).trans ?_
  refine (Component.map_map _ _ _ _ _).trans ?_
  simp only [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  exact cC.stateComponent_circleEquiv (fun p => hS _ _) hD (flatStates B) y

end Cut

end Canon.BarNatan

end
