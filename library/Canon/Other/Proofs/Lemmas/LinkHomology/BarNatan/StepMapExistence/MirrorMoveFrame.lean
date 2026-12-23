import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveFrame

/-!
# The triangle of a third move in the second configuration

If the mirror images of two diagrams differ by a third move in standard position, then the
diagrams differ by the slide of the same triangle with all crossings switched. Its corners are
`b`, `a`, `c`, run in the other sense, and its third corner is closed by the `1`-smoothing.

## Main results

* `Canon.LinkHomology.ReidemeisterThreeData.isTriangleMove_mirror`;
* `Canon.LinkHomology.ReidemeisterThreeData.mirrorBase_two`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

/-- Renumbers the slots of a triangle when its corners are run in the other sense, the first two
changing places. -/
def reverse (x : Slot) : Slot := (Equiv.swap 0 1 x.1, 1 - x.2)

theorem side_reverse : ∀ x, side (reverse x) = reverse (side x) := by decide

theorem slide_reverse : ∀ x, slide (reverse x) = reverse (slide x) := by decide

theorem isOut_reverse : ∀ x, IsOut (reverse x) ↔ IsOut x := by decide

end Canon.UnorientedVirtualTangleDiagram.Triangle

namespace Canon.LinkHomology

open UnorientedVirtualTangleDiagram VirtualTangleDiagram Sum
open UnorientedVirtualTangleDiagram.Triangle (Slot IsOut reverse)

/-- The rotation of the slots at a crossing that leads to the mirror image. -/
def mirrorShift (D : LinkDiagram) (c : Fin D.numCrossings) : Fin 4 :=
  if D.isPositive c then 3 else 1

/-- The places of a mirror image as those of the diagram. -/
def mirrorPlace (D : LinkDiagram) :
    (ofLinkDiagram D.mirror).Place ≃ (ofLinkDiagram D).Place :=
  (D.rotateSlots (mirrorShift D)).sumCongr (Equiv.refl _)

theorem edge_mirrorPlace (D : LinkDiagram) (x : (ofLinkDiagram D.mirror).Place) :
    (ofLinkDiagram D).edge (mirrorPlace D x) =
      mirrorPlace D ((ofLinkDiagram D.mirror).edge x) := by
  rcases x with x | i
  · exact congrArg inl ((D.rotateSlots (mirrorShift D)).apply_symm_apply _).symm
  · exact i.elim0

theorem odd_mirrorShift (D : LinkDiagram) (c : Fin D.numCrossings) (b : Fin 4) :
    ((b + mirrorShift D c : Fin 4) : ℕ) % 2 = 1 - (b : ℕ) % 2 := by
  unfold mirrorShift
  cases D.isPositive c <;> revert b <;> decide

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)

/-- The crossings that are not corners, among those of `D`. -/
abbrev mirrorOuterEmb : M.Outer ↪ Fin (ofLinkDiagram D).numCrossings :=
  M.outerEmb

/-- The crossings that are not corners, among those of `D'`. -/
abbrev mirrorOuterEmb' : M.Outer ↪ Fin (ofLinkDiagram D').numCrossings :=
  M.outerEmb'

/-- The corners `b`, `a`, `c`. -/
def mirrorCornerEmb : Fin 3 ↪ Fin (ofLinkDiagram D).numCrossings :=
  (Equiv.swap 0 1).toEmbedding.trans M.cornerEmb

/-- The corners of the slid triangle, in the places of `a`, `b`, `c`. -/
def mirrorSlidCornerEmb : Fin 3 ↪ Fin (ofLinkDiagram D').numCrossings :=
  (Equiv.swap 0 1).toEmbedding.trans M.slidCornerEmb

/-- The first slot on the switched triangle at each corner. -/
def mirrorBase (j : Fin 3) : Fin 4 :=
  M.triangleBase (Equiv.swap 0 1 j) + mirrorShift D (M.mirrorCornerEmb j)

/-- The first slot on the switched slid triangle at each corner. -/
def mirrorSlidBase (j : Fin 3) : Fin 4 :=
  M.slidBase (Equiv.swap 0 1 j) + mirrorShift D' (M.mirrorSlidCornerEmb j)

/-- The slide of the places of the switched diagrams. -/
def mirrorPlaceEquiv : (ofLinkDiagram D).Place ≃ (ofLinkDiagram D').Place :=
  (mirrorPlace D).symm.trans (M.placeEquiv.trans (mirrorPlace D'))

theorem orientSlot_not (ε : Bool) (b k r : Fin 4) :
    b + k + orientSlot (!ε) r = b + orientSlot ε (1 - r) + k := by
  revert ε b k r; decide

/-- A slot at a corner of the switched triangle is that of the triangle run in the other sense. -/
theorem mirror_cornerPlace (x : Slot) :
    cornerPlace (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
        (!M.clockwise) M.mirrorCornerEmb M.mirrorBase x =
      mirrorPlace D (cornerPlace
        (D := (ofLinkDiagram D.mirror).toUnorientedVirtualTangleDiagram)
        M.clockwise M.cornerEmb M.triangleBase (reverse x)) :=
  congrArg inl (Prod.ext rfl (orientSlot_not _ _ _ _))

/-- A slot at a corner of the switched slid triangle, likewise. -/
theorem mirror_slidCornerPlace (x : Slot) :
    cornerPlace (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
        (!M.clockwise) M.mirrorSlidCornerEmb M.mirrorSlidBase x =
      mirrorPlace D' (cornerPlace
        (D := (ofLinkDiagram D'.mirror).toUnorientedVirtualTangleDiagram)
        M.clockwise M.slidCornerEmb M.slidBase (reverse x)) :=
  congrArg inl (Prod.ext rfl (orientSlot_not _ _ _ _))

/-- The switched triangle is a triangle move. -/
theorem isTriangleMove_mirror :
    IsTriangleMove (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (D' := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      (!M.clockwise) M.mirrorOuterEmb M.mirrorOuterEmb' M.mirrorCornerEmb M.mirrorBase
      M.mirrorSlidCornerEmb M.mirrorSlidBase M.mirrorPlaceEquiv
      (finCongr M.numCrossings_eq) := by
  obtain ⟨⟨hf, hf', hfree, hedge, houter, hcorner⟩, hfirst, hsecond, hthird, hmap⟩ :=
    M.isTriangleMove
  refine ⟨⟨⟨fun x hx => ?_, fun c => ?_⟩, ⟨fun x hx => ?_, fun c => ?_⟩, hfree, fun x => ?_,
    fun w => ?_, fun x => ?_⟩, ?_, ?_, ?_, fun j => ?_⟩
  · rw [M.mirror_cornerPlace, M.mirror_cornerPlace, edge_mirrorPlace,
      hf.edge_side _ (mt (Triangle.isOut_reverse x).1 hx), Triangle.side_reverse]
  · refine (hf.exists_outer_iff c).trans (not_congr ?_)
    refine Iff.trans Finset.mem_map (Iff.trans ?_ Finset.mem_map.symm)
    exact ⟨fun ⟨j, _, h⟩ => ⟨Equiv.swap 0 1 j, Finset.mem_univ _,
      (congrArg M.cornerEmb (Equiv.swap_apply_self 0 1 j)).trans h⟩,
      fun ⟨j, _, h⟩ => ⟨Equiv.swap 0 1 j, Finset.mem_univ _, h⟩⟩
  · rw [M.mirror_slidCornerPlace, M.mirror_slidCornerPlace, edge_mirrorPlace,
      hf'.edge_side _ (mt (Triangle.isOut_reverse x).1 hx), Triangle.side_reverse]
  · refine (hf'.exists_outer_iff c).trans (not_congr ?_)
    refine Iff.trans Finset.mem_map (Iff.trans ?_ Finset.mem_map.symm)
    exact ⟨fun ⟨j, _, h⟩ => ⟨Equiv.swap 0 1 j, Finset.mem_univ _,
      (congrArg M.slidCornerEmb (Equiv.swap_apply_self 0 1 j)).trans h⟩,
      fun ⟨j, _, h⟩ => ⟨Equiv.swap 0 1 j, Finset.mem_univ _, h⟩⟩
  · obtain ⟨y, rfl⟩ := (mirrorPlace D).surjective x
    simp only [mirrorPlaceEquiv, Equiv.trans_apply, edge_mirrorPlace, Equiv.symm_apply_apply]
    rw [hedge]
  · rcases w with ⟨i, r⟩ | i
    · have hp : ((ofLinkDiagram D).toUnorientedVirtualTangleDiagram).outerPlace M.mirrorOuterEmb
          (inl (i, r)) = mirrorPlace D (inl (i.1, r - mirrorShift D i.1)) :=
        (((mirrorPlace D).apply_symm_apply (inl (i.1, r))).symm : _)
      rw [hp, mirrorPlaceEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
      refine (congrArg (mirrorPlace D') (houter (inl (i, r - mirrorShift D i.1)))).trans ?_
      refine congrArg inl (Prod.ext rfl ?_)
      show r - mirrorShift D i.1 + mirrorShift D' (M.outerEmb' i) = r
      have hs : D'.isPositive (M.samePlace i.1) = D.isPositive i.1 := by
        have h : (!D'.isPositive (Fin.cast M.numCrossings_eq
            (Equiv.swap M.crossingA M.crossingB i.1))) = !D.isPositive i.1 := M.isPositive_eq i.1
        exact (congrArg (fun x => D'.isPositive (Fin.cast M.numCrossings_eq x))
          (Equiv.swap_apply_of_ne_of_ne (Ne.symm (i.2 0)) (Ne.symm (i.2 1))).symm).trans
            (Bool.not_inj h)
      show r - (if D.isPositive i.1 then 3 else 1) +
        (if D'.isPositive (M.samePlace i.1) then 3 else 1) = r
      rw [hs]
      exact (by decide : ∀ (p : Bool) (r : Fin 4),
        (r - if p then 3 else 1) + (if p then 3 else 1) = r) _ r
    · exact i.elim0
  · rw [M.mirror_cornerPlace, mirrorPlaceEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.trans_apply, hcorner, Triangle.slide_reverse, ← M.mirror_slidCornerPlace]
  · exact ⟨(odd_mirrorShift _ _ _).trans (congrArg (1 - ·) hsecond.1),
      (odd_mirrorShift _ _ _).trans (congrArg (1 - ·) hsecond.2)⟩
  · exact ⟨(odd_mirrorShift _ _ _).trans (congrArg (1 - ·) hfirst.1),
      (odd_mirrorShift _ _ _).trans (congrArg (1 - ·) hfirst.2)⟩
  · exact (odd_mirrorShift _ _ _).trans ((congrArg (1 - ·) hthird).trans
      (odd_mirrorShift _ _ _).symm)
  · refine (hmap (Equiv.swap 0 1 j)).trans (congrArg M.slidCornerEmb ?_)
    revert j
    decide

/-- The kept corner of the switched triangle is closed by the `1`-smoothing. -/
theorem mirrorBase_two : (M.mirrorBase 2 : ℕ) % 2 = 1 := by
  exact (odd_mirrorShift _ _ _).trans (congrArg (1 - ·) M.triangleBase_two)

end ReidemeisterThreeData

end Canon.LinkHomology

end
