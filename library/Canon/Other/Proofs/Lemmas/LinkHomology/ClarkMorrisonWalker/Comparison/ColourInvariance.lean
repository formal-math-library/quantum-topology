import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCriterion

/-!
# Values at twisted states are invariant under homotopy

Where a comparison is twisted at a state by a colouring to which the edges there give value zero,
the saddles there have value zero at the first colour, so homotopic disoriented maps have equal
values between two such states. Hence a lift up to homotopy and a unit of a formal map whose
disoriented value is one is the lift of the normalised class.

## Main results

* `ClarkMorrisonWalker.FormalComparison.homColour_eq_of_homotopy`;
* `ClarkMorrisonWalker.FormalComparison.quotient_map_eq_liftClass_normalised_of_value`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.FormalComparison

open CategoryTheory BarNatan LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram normalised changeRingHom)

attribute [local instance] Mat_.linear

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero GaussianInt gaussianUnitI D} {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'}

/-- An edge into a state twisted by a colouring to which it gives value zero has value zero at the
first colour, after any morphism. -/
theorem homColour_comp_edgeMap {B C : Finset (Fin D.numCrossings)}
    [IsEmpty (disorientedSmoothing D C).Mark] {k : (stateSmoothing hD C).Circle → Bool}
    (hk : κ.IsTwistedAt C k)
    (he : ∀ w, undottedColour w k Fin.elim0 (edgeEntry ℤ hD B C) = 0)
    {X : UndottedDisorientedCob GaussianInt gaussianUnitI} [IsEmpty X.smoothing.Mark]
    (f : X ⟶ ⟨disorientedSmoothing D B, stateShift D B⟩) (x : X.smoothing.Circle → Bool) :
    homColour x (fun _ => false) (f ≫ edgeMap gaussianUnitI D B C) = 0 := by
  classical
  rw [← κ.entry_edgeMatrix B C]
  show homColour x (fun _ => false) (f ≫ (κ.iso B).inv ≫
    (plainFunctor GaussianInt gaussianUnitI).map (edgeEntry GaussianInt hD B C) ≫
      (κ.iso C).hom) = 0
  rw [← Category.assoc]
  refine (homColour_comp _ _ _ _).trans (Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right _ ?_)
  refine (homColour_comp _ _ _ _).trans (Finset.sum_eq_zero fun z _ => ?_)
  by_cases hz : z = k
  · subst hz
    refine mul_eq_zero_of_left ?_ _
    rw [← changeRing_edgeEntry (Int.castRingHom GaussianInt) hD B C]
    exact (homColour_plainFunctor_changeRing _ w z).trans
      ((congrArg GaussianInt.toComplex (he w)).trans (_root_.map_zero _))
  · exact mul_eq_zero_of_right _ ((hk.hom_eq z).trans (if_neg hz))

/-- An edge out of a state twisted by a colouring to which it gives value zero has value zero at
the first colour, before any morphism. -/
theorem homColour_edgeMap_comp {B C : Finset (Fin D.numCrossings)}
    [IsEmpty (disorientedSmoothing D B).Mark] {k : (stateSmoothing hD B).Circle → Bool}
    (hk : κ.IsTwistedAt B k)
    (he : ∀ w, undottedColour k w Fin.elim0 (edgeEntry ℤ hD B C) = 0)
    {Y : UndottedDisorientedCob GaussianInt gaussianUnitI} [IsEmpty Y.smoothing.Mark]
    (g : (⟨disorientedSmoothing D C, stateShift D C⟩ :
      UndottedDisorientedCob GaussianInt gaussianUnitI) ⟶ Y)
    (y : Y.smoothing.Circle → Bool) :
    homColour (fun _ => false) y (edgeMap gaussianUnitI D B C ≫ g) = 0 := by
  classical
  rw [← κ.entry_edgeMatrix B C]
  show homColour (fun _ => false) y (((κ.iso B).inv ≫
    (plainFunctor GaussianInt gaussianUnitI).map (edgeEntry GaussianInt hD B C) ≫
      (κ.iso C).hom) ≫ g) = 0
  rw [Category.assoc, Category.assoc]
  refine (homColour_comp _ _ _ _).trans (Finset.sum_eq_zero fun z _ => ?_)
  by_cases hz : z = k
  · subst hz
    refine mul_eq_zero_of_right _ ?_
    refine (homColour_comp _ _ _ _).trans (Finset.sum_eq_zero fun w _ => mul_eq_zero_of_left ?_ _)
    rw [← changeRing_edgeEntry (Int.castRingHom GaussianInt) hD B C]
    exact (homColour_plainFunctor_changeRing _ z w).trans
      ((congrArg GaussianInt.toComplex (he w)).trans (_root_.map_zero _))
  · exact mul_eq_zero_of_left ((hk.inv_eq z).trans (if_neg hz)) _

variable {a : ColourCycle ((ofLinkDiagram D).bracket ℤ hD) Fin.elim0}
  {a' : ColourCycle ((ofLinkDiagram D').bracket ℤ hD') Fin.elim0}
  [IsEmpty (disorientedSmoothing D a.index.1).Mark]
  [IsEmpty (disorientedSmoothing D' a'.index.1).Mark]
  (ha : κ.IsTwistedAt a.index.1 a.colour) (ha' : κ'.IsTwistedAt a'.index.1 a'.colour)

include ha ha'

/-- **Homotopic maps have equal values at the first colours between twisted colour cycles.** -/
theorem homColour_eq_of_homotopy {φ φ' : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (H : Homotopy φ φ') :
    homColour (X := ⟨disorientedSmoothing D a.index.1, stateShift D a.index.1⟩)
        (Y := ⟨disorientedSmoothing D' a'.index.1, stateShift D' a'.index.1⟩)
        (fun _ => false) (fun _ => false) (φ.f 0 a.index a'.index) =
      homColour (X := ⟨disorientedSmoothing D a.index.1, stateShift D a.index.1⟩)
        (Y := ⟨disorientedSmoothing D' a'.index.1, stateShift D' a'.index.1⟩)
        (fun _ => false) (fun _ => false) (φ'.f 0 a.index a'.index) := by
  classical
  rw [H.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)]
  erw [Mat_.add_apply, Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply]
  let v := homColour (X := ⟨disorientedSmoothing D a.index.1, stateShift D a.index.1⟩)
    (Y := ⟨disorientedSmoothing D' a'.index.1, stateShift D' a'.index.1⟩)
    (fun _ => false) (fun _ => false)
  have key : ∀ p q r, v p = 0 → v q = 0 → v (p + q + r) = v r := fun p q r hp hq => by
    rw [_root_.map_add, _root_.map_add, hp, hq, zero_add, zero_add]
  refine key _ _ _ ((_root_.map_sum v _ _).trans (Finset.sum_eq_zero fun C _ => ?_))
    ((_root_.map_sum v _ _).trans (Finset.sum_eq_zero fun C _ => ?_))
  · rw [show (disorientedComplex D h).d 0 1 = bracketHom GaussianInt gaussianUnitI D 0 from
      CochainComplex.of_d (bracketObj GaussianInt gaussianUnitI D)
        (bracketHom GaussianInt gaussianUnitI D) 0]
    refine homColour_edgeMap_comp ha (fun w => ?_) _ _
    exact (congrArg _ (bracket_d ℤ hD 0 a.index C).symm).trans
      (a.edge_out C w)
  · rw [show (disorientedComplex D' h').d (-1) 0 = bracketHom GaussianInt gaussianUnitI D' (-1)
      from CochainComplex.of_d (bracketObj GaussianInt gaussianUnitI D')
        (bracketHom GaussianInt gaussianUnitI D') (-1)]
    refine homColour_comp_edgeMap ha' (fun w => ?_) _ _
    exact (congrArg _ (bracket_d ℤ hD' (-1) C a'.index).symm).trans
      (a'.edge_in C w)

/-- The value of a lift times a scalar is the scalar times the pairing. -/
theorem homColour_lift_comp_scalarMap
    (ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') (c : GaussianInt) :
    homColour (X := ⟨disorientedSmoothing D a.index.1, stateShift D a.index.1⟩)
        (Y := ⟨disorientedSmoothing D' a'.index.1, stateShift D' a'.index.1⟩)
        (fun _ => false) (fun _ => false)
        ((κ.lift κ' (h := h) (h' := h') (changeRingHom (Int.castRingHom GaussianInt) ψ) ≫
          scalarMap h' c).f 0 a.index a'.index) =
      GaussianInt.toComplex (c * colourPairing a a' ψ) := by
  let v := homColour (X := ⟨disorientedSmoothing D a.index.1, stateShift D a.index.1⟩)
    (Y := ⟨disorientedSmoothing D' a'.index.1, stateShift D' a'.index.1⟩)
    (fun _ => false) (fun _ => false)
  refine (congrArg v (f_comp_scalarMap _ _ 0 a.index a'.index)).trans ?_
  refine (homColour_smul _ _ _ _).trans (((congrArg (GaussianInt.toComplex c * ·) ?_)).trans
    (_root_.map_mul _ _ _).symm)
  refine (congrArg v ((κ.lift_f_apply κ' _ 0 a.index a'.index).trans (congrArg (κ.entry κ')
    (VirtualTangleDiagram.changeRingHom_apply (Int.castRingHom GaussianInt) ψ 0 a.index
      a'.index)))).trans (ha.homColour_entry ha' (ψ.f 0 a.index a'.index))

/-- **A lift up to homotopy and a unit whose value at the first colours is one is the lift of the
normalised class.** -/
theorem quotient_map_eq_liftClass_normalised_of_value
    {ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hl : κ.IsLiftUpToUnit κ' (changeRingHom (Int.castRingHom GaussianInt) ψ) φ)
    (hone : homColour (X := ⟨disorientedSmoothing D a.index.1, stateShift D a.index.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.index.1, stateShift D' a'.index.1⟩)
      (fun _ => false) (fun _ => false) (φ.f 0 a.index a'.index) = 1) :
    (HomotopyCategory.quotient _ _).map φ = κ.liftClass κ' (normalised a a' ψ) := by
  obtain ⟨u, ⟨H⟩⟩ := hl
  refine quotient_map_eq_liftClass_normalised κ κ' (u := u) ?_ H
  apply (injective_iff_map_eq_zero GaussianInt.toComplex).mpr
    (fun z hz => GaussianInt.toComplex_eq_zero.1 hz)
  exact (homColour_lift_comp_scalarMap (h := h) (h' := h') ha ha' ψ u).symm.trans
    (((homColour_eq_of_homotopy ha ha' H).symm.trans hone).trans (_root_.map_one _).symm)

end Canon.ClarkMorrisonWalker.FormalComparison

end
