/-
The half-braidings of the units along a monoidal homomorphism.
-/
import Canon.Lemmas.Supplements.DrinfeldCentre.OverTwoUnitors
import Canon.Lemmas.Supplements.DrinfeldCentre.OverUnitPastings
import Canon.Lemmas.Supplements.DrinfeldCentre.UnitLaws

/-!
# The half-braidings of the units over one another

A monoidal equivalence `H` carries the half-braiding of the unit, which consists of the two
unitors, to that of the unit.

* `Supplements.unitBraidSquares`: the squares of the half-braidings.
* `Supplements.squaresNatural_unit`, `Supplements.squaresMonoidal_unit`: the naturality squares
  and the monoidality cells correspond.
* `Supplements.cellsOver_leftUnitorCell`, `Supplements.cellsOver_rightUnitorCell`: so do the
  cells over the unitors.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open FurtherNotions.UnitUnique (isEquivalence_assocApp isEquivalence_lApp isEquivalence_rApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

section Unitors

variable {P P' : B'} {A A' : B} {e : P ⟶ H.obj A} {e' : P' ⟶ H.obj A'}

/-- The unit of the right unitor lies over the unit of the right unitor. -/
theorem overCell_rUnit :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd e H.ι.hom))
      (H.toPseudofunctor.compOver (δEndSquareAt e) (δSquareAt e))
      (MB'.rHomInvId P).symm.hom (MB.rHomInvId A).symm.hom := by
  refine Pseudofunctor.OverCell.of_whiskerRight (nx' := δEndSquareAt e)
    (isEquivalence_rApp MB.tensorUnit A) ?_
  refine overCell_cancel_right' (whiskerLeftIso _ (MB'.rInvHomId P))
    (whiskerLeftIso _ (MB.rInvHomId A))
    (overCell_congr (MB'.tensorUnit.rAdjunction P).left_triangle.symm
      (MB.tensorUnit.rAdjunction A).left_triangle.symm ?_)
    (overCell_rCounit.whiskerLeft (δEndSquareAt e))
  exact (Pseudofunctor.OverCell.leftUnitor_hom _).comp (Pseudofunctor.OverCell.rightUnitor_inv _)

variable [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- The naturality cells of the inverse right unitor lie over one another. -/
theorem overCell_rInvNat (he : Bicategory.IsEquivalence e) {u : P ⟶ P'} {f : A ⟶ A'}
    (n : u ≫ e' ≅ e ≫ H.map f) :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver n (δSquareAt e'))
      (H.toPseudofunctor.compOver (δSquareAt e)
        (H.tensorSquare n (H.toPseudofunctor.idOver H.ι.hom)))
      (MB'.tensorUnit.rInvNat u).hom (MB.tensorUnit.rInvNat f).hom := by
  let s := H.toPseudofunctor.reflect₂Iso he (H.toPseudofunctor.compOver n (δSquareAt e'))
    (H.toPseudofunctor.compOver (δSquareAt e)
      (H.tensorSquare n (H.toPseudofunctor.idOver H.ι.hom))) (MB'.tensorUnit.rInvNat u)
  have hs := H.toPseudofunctor.overCell_reflect₂ he
    (H.toPseudofunctor.compOver n (δSquareAt e'))
    (H.toPseudofunctor.compOver (δSquareAt e)
      (H.tensorSquare n (H.toPseudofunctor.idOver H.ι.hom))) (MB'.tensorUnit.rInvNat u).hom
  have h₁ : SquareComm (pasteNat s (MB.tensorUnit.rNat f)) (idNat f)
      (MB.rInvHomId A).hom (MB.rInvHomId A').hom :=
    Pseudofunctor.OverCell.squareComm he
      (Pseudofunctor.OverCell.pasteNat (N := s) hs (overCell_rNat n))
      (Pseudofunctor.OverCell.idNat n) overCell_rCounit overCell_rCounit
      (rInvHomId_squareComm MB' u)
  have hp := (cancel_mono _).1 (Eq.trans (Eq.symm h₁) (rInvHomId_squareComm MB f))
  have h : s = MB.tensorUnit.rInvNat f := pasteNat_left_cancel (MB.rHomInvId A') _ hp
  rw [← h]
  exact hs

end Unitors

section Image

variable {P P' Q : B'} {A A' D : B} {e : P ⟶ H.obj A} {e' : P' ⟶ H.obj A'} {l : P ⟶ P'}
  {r : P' ⟶ P} {L : A ⟶ A'} {R : A' ⟶ A} {nl : l ≫ e' ≅ e ≫ H.map L} {nr : r ≫ e ≅ e' ≫ H.map R}
  {η : 𝟙 P ≅ l ≫ r} {η₀ : 𝟙 A ≅ L ≫ R}

/-- A unit tensored with an identity on the left lies over one. -/
theorem overCell_mapUnit_left
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver e) (H.toPseudofunctor.compOver nl nr)
      η.hom η₀.hom) (i : Q ⟶ H.obj D) :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd i e))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver i) nl)
        (H.tensorSquare (H.toPseudofunctor.idOver i) nr))
      ((tensorLeftBy MB'.toTensorAssociator Q).mapUnitIso η).hom
      ((tensorLeftBy MB.toTensorAssociator D).mapUnitIso η₀).hom := by
  have hi : H.toPseudofunctor.OverCell
      (H.tensorSquare (H.toPseudofunctor.idOver i) (H.toPseudofunctor.idOver e))
      (H.toPseudofunctor.idOver (H.tensorEnd i e))
      ((tensorLeftBy MB'.toTensorAssociator Q).mapId P).hom
      ((tensorLeftBy MB.toTensorAssociator D).mapId A).hom :=
    overCell_congr (tensorLeftBy_mapId_hom MB' Q P).symm (tensorLeftBy_mapId_hom MB D A).symm
      overCell_tensorIdIso
  exact hi.inv.comp ((overCell_leftMap₂ h i).comp (overCell_leftComp nl nr i))

/-- A unit tensored with an identity on the right lies over one. -/
theorem overCell_mapUnit_right
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver e) (H.toPseudofunctor.compOver nl nr)
      η.hom η₀.hom) (i : Q ⟶ H.obj D) :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd e i))
      (H.toPseudofunctor.compOver (H.tensorSquare nl (H.toPseudofunctor.idOver i))
        (H.tensorSquare nr (H.toPseudofunctor.idOver i)))
      ((tensorRightBy MB'.toTensorAssociator Q).mapUnitIso η).hom
      ((tensorRightBy MB.toTensorAssociator D).mapUnitIso η₀).hom := by
  have hi : H.toPseudofunctor.OverCell
      (H.tensorSquare (H.toPseudofunctor.idOver e) (H.toPseudofunctor.idOver i))
      (H.toPseudofunctor.idOver (H.tensorEnd e i))
      ((tensorRightBy MB'.toTensorAssociator Q).mapId P).hom
      ((tensorRightBy MB.toTensorAssociator D).mapId A).hom :=
    overCell_congr (tensorRightBy_mapId_hom MB' P Q).symm (tensorRightBy_mapId_hom MB A D).symm
      overCell_tensorIdIso
  exact hi.inv.comp ((overCell_rightMap₂ h i).comp (overCell_rightComp nl nr i))

end Image

variable (H) in
/-- The half-braiding of the unit lies over that of the unit. -/
abbrev unitBraidSquares : BraidSquares H H.ι.hom (unitBraid MB).app (unitBraid MB').app :=
  fun _ _ i => H.toPseudofunctor.compOver (γSquareAt i) (δSquareAt i)

variable [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- The naturality squares of the half-braiding of the unit lie over one another. -/
theorem squaresNatural_unit : SquaresNatural (unitBraidSquares H)
    (fun t => (unitBraid MB).naturality t) (fun t => (unitBraid MB').naturality t) := by
  intro z z' x x' i i' hi u g n
  exact overCell_congr
    (congrArg Iso.hom (naturality_comp_eq_pasteNat MB'.tensorUnit.leftUnitor.hom
      MB'.tensorUnit.rightUnitor.inv u)).symm
    (congrArg Iso.hom (naturality_comp_eq_pasteNat MB.tensorUnit.leftUnitor.hom
      MB.tensorUnit.rightUnitor.inv g)).symm
    (Pseudofunctor.OverCell.pasteNat (overCell_lNat n) (overCell_rInvNat hi n))

variable (hH : H.HTA1 MB MB') (hH' : H.HTA2 MB MB')

include hH hH' in
/-- The monoidality cells of the half-braiding of the unit lie over one another. -/
theorem squaresMonoidal_unit :
    SquaresMonoidal (unitBraidSquares H) (unitMonoidality MB) (unitMonoidality MB') := by
  intro z w x y i j hi hj
  have hij := isEquivalence_tensorEnd hi hj
  exact overCell_unitPaste (overCell_lambda hH hH' hi hj) (overCell_rho hH hH' hi hj)
    (overCell_mu hH' hi hj) overCell_rCounit (overCell_mapUnit_left overCell_rUnit i)
    (overCell_mapUnit_right overCell_rCounit.inv j) (overCell_rightComp _ _ j)
    (overCell_leftComp _ _ i)

variable {P : B'} {A : B} {e : P ⟶ H.obj A} (he : Bicategory.IsEquivalence e)
  {hA : BraidFamily MB.toTensorAssociator A} {hD : BraidFamily MB'.toTensorAssociator P}
  (sq : BraidSquares H e hA hD)

include hH hH' he in
/-- The cells over the left unitors lie over one another. -/
theorem cellsOver_leftUnitorCell : CellsOver (tensorBraidSquares (unitBraidSquares H) sq) sq
    (γSquareAt e) (leftUnitorCell MB hA) (leftUnitorCell MB' hD) := fun z x i hi =>
  overCell_unitorPass (overCell_lambda hH hH' he hi) (overCell_lNat (sq i))
    (overCell_changeUnitor
      (overCell_afterInverse overCell_assocCounit (overCell_lambda hH hH' hi he))
      (overCell_rightComp _ _ e) (overCell_mapUnit_right overCell_rCounit.inv e)
      (overCell_mu hH' hi he)) (Pseudofunctor.OverCell.refl _)

include hH hH' he in
/-- The cells over the right unitors lie over one another. -/
theorem cellsOver_rightUnitorCell : CellsOver (tensorBraidSquares sq (unitBraidSquares H)) sq
    (δEndSquareAt e) (rightUnitorCell MB hA) (rightUnitorCell MB' hD) := fun z x i hi =>
  overCell_unitorPass
    (overCell_changeUnitor (overCell_mu hH' he hi) (overCell_leftComp _ _ e)
      (overCell_mapUnit_left overCell_rCounit.inv e)
      (overCell_afterInverse overCell_assocCounit (overCell_rho hH hH' he hi)))
    (overCell_rNat (sq i)) (overCell_rho hH hH' hi he)
    (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp
      (Pseudofunctor.OverCell.associator_inv _ _ _))

end Supplements

end
