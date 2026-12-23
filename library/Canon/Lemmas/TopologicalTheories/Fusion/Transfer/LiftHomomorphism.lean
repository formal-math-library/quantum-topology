/-
Central homomorphisms lifted along a monoidal homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Transfer.LiftHexagons
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift

/-!
# The lifted central homomorphism

The cells over those of a central homomorphism `K` satisfy all its laws, so they are a central
homomorphism into the source of the monoidal homomorphism (`liftCentralHomomorphism`).

This is the library's module `CentreTransfer.LiftHomomorphism` in the namespace
`FarTopology.Fusion.Transfer`,
kept here as that one cannot be imported together with the reduction of fusion 2-categories.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FarTopology.Fusion.Transfer

open HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {Z : Type u₃} [Bicategory.{w₃, v₃} Z] {M : Type u₁} [Bicategory.{w₁, v₁} M]
  {M' : Type u₂} [Bicategory.{w₂, v₂} M'] {MZ : MonoidalBicategory Z}
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (h₁ : H.HTA1 MB MB') (h₂ : H.HTA2 MB MB') {K : CentralHomomorphism Br MB'}
  (E : Pseudofunctor.Ends H.toPseudofunctor
    K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor)

/-- The cells over the lifted 1-morphisms are natural. -/
theorem liftCell_natural {b b' : Z} (f : b ⟶ b') :
    CellNatural (liftBraiding h₁ E b).squares (liftBraiding h₁ E b').squares (liftCell h₁ E f) :=
  cellNatural_pullCell (E.isEquivalence _) _ _ (squaresNatural_lift h₁ E _)
    (squaresNatural_lift h₁ E _) (K.cell_natural f)

/-- The cells over the lifted 1-morphisms are monoidal. -/
theorem liftCell_monoidal {b b' : Z} (f : b ⟶ b') : CellMonoidal (liftBraiding h₁ E b).monoidality
    (liftBraiding h₁ E b').monoidality (liftCell h₁ E f) :=
  cellMonoidal_pullCell (E.isEquivalence _) _ _ (squaresNatural_lift h₁ E _)
    (squaresNatural_lift h₁ E _) (K.cell_natural f) (squaresMonoidal_lift h₁ E _)
    (squaresMonoidal_lift h₁ E _) (K.cell_monoidal f)

/-- The cells over the lifted tensor comparison are natural. -/
theorem liftTensorCell_natural (b b' : Z) : CellNatural
    (tensorFamilySquares (liftBraiding h₁ E b).squares (liftBraiding h₁ E b').squares)
    (liftBraiding h₁ E (MZ.tensorObj b b')).squares (liftTensorCell h₁ E b b') :=
  cellNatural_pullCell (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b')) _ _
    (squaresNatural_liftTensor h₁ E b b') (squaresNatural_lift h₁ E _) (K.tensorLift_natural b b')

/-- The cells over the lifted tensor comparison are monoidal. -/
theorem liftTensorCell_monoidal (b b' : Z) : CellMonoidal
    (tensorMonoidality MB.pentagonator (liftBraiding h₁ E b).monoidality
      (liftBraiding h₁ E b').monoidality)
    (liftBraiding h₁ E (MZ.tensorObj b b')).monoidality (liftTensorCell h₁ E b b') :=
  cellMonoidal_pullCell (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b')) _ _
    (squaresNatural_liftTensor h₁ E b b') (squaresNatural_lift h₁ E _)
    (K.tensorLift_natural b b') (squaresMonoidal_liftTensor h₁ E b b')
    (squaresMonoidal_lift h₁ E _) (K.tensorLift_monoidal b b')

/-- The cells over those of `K` lift the monoidal homomorphism to half-braided objects. -/
theorem liftLaws_lift : LiftLaws (liftHomomorphism h₁ h₂ E).toMonoidalHomomorphismData
    (liftBraiding h₁ E) (fun f => liftCell h₁ E f) (liftTensorCell h₁ E) where
  cell_natural f := liftCell_natural h₁ E f
  cell_monoidal f := liftCell_monoidal h₁ E f
  cell_map₂ η := cellCompatible_of_over (E.isEquivalence _) (cellsOver_liftCell h₁ E _)
    (cellsOver_liftCell h₁ E _) (E.overCell_map₂ η) (K.cell_map₂ η)
  cell_id b := cellCompatible_of_over (E.isEquivalence b) (cellsOver_liftCell h₁ E _)
    (cellsOver_idCell _) (E.overCell_mapId b) (K.cell_id b)
  cell_comp f g := cellCompatible_of_over (E.isEquivalence _) (cellsOver_liftCell h₁ E _)
    ((cellsOver_liftCell h₁ E f).compCell (cellsOver_liftCell h₁ E g)) (E.overCell_mapComp f g)
    (K.cell_comp f g)
  tensorLift_natural := liftTensorCell_natural h₁ E
  tensorLift_monoidal := liftTensorCell_monoidal h₁ E
  tensorLift_square {b b' d d'} f g := cellCompatible_of_over
    (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b'))
    ((CellsOver.tensor (E.isEquivalence b) (E.isEquivalence b') (cellsOver_liftCell h₁ E f)
      (cellsOver_liftCell h₁ E g)).compCell (cellsOver_liftTensorCell h₁ E d d'))
    ((cellsOver_liftTensorCell h₁ E b b').compCell (cellsOver_liftCell h₁ E (MZ.tensorHom f g)))
    (overCell_liftχNat E f g) (K.tensorLift_square f g)
  tensorLift_assoc a b d := cellCompatible_of_over (isEquivalence_assocEnd E a b d)
    ((CellsOver.tensor (isEquivalence_tensorEnd (E.isEquivalence a) (E.isEquivalence b))
      (E.isEquivalence d) (cellsOver_liftTensorCell h₁ E a b) (cellsOver_idCell _)).compCell
        ((cellsOver_liftTensorCell h₁ E (MZ.tensorObj a b) d).compCell
          (cellsOver_liftCell h₁ E (MZ.assocApp a b d))))
    ((cellsOver_associatorCell h₁).compCell
      ((CellsOver.tensor (E.isEquivalence a)
        (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence d)) (cellsOver_idCell _)
        (cellsOver_liftTensorCell h₁ E b d)).compCell
          (cellsOver_liftTensorCell h₁ E a (MZ.tensorObj b d))))
    (overCell_liftω E a b d) (K.tensorLift_assoc a b d)

/-- The central homomorphism over `K`. -/
def liftCentralHomomorphism : CentralHomomorphism Br MB where
  toMonoidalHomomorphism := liftHomomorphism h₁ h₂ E
  halfBraiding := liftBraiding h₁ E
  cell f := liftCell h₁ E f
  tensorLift := liftTensorCell h₁ E
  __ := liftLaws_lift h₁ h₂ E
  liftsUnit := (liftLaws_lift h₁ h₂ E).liftsUnit
  u := liftU h₁ E
  u_naturality f g := liftU_naturality h₁ E f g
  u_comm b b' := cellCompatible_of_over
    (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b'))
    ((cellsOver_braidingCell (E.isEquivalence b') (squaresNatural_lift h₁ E b)
      (squaresMonoidal_lift h₁ E b)
      (fun _ _ _ hi => isEquivalence_tensorEnd (E.isEquivalence b') hi)).compCell
        (cellsOver_liftTensorCell h₁ E b' b))
    ((cellsOver_liftTensorCell h₁ E b b').compCell
      (cellsOver_liftCell h₁ E (Br.braiding.bApp b b')))
    (overCell_liftU h₁ E b b') (K.u_comm b b')
  hexagon₁ := respectsFirstHexagon_lift h₁ h₂ E
  hexagon₂ := respectsSecondHexagon_lift h₁ h₂ E

end FarTopology.Fusion.Transfer

end
