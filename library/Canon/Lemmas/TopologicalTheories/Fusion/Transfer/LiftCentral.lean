/-
The cells of a central homomorphism lifted along a monoidal homomorphism.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.LiftAxioms
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverTensorFamily
import Canon.Lemmas.TopologicalTheories.Fusion.Transfer.PullHom

/-!
# The lift of the cells of a central homomorphism

Let `H` be homomorphism data with both axioms that are an equivalence on every category of
1-cells, and `K` a central homomorphism into its target, with ends `E` over its source.  The
half-braidings of `K` pull back along the ends, and every cell of `K` over a 1-cell has a cell
over it.

This is the library's module `CentreTransfer.LiftCentral` in the namespace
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
  (h₁ : H.HTA1 MB MB') {K : CentralHomomorphism Br MB'}
  (E : Pseudofunctor.Ends H.toPseudofunctor
    K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor)

/-- The half-braiding of a value of the lift. -/
def liftBraiding (b : Z) : TwoHalfBraiding MB (E.obj b) :=
  pullHalfBraiding (E.isEquivalence b) (K.halfBraiding b) h₁

/-- The squares under the half-braiding of a value of the lift. -/
abbrev liftBraidSquares (b : Z) :
    BraidSquares H (E.app b) (liftBraiding h₁ E b).app (K.halfBraiding b).app :=
  pullSquare (E.isEquivalence b) (K.halfBraiding b)

/-- The naturality cells of a lifted half-braiding lie over those of the half-braiding. -/
theorem squaresNatural_lift (b : Z) : SquaresNatural (liftBraidSquares h₁ E b)
    (liftBraiding h₁ E b).squares (K.halfBraiding b).squares :=
  squaresNatural_pull (E.isEquivalence b) (K.halfBraiding b)

/-- The monoidality cells of a lifted half-braiding lie over those of the half-braiding. -/
theorem squaresMonoidal_lift (b : Z) : SquaresMonoidal (liftBraidSquares h₁ E b)
    (liftBraiding h₁ E b).monoidality (K.halfBraiding b).monoidality :=
  squaresMonoidal_pull (E.isEquivalence b) (K.halfBraiding b)

/-- The squares under the composite of two lifted half-braidings. -/
abbrev liftTensorBraidSquares (b b' : Z) :=
  tensorBraidSquares (liftBraidSquares h₁ E b) (liftBraidSquares h₁ E b')

/-- The naturality cells of a composite of lifted half-braidings lie over those of the
composite. -/
theorem squaresNatural_liftTensor (b b' : Z) : SquaresNatural (liftTensorBraidSquares h₁ E b b')
    (tensorFamilySquares (liftBraiding h₁ E b).squares (liftBraiding h₁ E b').squares)
    (tensorFamilySquares (K.halfBraiding b).squares (K.halfBraiding b').squares) :=
  SquaresNatural.tensor (E.isEquivalence b) (E.isEquivalence b') (squaresNatural_lift h₁ E b)
    (squaresNatural_lift h₁ E b')

/-- The monoidality cells of a composite of lifted half-braidings lie over those of the
composite. -/
theorem squaresMonoidal_liftTensor (b b' : Z) :
    SquaresMonoidal (liftTensorBraidSquares h₁ E b b')
      (tensorMonoidality MB.pentagonator (liftBraiding h₁ E b).monoidality
        (liftBraiding h₁ E b').monoidality)
      (tensorMonoidality MB'.pentagonator (K.halfBraiding b).monoidality
        (K.halfBraiding b').monoidality) :=
  SquaresMonoidal.tensor h₁ (E.isEquivalence b) (E.isEquivalence b')
    (squaresMonoidal_lift h₁ E b) (squaresMonoidal_lift h₁ E b')

/-- The cells over the lift of a 1-cell. -/
def liftCell {b b' : Z} (f : b ⟶ b') : CellOver MB.toTensorAssociator (liftBraiding h₁ E b).app
    (liftBraiding h₁ E b').app (E.liftMap f) :=
  pullCell (E.isEquivalence b) (liftBraidSquares h₁ E b) (liftBraidSquares h₁ E b') (E.square f)
    (K.cell f)

/-- The cells over the lift of a 1-cell lie over those of `K`. -/
theorem cellsOver_liftCell {b b' : Z} (f : b ⟶ b') :
    CellsOver (liftBraidSquares h₁ E b) (liftBraidSquares h₁ E b') (E.square f)
      (liftCell h₁ E f) (K.cell f) :=
  cellsOver_pullCell (E.isEquivalence b) _ _ (squaresNatural_lift h₁ E b)
    (squaresNatural_lift h₁ E b') (K.cell_natural f)

/-- The cells over a comparison of the lift. -/
def liftTensorCell (b b' : Z) : CellOver MB.toTensorAssociator
    (tensorFamily (liftBraiding h₁ E b).app (liftBraiding h₁ E b').app)
    (liftBraiding h₁ E (MZ.tensorObj b b')).app (liftχApp E b b') :=
  pullCell (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b'))
    (liftTensorBraidSquares h₁ E b b') (liftBraidSquares h₁ E (MZ.tensorObj b b'))
    (χSquareOver E b b') (K.tensorLift b b')

/-- The cells over a comparison of the lift lie over those of `K`. -/
theorem cellsOver_liftTensorCell (b b' : Z) :
    CellsOver (liftTensorBraidSquares h₁ E b b') (liftBraidSquares h₁ E (MZ.tensorObj b b'))
      (χSquareOver E b b') (liftTensorCell h₁ E b b') (K.tensorLift b b') :=
  cellsOver_pullCell (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b')) _ _
    (squaresNatural_liftTensor h₁ E b b') (squaresNatural_lift h₁ E _) (K.tensorLift_natural b b')

/-- The comparison of a lifted half-braiding with the braiding. -/
def liftU (b b' : Z) :
    (liftBraiding h₁ E b).app (E.obj b') ≫ liftχApp E b' b ≅
      liftχApp E b b' ≫ E.liftMap (Br.braiding.bApp b b') :=
  H.toPseudofunctor.reflect₂Iso (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b'))
    (H.toPseudofunctor.compOver (liftBraidSquares h₁ E b (E.app b')) (χSquareOver E b' b))
    (H.toPseudofunctor.compOver (χSquareOver E b b') (E.square (Br.braiding.bApp b b')))
    (K.u b b')

/-- The comparison lies over that of `K`. -/
theorem overCell_liftU (b b' : Z) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (liftBraidSquares h₁ E b (E.app b')) (χSquareOver E b' b))
      (H.toPseudofunctor.compOver (χSquareOver E b b') (E.square (Br.braiding.bApp b b')))
      (K.u b b').hom (liftU h₁ E b b').hom :=
  H.toPseudofunctor.overCell_reflect₂
    (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b')) _ _ _

/-- The comparisons of the lift form a modification. -/
theorem liftU_naturality {b b' d d' : Z} (f : b ⟶ d) (g : b' ⟶ d') :
    MB.tensorHom (E.liftMap f) (E.liftMap g) ◁ (liftU h₁ E d d').hom ≫
        (pasteNat (tensorComparisonNat (liftData E).χ.hom f g)
          (E.lift.mapSquare (Br.braiding.bNat f g))).hom =
      (pasteNat (crossSquare (liftBraiding h₁ E b).squares (liftCell h₁ E f) (E.liftMap g))
          (tensorComparisonNat (liftData E).χ.hom g f)).hom ≫
        (liftU h₁ E b b').hom ▷ E.liftMap (MZ.tensorHom g f) :=
  Pseudofunctor.OverCell.unique
    (isEquivalence_tensorEnd (E.isEquivalence b) (E.isEquivalence b'))
    (((overCell_liftU h₁ E d d').whiskerLeft _).comp
      (Pseudofunctor.OverCell.pasteNat (overCell_liftχNat E f g)
        (E.overCell_mapSquare (Br.braiding.bNat f g))))
    ((Pseudofunctor.OverCell.pasteNat
      (overCell_crossSquare (cellsOver_liftCell h₁ E f) (squaresNatural_lift h₁ E b)
        (E.isEquivalence b') (E.isEquivalence d') (E.square g))
      (overCell_liftχNat E g f)).comp ((overCell_liftU h₁ E b b').whiskerRight _))
    (K.u_naturality f g)

end FarTopology.Fusion.Transfer

end
