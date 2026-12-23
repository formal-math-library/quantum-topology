/-
The hexagon laws of a lifted central homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Transfer.LiftCentral

/-!
# The lifted comparisons respect the hexagonators

Both sides of either hexagon law of the lift lie over the sides of the law of `K`, so the laws
pass to the lift.

This is the library's module `CentreTransfer.LiftHexagons` in the namespace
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

/-- The lift of the monoidal homomorphism under `K`. -/
abbrev liftHomomorphism : MonoidalHomomorphism MZ MB :=
  MonoidalHomomorphism.ofData (liftData E) (liftData_hta1 E K.hta1 h₁)
    (liftData_hta2 E K.hta2 h₂)

variable (A B D : Z)

/-- The square under the source of the first hexagon law. -/
abbrev firstHexagonSourceOver :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (χSquareOver E A B) (H.toPseudofunctor.idOver (E.app D)))
    (H.toPseudofunctor.compOver (χSquareOver E (MZ.tensorObj A B) D)
      (H.toPseudofunctor.compOver (E.square (MZ.tensorHom (Br.braiding.bApp A B) (𝟙 D)))
        (H.toPseudofunctor.compOver (E.square (MZ.assocApp B A D))
          (E.square (MZ.tensorHom (𝟙 B) (Br.braiding.bApp A D))))))

/-- The square under the target of the first hexagon law. -/
abbrev firstHexagonTargetOver :=
  H.toPseudofunctor.compOver (H.ωSquareAt (E.app A) (E.app B) (E.app D))
    (H.toPseudofunctor.compOver
      (liftBraidSquares h₁ E A (H.tensorEnd (E.app B) (E.app D)))
      (H.toPseudofunctor.compOver (H.ωSquareAt (E.app B) (E.app D) (E.app A))
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver (E.app B)) (χSquareOver E D A))
          (χSquareOver E B (MZ.tensorObj D A)))))

/-- The first side of the first hexagon law lies over the same side. -/
theorem overCell_centralHexagonA :
    H.toPseudofunctor.OverCell (firstHexagonSourceOver E A B D)
      (firstHexagonTargetOver h₁ E A B D)
      (centralHexagonA Br K.toMonoidalHomomorphism K.halfBraiding K.u A B D).hom
      (centralHexagonA Br (liftHomomorphism h₁ h₂ E) (liftBraiding h₁ E) (liftU h₁ E)
        A B D).hom :=
  ((((E.overCell_mapComp₃ _ _ _).inv.comp
      ((E.overCell_map₂ _).comp (E.overCell_mapComp₃ _ _ _))).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
  ((overCell_liftω E A B D).whiskerRight _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((((overCell_liftU h₁ E A (MZ.tensorObj B D)).inv.whiskerRight _).whiskerLeft _).whiskerLeft
    _).comp <|
  (((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (((squaresNatural_lift h₁ E A _ _ (isEquivalence_tensorEnd (E.isEquivalence B)
    (E.isEquivalence D)) (χSquareOver E B D)).whiskerRight _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (((overCell_liftω E B D A).whiskerLeft _).whiskerLeft _)

/-- The second side of the first hexagon law lies over the same side. -/
theorem overCell_centralHexagonB :
    H.toPseudofunctor.OverCell (firstHexagonSourceOver E A B D)
      (firstHexagonTargetOver h₁ E A B D)
      (centralHexagonB Br K.toMonoidalHomomorphism K.halfBraiding K.u A B D).hom
      (centralHexagonB Br (liftHomomorphism h₁ h₂ E) (liftBraiding h₁ E) (liftU h₁ E)
        A B D).hom :=
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  ((((overCell_liftχNat E (Br.braiding.bApp A B) (𝟙 D)).inv.comp
      ((overCell_tensor (Pseudofunctor.OverCell.refl _) (E.overCell_mapId D)).whiskerRight
        _)).whiskerRight _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
  ((overCell_tensorNat (overCell_liftU h₁ E A B).inv
    (Pseudofunctor.OverCell.refl
      (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver (E.app D))
        (H.toPseudofunctor.idOver (E.app D))))).whiskerRight _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
  (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (((overCell_liftω E B A D).whiskerRight _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  (((((overCell_liftχNat E (𝟙 B) (Br.braiding.bApp A D)).inv.comp
      ((overCell_tensor (E.overCell_mapId B) (Pseudofunctor.OverCell.refl _)).whiskerRight
        _)).whiskerLeft _).whiskerLeft _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((((overCell_tensorNat (Pseudofunctor.OverCell.refl
      (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver (E.app B))
        (H.toPseudofunctor.idOver (E.app B))))
    (overCell_liftU h₁ E A D).inv).whiskerRight _).whiskerLeft _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
  ((squaresMonoidal_lift h₁ E A _ _ (E.isEquivalence B) (E.isEquivalence D)).inv.whiskerRight
    _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _

/-- The mate of an associativity cell of the lift lies over the mate. -/
theorem overCell_liftωStar (a b c : Z) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver (E.app a)) (χSquareOver E b c))
        (H.toPseudofunctor.compOver (χSquareOver E a (MZ.tensorObj b c))
          (E.square (MZ.assocInvApp a b c))))
      (H.toPseudofunctor.compOver (ωInvSquareAt (E.app a) (E.app b) (E.app c))
        (H.toPseudofunctor.compOver
          (H.tensorSquare (χSquareOver E a b) (H.toPseudofunctor.idOver (E.app c)))
          (χSquareOver E (MZ.tensorObj a b) c)))
      (TensorComparison.ωStar K.χ.hom K.ω a b c).hom
      (TensorComparison.ωStar (liftData E).χ.hom (liftData E).ω a b c).hom :=
  (Pseudofunctor.OverCell.leftUnitor_inv _).comp <|
  (overCell_assocCounit.inv.whiskerRight _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
  (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (((overCell_liftω E a b c).inv.whiskerRight _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  (((((E.overCell_mapComp _ _).inv.comp
      ((E.overCell_map₂ _).comp (E.overCell_mapId _))).whiskerLeft _).whiskerLeft _).whiskerLeft
        _).comp <|
  (((Pseudofunctor.OverCell.rightUnitor_hom _).whiskerLeft _).whiskerLeft _)

/-- The square under the source of the second hexagon law. -/
abbrev secondHexagonSourceOver :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (H.toPseudofunctor.idOver (E.app A)) (χSquareOver E B D))
    (H.toPseudofunctor.compOver (χSquareOver E A (MZ.tensorObj B D))
      (H.toPseudofunctor.compOver (E.square (MZ.tensorHom (𝟙 A) (Br.braiding.bApp B D)))
        (H.toPseudofunctor.compOver (E.square (MZ.assocInvApp A D B))
          (E.square (MZ.tensorHom (Br.braiding.bApp A D) (𝟙 B))))))

/-- The square under the target of the second hexagon law. -/
abbrev secondHexagonTargetOver :=
  H.toPseudofunctor.compOver (ωInvSquareAt (E.app A) (E.app B) (E.app D))
    (H.toPseudofunctor.compOver (liftTensorBraidSquares h₁ E A B (E.app D))
      (H.toPseudofunctor.compOver (ωInvSquareAt (E.app D) (E.app A) (E.app B))
        (H.toPseudofunctor.compOver
          (H.tensorSquare (χSquareOver E D A) (H.toPseudofunctor.idOver (E.app B)))
          (χSquareOver E (MZ.tensorObj D A) B))))

/-- The first side of the second hexagon law lies over the same side. -/
theorem overCell_centralHexagonC :
    H.toPseudofunctor.OverCell (secondHexagonSourceOver E A B D)
      (secondHexagonTargetOver h₁ E A B D)
      (centralHexagonC Br K.toMonoidalHomomorphism K.halfBraiding K.u K.tensorLift A B D).hom
      (centralHexagonC Br (liftHomomorphism h₁ h₂ E) (liftBraiding h₁ E) (liftU h₁ E)
        (liftTensorCell h₁ E) A B D).hom :=
  ((((E.overCell_mapComp₃ _ _ _).inv.comp
      ((E.overCell_map₂ _).comp (E.overCell_mapComp₃ _ _ _))).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
  ((overCell_liftωStar E A B D).whiskerRight _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((((overCell_liftU h₁ E (MZ.tensorObj A B) D).inv.whiskerRight _).whiskerLeft _).whiskerLeft
    _).comp <|
  (((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (((cellsOver_liftTensorCell h₁ E A B (E.app D) (E.isEquivalence D)).whiskerRight _).whiskerLeft
    _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (((overCell_liftωStar E D A B).whiskerLeft _).whiskerLeft _)

/-- The second side of the second hexagon law lies over the same side. -/
theorem overCell_centralHexagonD :
    H.toPseudofunctor.OverCell (secondHexagonSourceOver E A B D)
      (secondHexagonTargetOver h₁ E A B D)
      (centralHexagonD Br K.toMonoidalHomomorphism K.halfBraiding K.u A B D).hom
      (centralHexagonD Br (liftHomomorphism h₁ h₂ E) (liftBraiding h₁ E) (liftU h₁ E)
        A B D).hom :=
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  ((((overCell_liftχNat E (𝟙 A) (Br.braiding.bApp B D)).inv.comp
      ((overCell_tensor (E.overCell_mapId A) (Pseudofunctor.OverCell.refl _)).whiskerRight
        _)).whiskerRight _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
  ((overCell_tensorNat (Pseudofunctor.OverCell.refl
      (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver (E.app A))
        (H.toPseudofunctor.idOver (E.app A))))
    (overCell_liftU h₁ E B D).inv).whiskerRight _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
  (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (((overCell_liftωStar E A D B).whiskerRight _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  (((((overCell_liftχNat E (Br.braiding.bApp A D) (𝟙 B)).inv.comp
      ((overCell_tensor (Pseudofunctor.OverCell.refl _) (E.overCell_mapId B)).whiskerRight
        _)).whiskerLeft _).whiskerLeft _).whiskerLeft _).comp <|
  (((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((((overCell_tensorNat (overCell_liftU h₁ E A D).inv
      (Pseudofunctor.OverCell.refl
        (H.toPseudofunctor.compOver (H.toPseudofunctor.idOver (E.app B))
          (H.toPseudofunctor.idOver (E.app B))))).whiskerRight _).whiskerLeft _).whiskerLeft
    _).comp <|
  (((Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _).whiskerLeft _).comp <|
  ((Pseudofunctor.OverCell.associator_inv _ _ _).whiskerLeft _).comp <|
  (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
  ((overCell_hexagonCell (E.app D)).inv.whiskerRight _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
  (Pseudofunctor.OverCell.associator_hom _ _ _).whiskerLeft _

/-- The lifted comparisons respect the first hexagonators. -/
theorem respectsFirstHexagon_lift :
    RespectsFirstHexagon Br (liftHomomorphism h₁ h₂ E) (liftBraiding h₁ E) (liftU h₁ E) :=
  fun A B D => Pseudofunctor.OverCell.unique (isEquivalence_assocEnd E A B D)
    (overCell_centralHexagonA h₁ h₂ E A B D) (overCell_centralHexagonB h₁ h₂ E A B D)
    (K.hexagon₁ A B D)

/-- The lifted comparisons respect the second hexagonators. -/
theorem respectsSecondHexagon_lift :
    RespectsSecondHexagon Br (liftHomomorphism h₁ h₂ E) (liftBraiding h₁ E) (liftU h₁ E)
      (liftTensorCell h₁ E) :=
  fun A B D => Pseudofunctor.OverCell.unique
    (isEquivalence_tensorEnd (E.isEquivalence A)
      (isEquivalence_tensorEnd (E.isEquivalence B) (E.isEquivalence D)))
    (overCell_centralHexagonC h₁ h₂ E A B D) (overCell_centralHexagonD h₁ h₂ E A B D)
    (K.hexagon₂ A B D)

end FarTopology.Fusion.Transfer

end
