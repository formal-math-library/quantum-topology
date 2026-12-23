import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Comparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Squares

/-!
# The inverse of evaluation as homomorphism data

Each law of the inverse holds because its two sides lie over the two sides of the law of the
identity homomorphism.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData SymmetricMonoidalHomomorphism

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I))

include hI

/-- The comparison squares are natural in 2-morphisms. -/
theorem inverseTensorComparisonNat_natural {a a' b b' : M} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    (η : f ⟶ f₁) (θ : g ⟶ g₁) :
    tensorHom₂ (inverseMap₂ hI η) (inverseMap₂ hI θ) ▷ (inverseTensorComparison hI a' b').hom ≫
        (inverseTensorComparisonNat hI f₁ g₁).hom =
      (inverseTensorComparisonNat hI f g).hom ≫
        (inverseTensorComparison hI a b).hom ◁ inverseMap₂ hI (tensorHom₂ η θ) :=
  LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a' b'))
    ((((liesOver_inverseMap₂ hI η).tensor (liesOver_inverseMap₂ hI θ)).whiskerRight
      (comparisonSquare hI a' b')).comp (liesOver_liftIso_hom hI _ _ _ _))
    ((liesOver_liftIso_hom hI _ _ _ _).comp
      ((liesOver_inverseMap₂ hI (tensorHom₂ η θ)).whiskerLeft (comparisonSquare hI a b)))
    ((idData M).tensorComparisonNat_natural η θ)

/-- The comparison squares respect identities. -/
theorem inverseTensorComparisonNat_id (a b : M) :
    inverseTensorComparisonNat hI (𝟙 a) (𝟙 b) ≪≫
        whiskerLeftIso _ ((inversePseudofunctor hI).map₂Iso (tensorId a b) ≪≫
          inverseMapId hI (tensorObj a b)) =
      whiskerRightIso (tensorIso (inverseMapId hI a) (inverseMapId hI b) ≪≫
          tensorId (liftObj hI a) (liftObj hI b)) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  Iso.ext (LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a b))
    ((liesOver_liftIso_hom hI _ _ _ _).comp
      (((liesOver_inverseMap₂ hI (tensorId a b).hom).comp
        (liesOver_liftIso_hom hI _ _ _ _)).whiskerLeft (comparisonSquare hI a b)))
    (((((liesOver_liftIso_hom hI _ _ _ _).tensor (liesOver_liftIso_hom hI _ _ _ _)).comp
        (liesOver_tensorId _ _)).whiskerRight (comparisonSquare hI a b)).comp
      ((liesOver_idComp _).comp (LiesOver.inv (p := ρ_ _) (q := ρ_ _) (liesOver_compId _))))
    (congrArg Iso.hom ((idData M).tensorComparisonNat_id a b)))

/-- The comparison squares respect composites. -/
theorem inverseTensorComparisonNat_comp {a a' a'' b b' b'' : M} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    whiskerRightIso (tensorComp (inverseMap hI f) (inverseMap hI g) (inverseMap hI f')
          (inverseMap hI g') ≪≫
          tensorIso (inverseMapComp hI f f').symm (inverseMapComp hI g g').symm) _ ≪≫
        inverseTensorComparisonNat hI (f ≫ f') (g ≫ g') =
      BicatSquare.comp (inverseTensorComparisonNat hI f g)
          (inverseTensorComparisonNat hI f' g') ≪≫
        whiskerLeftIso _ ((inverseMapComp hI _ _).symm ≪≫
          (inversePseudofunctor hI).map₂Iso (tensorComp f g f' g')) :=
  Iso.ext (LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a'' b''))
    ((((liesOver_tensorComp (inverseSquare hI f) (inverseSquare hI g) (inverseSquare hI f')
        (inverseSquare hI g')).comp
      ((liesOver_inverseMapComp_inv hI f f').tensor
        (liesOver_inverseMapComp_inv hI g g'))).whiskerRight
        (comparisonSquare hI a'' b'')).comp (liesOver_liftIso_hom hI _ _ _ _))
    ((LiesOver.compSquare (liesOver_liftIso_hom hI _ _ _ _)
      (liesOver_liftIso_hom hI _ _ _ _)).comp
      (((liesOver_inverseMapComp_inv hI (tensorHom f g) (tensorHom f' g')).comp
        (liesOver_inverseMap₂ hI (tensorComp f g f' g').hom)).whiskerLeft
          (comparisonSquare hI a b)))
    (congrArg Iso.hom ((idData M).tensorComparisonNat_comp f f' g g')))

/-- The cell `ω` of the inverse is a modification. -/
theorem inverseAssociativityCell_natural {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat (inverseMap hI f) (inverseMap hI g) (inverseMap hI h))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (inverseMap hI f))
            (inverseTensorComparisonNat hI g h))
          (inverseTensorComparisonNat hI f (tensorHom g h))))
      (BicatSquare.paste
        (BicatSquare.tensor (inverseTensorComparisonNat hI f g)
          (BicatSquare.id (inverseMap hI h)))
        (BicatSquare.paste (inverseTensorComparisonNat hI (tensorHom f g) h)
          (BicatSquare.mapPseudofunctor (inversePseudofunctor hI) (associatorNat f g h))))
      (inverseAssociativityCell hI a b c) (inverseAssociativityCell hI a' b' c') :=
  LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a' (tensorObj b' c')))
    (((liesOver_liftIso_hom hI _ _ _ _).whiskerLeft
        (tensorOver (tensorOver (inverseSquare hI f) (inverseSquare hI g))
          (inverseSquare hI h))).comp
      (LiesOver.pasteSquare (LiesOver.tensorSquare (liesOver_liftIso_hom hI _ _ _ _)
          (LiesOver.idSquare (inverseSquare hI h)))
        (LiesOver.pasteSquare (liesOver_liftIso_hom hI _ _ _ _) (liesOver_mapSquare hI _))))
    ((LiesOver.pasteSquare
        (liesOver_associatorNat (inverseSquare hI f) (inverseSquare hI g) (inverseSquare hI h))
        (LiesOver.pasteSquare ((LiesOver.idSquare (inverseSquare hI f)).tensorSquare
          (liesOver_liftIso_hom hI _ _ _ _)) (liesOver_liftIso_hom hI _ _ _ _))).comp
      ((liesOver_liftIso_hom hI _ _ _ _).whiskerRight
        (inverseSquare hI (tensorHom f (tensorHom g h)))))
    ((idData M).associativityCell_natural f g h)

/-- The cell `u` of the inverse is a modification. -/
theorem inverseBraidingCell_natural {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (inverseTensorComparisonNat hI f g)
        (BicatSquare.mapPseudofunctor (inversePseudofunctor hI) (braidingNat f g)))
      (BicatSquare.paste (braidingNat (inverseMap hI f) (inverseMap hI g))
        (inverseTensorComparisonNat hI g f))
      (inverseBraidingCell hI a b) (inverseBraidingCell hI a' b') :=
  LiesOver.eq_of hI (liftBaseInverse hI (tensorObj b' a'))
    (((liesOver_liftIso_hom hI _ _ _ _).whiskerLeft
        (tensorOver (inverseSquare hI f) (inverseSquare hI g))).comp
      (LiesOver.pasteSquare (liesOver_braidingNat (inverseSquare hI f) (inverseSquare hI g))
        (liesOver_liftIso_hom hI _ _ _ _)))
    ((LiesOver.pasteSquare (liesOver_liftIso_hom hI _ _ _ _) (liesOver_mapSquare hI _)).comp
      ((liesOver_liftIso_hom hI _ _ _ _).whiskerRight (inverseSquare hI (tensorHom g f))))
    ((idData M).braidingCell_natural f g)

/-- The square of the unit comparison lies over the square of the identity homomorphism. -/
theorem liesOver_unitorSquare :
    LiesOver (pasteOver (idOver (unitBase I)) (unitComparisonOver hI))
      (pasteOver (unitComparisonOver hI) (inverseSquare hI (𝟙 (unit : M))))
      (unitorSquare (inversePseudofunctor hI) (inverseUnitComparison hI).hom).hom
      (unitorSquare (Pseudofunctor.id M) (𝟙 (unit : M))).hom :=
  (liesOver_idComp _).comp
    ((LiesOver.inv (p := ρ_ _) (q := ρ_ _) (liesOver_compId _)).comp
      ((liesOver_liftIso_inv hI (liftBaseInverse hI (unit : M)) (inverseSquare hI (𝟙 (unit : M)))
        (idOver (liftBase hI (unit : M))) (Iso.refl (𝟙 (unit : M)))).whiskerLeft
          (unitComparisonOver hI)))

/-- The cell `γ` of the inverse is a modification. -/
theorem inverseLeftUnitCell_natural {a a' : M} (f : a ⟶ a') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (unitorSquare (inversePseudofunctor hI) (inverseUnitComparison hI).hom)
          (BicatSquare.id (inverseMap hI f)))
        (BicatSquare.paste (inverseTensorComparisonNat hI (𝟙 unit) f)
          (BicatSquare.mapPseudofunctor (inversePseudofunctor hI) (leftUnitorNat f))))
      (leftUnitorNat (inverseMap hI f)) (inverseLeftUnitCell hI a) (inverseLeftUnitCell hI a') :=
  LiesOver.eq_of hI (liftBaseInverse hI a')
    (((liesOver_liftIso_hom hI _ _ _ _).whiskerLeft
        (tensorOver (idOver (unitBase I)) (inverseSquare hI f))).comp
      (liesOver_leftUnitorNat (inverseSquare hI f)))
    ((LiesOver.pasteSquare ((liesOver_unitorSquare hI).tensorSquare
        (LiesOver.idSquare (inverseSquare hI f)))
        (LiesOver.pasteSquare (liesOver_liftIso_hom hI _ _ _ _) (liesOver_mapSquare hI _))).comp
      ((liesOver_liftIso_hom hI _ _ _ _).whiskerRight (inverseSquare hI f)))
    ((idData M).leftUnitCell_natural f)

/-- The cell `δ` of the inverse is a modification. -/
theorem inverseRightUnitCell_natural {a a' : M} (f : a ⟶ a') :
    BicatSquare.IsCompatible
      (BicatSquare.mapPseudofunctor (inversePseudofunctor hI) (rightUnitorNat f))
      (BicatSquare.paste (rightUnitorNat (inverseMap hI f))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (inverseMap hI f))
            (unitorSquare (inversePseudofunctor hI) (inverseUnitComparison hI).hom))
          (inverseTensorComparisonNat hI f (𝟙 unit))))
      (inverseRightUnitCell hI a) (inverseRightUnitCell hI a') :=
  LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a' unit))
    (((liesOver_liftIso_hom hI _ _ _ _).whiskerLeft (inverseSquare hI f)).comp
      (LiesOver.pasteSquare (liesOver_rightUnitorNat (inverseSquare hI f))
        (LiesOver.pasteSquare ((LiesOver.idSquare (inverseSquare hI f)).tensorSquare
          (liesOver_unitorSquare hI)) (liesOver_liftIso_hom hI _ _ _ _))))
    ((liesOver_mapSquare hI _).comp
      ((liesOver_liftIso_hom hI _ _ _ _).whiskerRight
        (inverseSquare hI (tensorHom f (𝟙 (unit : M))))))
    ((idData M).rightUnitCell_natural f)

/-- The inverse of evaluation, as homomorphism data. -/
noncomputable abbrev inverseData : SymmetricMonoidalHomomorphismData M P.Free where
  toPseudofunctor := inversePseudofunctor hI
  tensorComparison := inverseTensorComparison hI
  tensorComparisonNat := inverseTensorComparisonNat hI
  unitComparison := inverseUnitComparison hI
  associativityCell := inverseAssociativityCell hI
  leftUnitCell := inverseLeftUnitCell hI
  rightUnitCell := inverseRightUnitCell hI
  braidingCell := inverseBraidingCell hI
  tensorComparisonNat_natural := inverseTensorComparisonNat_natural hI
  tensorComparisonNat_id := inverseTensorComparisonNat_id hI
  tensorComparisonNat_comp := inverseTensorComparisonNat_comp hI
  associativityCell_natural := inverseAssociativityCell_natural hI
  leftUnitCell_natural := inverseLeftUnitCell_natural hI
  rightUnitCell_natural := inverseRightUnitCell_natural hI
  braidingCell_natural := inverseBraidingCell_natural hI

end SymmetricMonoidalPresentation.Free

end Canon
