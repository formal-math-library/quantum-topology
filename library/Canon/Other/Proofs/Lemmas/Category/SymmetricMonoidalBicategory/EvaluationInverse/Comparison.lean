import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Pseudofunctor
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism

/-!
# The comparison cells of the inverse of evaluation

The comparisons of the inverse pseudofunctor with tensor products and the unit are sentences over
identities, and their 2-cells lie over the corresponding cells of the identity homomorphism.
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

section Lifts

variable {x y : P.Free} {a : M} {E : I.evalObj x.word ⟶ a} {E₀ : a ⟶ I.evalObj x.word}
  (i : WeakInverse E E₀) {E' : I.evalObj y.word ⟶ a} {E₀' : a ⟶ I.evalObj y.word}
  (j : WeakInverse E' E₀')

/-- Two words over one object are equivalent, over its identity. -/
noncomputable def liftIdentity : x ≌ y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := liftHom hI j E (𝟙 a)) (g := liftHom hI i E' (𝟙 a))
    (liftIso hI i (idOver E)
      (pasteOver (liftSquare hI j E (𝟙 a)) (liftSquare hI i E' (𝟙 a))) (λ_ (𝟙 a)).symm)
    (liftIso hI j (pasteOver (liftSquare hI i E' (𝟙 a)) (liftSquare hI j E (𝟙 a)))
      (idOver E') (λ_ (𝟙 a)))

/-- The square of the equivalence over an identity. -/
noncomputable def liftIdentitySquare :
    BicatSquare (I.evalHom (liftIdentity hI i j).hom) (𝟙 a) E E' :=
  liftSquare hI j E (𝟙 a)

end Lifts

/-- The inverse of the tensor product of two chosen 1-morphisms. -/
noncomputable abbrev tensorBaseInverse (a b : M) :
    WeakInverse (tensorBase (liftBase hI a) (liftBase hI b))
      (tensorHom (liftEquivalence hI a).inv (liftEquivalence hI b).inv) :=
  (liftBaseInverse hI a).tensor (liftBaseInverse hI b)

/-- The comparison of tensor products. -/
noncomputable abbrev inverseTensorComparison (a b : M) :
    tensorObj (liftObj hI a) (liftObj hI b) ≌ liftObj hI (tensorObj a b) :=
  liftIdentity hI (tensorBaseInverse hI a b) (liftBaseInverse hI (tensorObj a b))

/-- The square of the comparison of tensor products. -/
noncomputable abbrev comparisonSquare (a b : M) :
    BicatSquare (I.evalHom (inverseTensorComparison hI a b).hom) (𝟙 (tensorObj a b))
      (tensorBase (liftBase hI a) (liftBase hI b)) (liftBase hI (tensorObj a b)) :=
  liftIdentitySquare hI (tensorBaseInverse hI a b) (liftBaseInverse hI (tensorObj a b))

/-- The comparison of units. -/
noncomputable abbrev inverseUnitComparison : (unit : P.Free) ≌ liftObj hI (unit : M) :=
  liftIdentity hI (E := unitBase I) (WeakInverse.id (unit : M))
    (liftBaseInverse hI (unit : M))

/-- The square of the comparison of units. -/
noncomputable abbrev unitComparisonOver :
    BicatSquare (I.evalHom (inverseUnitComparison hI).hom) (𝟙 (unit : M)) (unitBase I)
      (liftBase hI (unit : M)) :=
  liftIdentitySquare hI (E := unitBase I) (WeakInverse.id (unit : M))
    (liftBaseInverse hI (unit : M))

/-- The square of a comparison followed by the identity in the first factor. -/
noncomputable abbrev comparisonTensorRight (a b c : M) :=
  tensorOver (comparisonSquare hI a b) (idOver (liftBase hI c))

/-- The square of a comparison preceded by the identity in the second factor. -/
noncomputable abbrev comparisonTensorLeft (a b c : M) :=
  tensorOver (idOver (liftBase hI a)) (comparisonSquare hI b c)

/-- The squares of the comparisons of tensor products. -/
noncomputable abbrev inverseTensorComparisonNat {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare (inverseTensorComparison hI a b).hom (inverseTensorComparison hI a' b').hom
      (tensorHom (inverseMap hI f) (inverseMap hI g)) (inverseMap hI (tensorHom f g)) :=
  liftIso hI (liftBaseInverse hI (tensorObj a' b'))
    (pasteOver (tensorOver (inverseSquare hI f) (inverseSquare hI g)) (comparisonSquare hI a' b'))
    (pasteOver (comparisonSquare hI a b) (inverseSquare hI (tensorHom f g)))
    ((idData M).tensorComparisonNat f g)

/-- The cell `ω` of the inverse. -/
noncomputable abbrev inverseAssociativityCell (a b c : M) :
    (associator (liftObj hI a) (liftObj hI b) (liftObj hI c)).hom ≫
        tensorHom (𝟙 (liftObj hI a)) (inverseTensorComparison hI b c).hom ≫
          (inverseTensorComparison hI a (tensorObj b c)).hom ≅
      tensorHom (inverseTensorComparison hI a b).hom (𝟙 (liftObj hI c)) ≫
        (inverseTensorComparison hI (tensorObj a b) c).hom ≫
          inverseMap hI (associator a b c).hom :=
  liftIso hI (liftBaseInverse hI (tensorObj a (tensorObj b c)))
    (pasteOver (associatorOver (liftBase hI a) (liftBase hI b) (liftBase hI c))
      (pasteOver (comparisonTensorLeft hI a b c) (comparisonSquare hI a (tensorObj b c))))
    (pasteOver (comparisonTensorRight hI a b c)
      (pasteOver (comparisonSquare hI (tensorObj a b) c)
        (inverseSquare hI (associator a b c).hom)))
    ((idData M).associativityCell a b c)

/-- The cell `γ` of the inverse. -/
noncomputable abbrev inverseLeftUnitCell (a : M) :
    tensorHom (inverseUnitComparison hI).hom (𝟙 (liftObj hI a)) ≫
        (inverseTensorComparison hI unit a).hom ≫ inverseMap hI (leftUnitor a).hom ≅
      (leftUnitor (liftObj hI a)).hom :=
  liftIso hI (liftBaseInverse hI a)
    (pasteOver (tensorOver (unitComparisonOver hI) (idOver (liftBase hI a)))
      (pasteOver (comparisonSquare hI unit a) (inverseSquare hI (leftUnitor a).hom)))
    (leftUnitorOver (liftBase hI a))
    ((idData M).leftUnitCell a)

/-- The cell `δ` of the inverse. -/
noncomputable abbrev inverseRightUnitCell (a : M) :
    inverseMap hI (rightUnitor a).hom ≅
      (rightUnitor (liftObj hI a)).hom ≫
        tensorHom (𝟙 (liftObj hI a)) (inverseUnitComparison hI).hom ≫
          (inverseTensorComparison hI a unit).hom :=
  liftIso hI (liftBaseInverse hI (tensorObj a unit))
    (inverseSquare hI (rightUnitor a).hom)
    (pasteOver (rightUnitorOver (liftBase hI a))
      (pasteOver (tensorOver (idOver (liftBase hI a)) (unitComparisonOver hI))
        (comparisonSquare hI a unit)))
    ((idData M).rightUnitCell a)

/-- The cell `u` of the inverse. -/
noncomputable abbrev inverseBraidingCell (a b : M) :
    (inverseTensorComparison hI a b).hom ≫ inverseMap hI (braiding a b) ≅
      braiding (liftObj hI a) (liftObj hI b) ≫ (inverseTensorComparison hI b a).hom :=
  liftIso hI (liftBaseInverse hI (tensorObj b a))
    (pasteOver (comparisonSquare hI a b) (inverseSquare hI (braiding a b)))
    (pasteOver (braidingOver (liftBase hI a) (liftBase hI b)) (comparisonSquare hI b a))
    ((idData M).braidingCell a b)

end SymmetricMonoidalPresentation.Free

end Canon
