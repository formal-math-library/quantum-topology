import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Data

/-!
# The inverse homomorphism of evaluation in a model

When evaluation in a model of `P` is a biequivalence, the inverse pseudofunctor is a symmetric
monoidal homomorphism: both sides of each equation lie over the two sides of the equation of the
identity homomorphism, along the same squares.

## Main definitions

* `SymmetricMonoidalPresentation.Free.inverseHomomorphism`: the inverse homomorphism.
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

/-- The cell `ω` of the inverse lies over that of the identity. -/
theorem liesOver_inverseAssociativityCell_hom (a b c : M) :
    LiesOver (pasteOver (associatorOver (liftBase hI a) (liftBase hI b) (liftBase hI c))
        (pasteOver (comparisonTensorLeft hI a b c) (comparisonSquare hI a (tensorObj b c))))
      (pasteOver (comparisonTensorRight hI a b c)
        (pasteOver (comparisonSquare hI (tensorObj a b) c)
          (inverseSquare hI (associator a b c).hom)))
      (inverseAssociativityCell hI a b c).hom (idAssociativityCell a b c).hom :=
  liesOver_liftIso_hom hI (liftBaseInverse hI (tensorObj a (tensorObj b c))) _ _ _

/-- The cell `γ` of the inverse lies over that of the identity. -/
theorem liesOver_inverseLeftUnitCell_hom (a : M) :
    LiesOver (pasteOver (tensorOver (unitComparisonOver hI) (idOver (liftBase hI a)))
        (pasteOver (comparisonSquare hI unit a) (inverseSquare hI (leftUnitor a).hom)))
      (leftUnitorOver (liftBase hI a))
      (inverseLeftUnitCell hI a).hom (idLeftUnitCell a).hom :=
  liesOver_liftIso_hom hI (liftBaseInverse hI (a)) _ _ _

/-- The cell `δ` of the inverse lies over that of the identity. -/
theorem liesOver_inverseRightUnitCell_hom (a : M) :
    LiesOver (inverseSquare hI (rightUnitor a).hom)
      (pasteOver (rightUnitorOver (liftBase hI a))
        (pasteOver (tensorOver (idOver (liftBase hI a)) (unitComparisonOver hI))
          (comparisonSquare hI a unit)))
      (inverseRightUnitCell hI a).hom (idRightUnitCell a).hom :=
  liesOver_liftIso_hom hI (liftBaseInverse hI (tensorObj a unit)) _ _ _

/-- The cell `u` of the inverse lies over that of the identity. -/
theorem liesOver_inverseBraidingCell_hom (a b : M) :
    LiesOver (pasteOver (comparisonSquare hI a b) (inverseSquare hI (braiding a b)))
      (pasteOver (braidingOver (liftBase hI a) (liftBase hI b)) (comparisonSquare hI b a))
      (inverseBraidingCell hI a b).hom (λ_ (braiding a b) ≪≫ (ρ_ _).symm).hom :=
  liesOver_liftIso_hom hI (liftBaseInverse hI (tensorObj b a)) _ _ _

/-- A comparison square of the inverse lies over that of the identity. -/
theorem liesOver_inverseTensorComparisonNat_hom {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    LiesOver
      (pasteOver (tensorOver (inverseSquare hI f) (inverseSquare hI g))
        (comparisonSquare hI a' b'))
      (pasteOver (comparisonSquare hI a b) (inverseSquare hI (tensorHom f g)))
      (inverseTensorComparisonNat hI f g).hom (BicatSquare.id (tensorHom f g)).hom :=
  liesOver_liftIso_hom hI (liftBaseInverse hI (tensorObj a' b')) _ _ _

/-- The inverse of the comparison at an identity lies over an identity. -/
theorem liesOver_inverseMapId_inv (a : M) :
    LiesOver (idOver (liftBase hI a)) (inverseSquare hI (𝟙 a)) (inverseMapId hI a).inv
      (Iso.refl (𝟙 a)).inv :=
  liesOver_liftIso_inv hI (liftBaseInverse hI a) _ _ _

/-- The comparison at an identity lies over an identity. -/
theorem liesOver_inverseMapId_hom (a : M) :
    LiesOver (inverseSquare hI (𝟙 a)) (idOver (liftBase hI a)) (inverseMapId hI a).hom
      (Iso.refl (𝟙 a)).hom :=
  liesOver_liftIso_hom hI (liftBaseInverse hI a) _ _ _

/-- The comparison at a composite lies over an identity. -/
theorem liesOver_inverseMapComp_hom {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    LiesOver (inverseSquare hI (f ≫ g)) (pasteOver (inverseSquare hI f) (inverseSquare hI g))
      (inverseMapComp hI f g).hom (Iso.refl (f ≫ g)).hom :=
  liesOver_liftIso_hom hI (liftBaseInverse hI c) _ _ _

omit hI in
/-- The inverse of the composition cell of the tensor product lies over that of `M`. -/
theorem liesOver_tensorMapComp_inv {x y x₁ y₁ x₂ y₂ : P.Free} {x' y' x₁' y₁' x₂' y₂' : M}
    {A : I.evalObj x.word ⟶ x'} {B : I.evalObj y.word ⟶ y'} {A₁ : I.evalObj x₁.word ⟶ x₁'}
    {B₁ : I.evalObj y₁.word ⟶ y₁'} {D : I.evalObj x₂.word ⟶ x₂'} {D' : I.evalObj y₂.word ⟶ y₂'}
    {f : x ⟶ x₁} {f' : x' ⟶ x₁'} {g : y ⟶ y₁} {g' : y' ⟶ y₁'}
    {k : x₁ ⟶ x₂} {k' : x₁' ⟶ x₂'} {l : y₁ ⟶ y₂} {l' : y₁' ⟶ y₂'}
    (sf : BicatSquare (I.evalHom f) f' A A₁) (sg : BicatSquare (I.evalHom g) g' B B₁)
    (sk : BicatSquare (I.evalHom k) k' A₁ D) (sl : BicatSquare (I.evalHom l) l' B₁ D') :
    LiesOver (pasteOver (tensorOver sf sg) (tensorOver sk sl))
      (tensorOver (pasteOver sf sk) (pasteOver sg sl))
      (SymmetricMonoidalBicategoryData.tensor.mapComp (f ×ₘ g) (k ×ₘ l)).inv
      (SymmetricMonoidalBicategoryData.tensor.mapComp (f' ×ₘ g') (k' ×ₘ l')).inv :=
  liesOver_tensorComp sf sg sk sl

omit hI in
/-- The composition cell of the tensor product lies over that of `M`. -/
theorem liesOver_tensorMapComp_hom {x y x₁ y₁ x₂ y₂ : P.Free} {x' y' x₁' y₁' x₂' y₂' : M}
    {A : I.evalObj x.word ⟶ x'} {B : I.evalObj y.word ⟶ y'} {A₁ : I.evalObj x₁.word ⟶ x₁'}
    {B₁ : I.evalObj y₁.word ⟶ y₁'} {D : I.evalObj x₂.word ⟶ x₂'} {D' : I.evalObj y₂.word ⟶ y₂'}
    {f : x ⟶ x₁} {f' : x' ⟶ x₁'} {g : y ⟶ y₁} {g' : y' ⟶ y₁'}
    {k : x₁ ⟶ x₂} {k' : x₁' ⟶ x₂'} {l : y₁ ⟶ y₂} {l' : y₁' ⟶ y₂'}
    (sf : BicatSquare (I.evalHom f) f' A A₁) (sg : BicatSquare (I.evalHom g) g' B B₁)
    (sk : BicatSquare (I.evalHom k) k' A₁ D) (sl : BicatSquare (I.evalHom l) l' B₁ D') :
    LiesOver (tensorOver (pasteOver sf sk) (pasteOver sg sl))
      (pasteOver (tensorOver sf sg) (tensorOver sk sl))
      (SymmetricMonoidalBicategoryData.tensor.mapComp (f ×ₘ g) (k ×ₘ l)).hom
      (SymmetricMonoidalBicategoryData.tensor.mapComp (f' ×ₘ g') (k' ×ₘ l')).hom :=
  LiesOver.inv (p := tensorComp f g k l) (q := tensorComp f' g' k' l')
    (liesOver_tensorComp sf sg sk sl)

set_option maxHeartbeats 1600000 in
-- Each cell of ten pastings is matched with the cell under it.
include hI in
/-- The inverse satisfies the five equations of a symmetric monoidal homomorphism. -/
theorem inverseData_equations :
    (∀ a b c d, (inverseData hI).HTA1 a b c d) ∧ (∀ a b, (inverseData hI).HTA2 a b) ∧
      (∀ a b c, (inverseData hI).BHA1 a b c) ∧ (∀ a b c, (inverseData hI).BHA2 a b c) ∧
        ∀ a b, (inverseData hI).SHA1 a b := by
  refine ⟨fun a b c d => ?_, fun a b => ?_, fun a b c => ?_, fun a b c => ?_, fun a b => ?_⟩
  on_goal 5 =>
    dsimp only [SymmetricMonoidalHomomorphismData.SHA1]
    apply LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a b)) (s := comparisonSquare hI a b)
      (t := pasteOver (braidingOver (liftBase hI a) (liftBase hI b))
        (pasteOver (braidingOver (liftBase hI b) (liftBase hI a)) (comparisonSquare hI a b)))
  on_goal 4 =>
    dsimp only [SymmetricMonoidalHomomorphismData.BHA2,
      SymmetricMonoidalHomomorphismData.associativityCellInv,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃]
    apply LiesOver.eq_of hI (liftBaseInverse hI (tensorObj (tensorObj c a) b))
      (s := pasteOver (associatorInvOver (liftBase hI a) (liftBase hI b) (liftBase hI c))
        (pasteOver (braidingOver (tensorBase (liftBase hI a) (liftBase hI b)) (liftBase hI c))
          (pasteOver (associatorInvOver (liftBase hI c) (liftBase hI a) (liftBase hI b))
            (pasteOver (comparisonTensorRight hI c a b) (comparisonSquare hI (tensorObj c a) b)))))
      (t := pasteOver (comparisonTensorLeft hI a b c)
        (pasteOver (comparisonSquare hI a (tensorObj b c))
          (pasteOver (inverseSquare hI (associator a b c).inv)
            (pasteOver (inverseSquare hI (braiding (tensorObj a b) c))
              (inverseSquare hI (associator c a b).inv)))))
  on_goal 3 =>
    dsimp only [SymmetricMonoidalHomomorphismData.BHA1,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃]
    apply LiesOver.eq_of hI (liftBaseInverse hI (tensorObj b (tensorObj c a)))
      (s := pasteOver (associatorOver (liftBase hI a) (liftBase hI b) (liftBase hI c))
        (pasteOver (braidingOver (liftBase hI a) (tensorBase (liftBase hI b) (liftBase hI c)))
          (pasteOver (associatorOver (liftBase hI b) (liftBase hI c) (liftBase hI a))
            (pasteOver (comparisonTensorLeft hI b c a) (comparisonSquare hI b (tensorObj c a))))))
      (t := pasteOver (comparisonTensorRight hI a b c)
        (pasteOver (comparisonSquare hI (tensorObj a b) c)
          (pasteOver (inverseSquare hI (associator a b c).hom)
            (pasteOver (inverseSquare hI (braiding a (tensorObj b c)))
              (inverseSquare hI (associator b c a).hom)))))
  on_goal 2 =>
    dsimp only [SymmetricMonoidalHomomorphismData.HTA2,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃]
    apply LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a b))
      (s := pasteOver (tensorOver (rightUnitorOver (liftBase hI a)) (idOver (liftBase hI b)))
        (pasteOver (associatorOver (liftBase hI a) (unitBase I) (liftBase hI b))
          (pasteOver (tensorOver (idOver (liftBase hI a)) (leftUnitorOver (liftBase hI b)))
            (comparisonSquare hI a b))))
      (t := comparisonSquare hI a b)
  on_goal 1 =>
    dsimp only [SymmetricMonoidalHomomorphismData.HTA1,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃]
    apply LiesOver.eq_of hI (liftBaseInverse hI (tensorObj a (tensorObj b (tensorObj c d))))
      (s := pasteOver
        (tensorOver (associatorOver (liftBase hI a) (liftBase hI b) (liftBase hI c))
          (idOver (liftBase hI d)))
        (pasteOver (associatorOver (liftBase hI a) (tensorBase (liftBase hI b) (liftBase hI c))
            (liftBase hI d))
          (pasteOver (tensorOver (idOver (liftBase hI a))
              (associatorOver (liftBase hI b) (liftBase hI c) (liftBase hI d)))
            (pasteOver (tensorOver (idOver (liftBase hI a)) (comparisonTensorLeft hI b c d))
              (pasteOver (comparisonTensorLeft hI a b (tensorObj c d))
                (comparisonSquare hI a (tensorObj b (tensorObj c d))))))))
      (t := pasteOver (tensorOver (comparisonTensorRight hI a b c) (idOver (liftBase hI d)))
        (pasteOver (comparisonTensorRight hI (tensorObj a b) c d)
          (pasteOver (comparisonSquare hI (tensorObj (tensorObj a b) c) d)
            (pasteOver (inverseSquare hI (associator (tensorObj a b) c d).hom)
              (inverseSquare hI (associator a b (tensorObj c d)).hom)))))
  all_goals try
    dsimp only [bicategoricalComp, bicategoricalIsoComp, BicategoricalCoherence.iso]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv]
    repeat first
      | with_reducible apply LiesOver.comp
      | with_reducible apply LiesOver.whiskerLeft
      | with_reducible apply LiesOver.whiskerRight
      | with_reducible apply LiesOver.inv
      | with_reducible exact LiesOver.id _
      | with_reducible exact liesOver_compAssoc _ _ _
      | with_reducible exact liesOver_idComp _
      | with_reducible exact liesOver_compId _
      | with_reducible exact liesOver_tensorComp _ _ _ _
      | with_reducible exact liesOver_tensorMapComp_inv _ _ _ _
      | with_reducible exact liesOver_tensorMapComp_hom _ _ _ _
      | with_reducible exact liesOver_tensorId _ _
      | with_reducible exact liesOver_associatorNat _ _ _
      | with_reducible exact liesOver_braidingNat _ _
      | with_reducible exact liesOver_associator_unit _ _ _
      | with_reducible exact liesOver_associator_counit _ _ _
      | with_reducible exact liesOver_pentagonator _ _ _ _
      | with_reducible exact liesOver_middleUnit _ _
      | with_reducible exact liesOver_hexagonatorForward _ _ _
      | with_reducible exact liesOver_hexagonatorReverse _ _ _
      | with_reducible exact liesOver_syllepsis _ _
      | with_reducible exact liesOver_inverseMap₂ _ _
      | with_reducible exact liesOver_inverseMapId_hom _ _
      | with_reducible exact liesOver_inverseMapId_inv _ _
      | with_reducible exact liesOver_inverseMapComp_hom _ _ _
      | with_reducible exact liesOver_inverseMapComp_inv _ _ _
      | with_reducible exact liesOver_inverseTensorComparisonNat_hom _ _ _
      | with_reducible exact liesOver_inverseAssociativityCell_hom _ _ _ _
      | with_reducible exact liesOver_inverseLeftUnitCell_hom _ _
      | with_reducible exact liesOver_inverseRightUnitCell_hom _ _
      | with_reducible exact liesOver_inverseBraidingCell_hom _ _ _
      | with_reducible apply LiesOver.tensor
  case refine_1.hq => exact idData_hta1 a b c d
  case refine_2.hq => exact idData_hta2 a b
  case refine_3.hq => exact idData_bha1 a b c
  case refine_4.hq => exact idData_bha2 a b c
  case refine_5.hq => exact idData_sha1 a b

/-- The homomorphism inverse to evaluation in a model, when evaluation is a biequivalence. -/
noncomputable abbrev inverseHomomorphism : SymmetricMonoidalHomomorphism M P.Free where
  toSymmetricMonoidalHomomorphismData := inverseData hI
  hta1 := (inverseData_equations hI).1
  hta2 := (inverseData_equations hI).2.1
  bha1 := (inverseData_equations hI).2.2.1
  bha2 := (inverseData_equations hI).2.2.2.1
  sha1 := (inverseData_equations hI).2.2.2.2

end SymmetricMonoidalPresentation.Free

end Canon
