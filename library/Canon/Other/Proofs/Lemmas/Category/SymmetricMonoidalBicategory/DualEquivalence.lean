import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# The adjunction between tensoring with an object and with its dual

For an object `Y` with a dual `Y'`, the functor taking `g : A ⟶ Y'` to the composite of `Y ⊗ g`
with the evaluation is an equivalence from `A ⟶ Y'` to `Y ⊗ A ⟶ 1`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData HomFunctor

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- An isomorphism to the right unitor with one edge moved: the inverse unitor of a product. -/
def rightUnitorInvIso (a b : B) :
    (rightUnitor (tensorObj a b)).inv ≅
      (associator a b unit).hom ≫ (tensorHom (𝟙 a) ((rightUnitor b).inv)) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (WeakInverse.ofEquivalence (associator a b unit)).unit _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (associator a b unit).hom
        (WeakInverse.isoInv (WeakInverse.tensorLeft a (.ofEquivalence (rightUnitor b)))
          ((WeakInverse.ofEquivalence (rightUnitor (tensorObj a b))).comp
            (.ofEquivalence (associator a b unit))) (rightUnit a b)).symm

namespace DualData

variable {Y : B} (d : DualData Y) (A : B)

/-- Sends `g : A ⟶ Y'` to the composite of `Y ⊗ g` with the evaluation. -/
abbrev evFunctor : (A ⟶ d.dual) ⥤ ((tensorObj Y A) ⟶ unit) :=
  tensorLeft Y A d.dual ⋙ postcomp _ d.ev

/-- Sends `e : Y ⊗ A ⟶ 1` to the 1-morphism `A ⟶ Y'` built from it and the coevaluation. -/
abbrev coevFunctor : ((tensorObj Y A) ⟶ unit) ⥤ (A ⟶ d.dual) :=
  tensorLeft d.dual (tensorObj Y A) unit ⋙ postcomp _ (rightUnitor d.dual).inv ⋙
    precomp _ (associator d.dual Y A).hom ⋙ precomp _ (tensorHom d.coev (𝟙 A)) ⋙
      precomp _ (leftUnitor A).inv

/-- Applying the coevaluation after the evaluation gives back the 1-morphism. -/
noncomputable def evCoevIso : d.evFunctor A ⋙ d.coevFunctor A ≅ 𝟭 (A ⟶ d.dual) :=
  calc d.evFunctor A ⋙ d.coevFunctor A
      ≅ tensorLeft Y A d.dual ⋙ (postcomp _ d.ev ⋙ tensorLeft d.dual (tensorObj Y A) unit) ⋙
          postcomp _ (rightUnitor d.dual).inv ⋙ precomp _ (associator d.dual Y A).hom ⋙
            precomp _ (tensorHom d.coev (𝟙 A)) ⋙ precomp _ (leftUnitor A).inv := Iso.refl _
    _ ≅ tensorLeft Y A d.dual ⋙
          (tensorLeft d.dual (tensorObj Y A) (tensorObj Y d.dual) ⋙
                postcomp _ (tensorHom (𝟙 d.dual) d.ev)) ⋙
          postcomp _ (rightUnitor d.dual).inv ⋙ precomp _ (associator d.dual Y A).hom ⋙
            precomp _ (tensorHom d.coev (𝟙 A)) ⋙ precomp _ (leftUnitor A).inv :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLeftPostcomp _ _ _) _)
    _ ≅ (tensorLeft Y A d.dual ⋙ tensorLeft d.dual (tensorObj Y A) (tensorObj Y d.dual)) ⋙
          ((postcomp _ (tensorHom (𝟙 d.dual) d.ev) ⋙ postcomp _ (rightUnitor d.dual).inv) ⋙
            precomp _ (associator d.dual Y A).hom) ⋙
            precomp _ (tensorHom d.coev (𝟙 A)) ⋙ precomp _ (leftUnitor A).inv := Iso.refl _
    _ ≅ (tensorLeft Y A d.dual ⋙ tensorLeft d.dual (tensorObj Y A) (tensorObj Y d.dual)) ⋙
          (precomp _ (associator d.dual Y A).hom ⋙
            postcomp _ ((tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv)) ⋙
            precomp _ (tensorHom d.coev (𝟙 A)) ⋙ precomp _ (leftUnitor A).inv :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
          (Functor.isoWhiskerRight (postcompComp _ _ _) _ ≪≫ (precompPostcomp _ _).symm) _)
    _ ≅ (tensorLeft Y A d.dual ⋙ tensorLeft d.dual (tensorObj Y A) (tensorObj Y d.dual) ⋙
          precomp _ (associator d.dual Y A).hom) ⋙
          (postcomp _ ((tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv) ⋙
            precomp _ (tensorHom d.coev (𝟙 A))) ⋙ precomp _ (leftUnitor A).inv := Iso.refl _
    _ ≅ (tensorLeft (tensorObj d.dual Y) A d.dual ⋙ postcomp _ (associator d.dual Y d.dual).hom) ⋙
          (postcomp _ ((tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv) ⋙
            precomp _ (tensorHom d.coev (𝟙 A))) ⋙ precomp _ (leftUnitor A).inv :=
        Functor.isoWhiskerRight (tensorLeftAssociator _ _ _ _) _
    _ ≅ tensorLeft (tensorObj d.dual Y) A d.dual ⋙
          ((postcomp _ (associator d.dual Y d.dual).hom ⋙
            postcomp _ ((tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv)) ⋙
            precomp _ (tensorHom d.coev (𝟙 A))) ⋙ precomp _ (leftUnitor A).inv := Iso.refl _
    _ ≅ tensorLeft (tensorObj d.dual Y) A d.dual ⋙
          (precomp _ (tensorHom d.coev (𝟙 A)) ⋙ postcomp _ ((associator d.dual Y d.dual).hom ≫
            (tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv)) ⋙
                  precomp _ (leftUnitor A).inv :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
          (Functor.isoWhiskerRight (postcompComp _ _ _) _ ≪≫ (precompPostcomp _ _).symm) _)
    _ ≅ (tensorLeft (tensorObj d.dual Y) A d.dual ⋙ precomp _ (tensorHom d.coev (𝟙 A))) ⋙
          postcomp _ ((associator d.dual Y d.dual).hom ≫
            (tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv) ⋙
                  precomp _ (leftUnitor A).inv :=
        Iso.refl _
    _ ≅ (tensorLeft unit A d.dual ⋙ postcomp _ (tensorHom d.coev (𝟙 d.dual))) ⋙
          postcomp _ ((associator d.dual Y d.dual).hom ≫
            (tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv) ⋙
                  precomp _ (leftUnitor A).inv :=
        Functor.isoWhiskerRight (tensorLeftInterchange _ _ _) _
    _ ≅ tensorLeft unit A d.dual ⋙ ((postcomp _ (tensorHom d.coev (𝟙 d.dual)) ⋙
          postcomp _ ((associator d.dual Y d.dual).hom ≫
            (tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv)) ⋙
                  precomp _ (leftUnitor A).inv) :=
        Iso.refl _
    _ ≅ tensorLeft unit A d.dual ⋙ (precomp _ (leftUnitor A).inv ⋙
          postcomp _ ((tensorHom d.coev (𝟙 d.dual)) ≫ (associator d.dual Y d.dual).hom ≫
            (tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv)) :=
        Functor.isoWhiskerLeft _
          (Functor.isoWhiskerRight (postcompComp _ _ _) _ ≪≫ (precompPostcomp _ _).symm)
    _ ≅ (tensorLeft unit A d.dual ⋙ precomp _ (leftUnitor A).inv) ⋙
          postcomp _ ((tensorHom d.coev (𝟙 d.dual)) ≫ (associator d.dual Y d.dual).hom ≫
            (tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv) := Iso.refl _
    _ ≅ postcomp A (leftUnitor d.dual).inv ⋙
          postcomp _ ((tensorHom d.coev (𝟙 d.dual)) ≫ (associator d.dual Y d.dual).hom ≫
            (tensorHom (𝟙 d.dual) d.ev) ≫ (rightUnitor d.dual).inv) :=
        Functor.isoWhiskerRight (tensorLeftUnit A d.dual) _
    _ ≅ 𝟭 (A ⟶ d.dual) :=
        postcompComp _ _ _ ≪≫ postcompCongr A d.zigzag'.some ≪≫ postcompId A d.dual

/-- The 1-morphism into `Y ⊗ A` left over when the evaluation follows the coevaluation. -/
noncomputable def zigzagTensorIso :
    (tensorHom (𝟙 Y) ((leftUnitor A).inv ≫ (tensorHom d.coev (𝟙 A)) ≫
          (associator d.dual Y A).hom)) ≫
        (associator Y d.dual (tensorObj Y A)).inv ≫ (tensorHom d.ev (𝟙 (tensorObj Y A))) ≫
          (leftUnitor (tensorObj Y A)).hom ≅
      𝟙 (tensorObj Y A) :=
  let r := (rightUnitor Y).hom
  let α₁ := associator Y unit A
  let α₂ := associator Y (tensorObj d.dual Y) A
  let α₃ := associator Y d.dual Y
  let α₄ := associator (tensorObj Y d.dual) Y A
  let T := (tensorHom d.ev (𝟙 (tensorObj Y A))) ≫ (leftUnitor (tensorObj Y A)).hom
  have i₁ : (tensorHom (𝟙 Y) ((leftUnitor A).inv)) ≅ (tensorHom r (𝟙 A)) ≫ α₁.hom :=
    (λ_ _).symm ≪≫ whiskerRightIso (middleUnit Y A).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _
        (WeakInverse.tensorLeft Y (.ofEquivalence (leftUnitor A))).unit.symm ≪≫ ρ_ _)
  have i₂ : α₂.hom ≫ (tensorHom (𝟙 Y) ((associator d.dual Y A).hom)) ≫
      (associator Y d.dual (tensorObj Y A)).inv ≅ (tensorHom α₃.inv (𝟙 A)) ≫ α₄.hom :=
    (λ_ _).symm ≪≫
      whiskerRightIso ((WeakInverse.ofEquivalence α₃).tensorRight A).counit.symm _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (pentagonator Y d.dual Y A) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (associator Y d.dual (tensorObj Y A)).unit.symm ≪≫ ρ_ _)
  have i₃ : α₄.hom ≫ T ≅ (tensorHom (tensorHom d.ev (𝟙 Y)) (𝟙 A)) ≫
        (tensorHom ((leftUnitor Y).hom) (𝟙 A)) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (associatorNatFirst d.ev Y A).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (leftUnit Y A).symm
  have c : (tensorHom (𝟙 Y) ((leftUnitor A).inv ≫ (tensorHom d.coev (𝟙 A)) ≫
        (associator d.dual Y A).hom)) ≅
      (tensorHom (𝟙 Y) ((leftUnitor A).inv)) ≫ (tensorHom (𝟙 Y) (tensorHom d.coev (𝟙 A))) ≫
        (tensorHom (𝟙 Y) ((associator d.dual Y A).hom)) :=
    (comp₃TensorLeft Y _ _ _).symm
  calc _ ≅ ((tensorHom (𝟙 Y) ((leftUnitor A).inv)) ≫ (tensorHom (𝟙 Y) (tensorHom d.coev (𝟙 A))) ≫
        (tensorHom (𝟙 Y) ((associator d.dual Y A).hom))) ≫
              (associator Y d.dual (tensorObj Y A)).inv ≫ T :=
      whiskerRightIso c _
    _ ≅ (tensorHom (𝟙 Y) ((leftUnitor A).inv)) ≫ (tensorHom (𝟙 Y) (tensorHom d.coev (𝟙 A))) ≫
        ((tensorHom (𝟙 Y) ((associator d.dual Y A).hom)) ≫
              (associator Y d.dual (tensorObj Y A)).inv) ≫ T :=
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm)
    _ ≅ ((tensorHom r (𝟙 A)) ≫ α₁.hom) ≫ (tensorHom (𝟙 Y) (tensorHom d.coev (𝟙 A))) ≫
        ((tensorHom (𝟙 Y) ((associator d.dual Y A).hom)) ≫
              (associator Y d.dual (tensorObj Y A)).inv) ≫ T :=
      whiskerRightIso i₁ _
    _ ≅ (tensorHom r (𝟙 A)) ≫ (α₁.hom ≫ (tensorHom (𝟙 Y) (tensorHom d.coev (𝟙 A)))) ≫
        ((tensorHom (𝟙 Y) ((associator d.dual Y A).hom)) ≫
              (associator Y d.dual (tensorObj Y A)).inv) ≫ T :=
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm
    _ ≅ (tensorHom r (𝟙 A)) ≫ ((tensorHom (tensorHom (𝟙 Y) d.coev) (𝟙 A)) ≫ α₂.hom) ≫
        ((tensorHom (𝟙 Y) ((associator d.dual Y A).hom)) ≫
              (associator Y d.dual (tensorObj Y A)).inv) ≫ T :=
      whiskerLeftIso _ (whiskerRightIso (associatorNatSecond Y d.coev A).symm _)
    _ ≅ (tensorHom r (𝟙 A)) ≫ (tensorHom (tensorHom (𝟙 Y) d.coev) (𝟙 A)) ≫ (α₂.hom ≫
          (tensorHom (𝟙 Y) ((associator d.dual Y A).hom)) ≫
        (associator Y d.dual (tensorObj Y A)).inv) ≫ T :=
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm)
    _ ≅ (tensorHom r (𝟙 A)) ≫ (tensorHom (tensorHom (𝟙 Y) d.coev) (𝟙 A)) ≫
          ((tensorHom α₃.inv (𝟙 A)) ≫ α₄.hom) ≫ T :=
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso i₂ _))
    _ ≅ (tensorHom r (𝟙 A)) ≫ (tensorHom (tensorHom (𝟙 Y) d.coev) (𝟙 A)) ≫
          (tensorHom α₃.inv (𝟙 A)) ≫
        (tensorHom (tensorHom d.ev (𝟙 Y)) (𝟙 A)) ≫ (tensorHom ((leftUnitor Y).hom) (𝟙 A)) :=
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ i₃))
    _ ≅ (tensorHom (r ≫ (tensorHom (𝟙 Y) d.coev) ≫ α₃.inv ≫ (tensorHom d.ev (𝟙 Y)) ≫
          (leftUnitor Y).hom) (𝟙 A)) :=
      whiskerLeftIso _ (whiskerLeftIso _ (comp₃TensorRight _ _ _ _) ≪≫ compTensorRight _ _ _) ≪≫
        compTensorRight _ _ _
    _ ≅ 𝟙 (tensorObj Y A) := tensorIso d.zigzag.some (Iso.refl _) ≪≫ tensorId Y A

/-- Applying the evaluation after the coevaluation is composition with an equivalence. -/
noncomputable def coevEvIso :
    d.coevFunctor A ⋙ d.evFunctor A ≅
      postcomp (tensorObj Y A) ((SymmetricMonoidalBicategoryData.leftUnitor (unit : B)).inv ≫
        (SymmetricMonoidalBicategoryData.rightUnitor (unit : B)).inv) :=
  let P := (leftUnitor A).inv ≫ (tensorHom d.coev (𝟙 A)) ≫ (associator d.dual Y A).hom
  let αi := (associator Y d.dual (tensorObj Y A)).inv
  have assocIso : tensorLeft d.dual (tensorObj Y A) unit ⋙ tensorLeft Y _ _ ≅
      (tensorLeft (tensorObj Y d.dual) (tensorObj Y A) unit ⋙
        postcomp _ (associator Y d.dual unit).hom) ⋙ precomp _ αi :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ ((precompId _ _).symm ≪≫
        precompCongr (associator Y d.dual (tensorObj Y A)).counit.symm _ ≪≫
              (precompComp _ _ _).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator _ _ _) ≪≫ tensorLeftAssociator _ _ _ _) _
  have unitIso : tensorLeft unit (tensorObj Y A) unit ≅
      precomp unit (leftUnitor (tensorObj Y A)).hom ⋙ postcomp _ (leftUnitor (unit : B)).inv :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ ((postcompId _ _).symm ≪≫
        postcompCongr _ (leftUnitor (unit : B)).unit ≪≫ (postcompComp _ _ _).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (tensorLeftUnit' _ _) _
  calc d.coevFunctor A ⋙ d.evFunctor A
      ≅ tensorLeft d.dual (tensorObj Y A) unit ⋙ postcomp _ (rightUnitor d.dual).inv ⋙
          (precomp _ (associator d.dual Y A).hom ⋙ precomp _ (tensorHom d.coev (𝟙 A)) ⋙
            precomp _ (leftUnitor A).inv) ⋙ tensorLeft Y A d.dual ⋙ postcomp _ d.ev :=
        Iso.refl _
    _ ≅ tensorLeft d.dual (tensorObj Y A) unit ⋙ postcomp _ (rightUnitor d.dual).inv ⋙
          precomp _ P ⋙ tensorLeft Y A d.dual ⋙ postcomp _ d.ev :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
          (Functor.isoWhiskerRight ((Functor.isoWhiskerLeft _ (precompComp _ _ _)) ≪≫
            precompComp _ _ _ ≪≫ precompCongr (α_ _ _ _) _) _))
    _ ≅ tensorLeft d.dual (tensorObj Y A) unit ⋙ postcomp _ (rightUnitor d.dual).inv ⋙
          (precomp _ P ⋙ tensorLeft Y A d.dual) ⋙ postcomp _ d.ev := Iso.refl _
    _ ≅ tensorLeft d.dual (tensorObj Y A) unit ⋙ postcomp _ (rightUnitor d.dual).inv ⋙
          (tensorLeft Y (tensorObj d.dual (tensorObj Y A)) d.dual ⋙ precomp _ (tensorHom (𝟙 Y) P)) ⋙
            postcomp _ d.ev :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
          (Functor.isoWhiskerRight (tensorLeftPrecomp _ _ _) _))
    _ ≅ tensorLeft d.dual (tensorObj Y A) unit ⋙
          (postcomp _ (rightUnitor d.dual).inv ⋙ tensorLeft Y _ d.dual) ⋙
            (precomp _ (tensorHom (𝟙 Y) P) ⋙ postcomp _ d.ev) := Iso.refl _
    _ ≅ tensorLeft d.dual (tensorObj Y A) unit ⋙
          (tensorLeft Y _ _ ⋙ postcomp _ (tensorHom (𝟙 Y) ((rightUnitor d.dual).inv))) ⋙
            (postcomp _ d.ev ⋙ precomp _ (tensorHom (𝟙 Y) P)) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLeftPostcomp _ _ _) _ ≪≫
          Functor.isoWhiskerLeft _ (precompPostcomp _ _))
    _ ≅ (tensorLeft d.dual (tensorObj Y A) unit ⋙ tensorLeft Y _ _) ⋙
          (postcomp _ (tensorHom (𝟙 Y) ((rightUnitor d.dual).inv)) ⋙ postcomp _ d.ev) ⋙
            precomp _ (tensorHom (𝟙 Y) P) := Iso.refl _
    _ ≅ ((tensorLeft (tensorObj Y d.dual) (tensorObj Y A) unit ⋙
          postcomp _ (associator Y d.dual unit).hom) ⋙ precomp _ αi) ⋙
          postcomp _ ((tensorHom (𝟙 Y) ((rightUnitor d.dual).inv)) ≫ d.ev) ⋙
                precomp _ (tensorHom (𝟙 Y) P) :=
        Functor.isoWhiskerRight assocIso _ ≪≫
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (postcompComp _ _ _) _)
    _ ≅ (tensorLeft (tensorObj Y d.dual) (tensorObj Y A) unit ⋙
          postcomp _ (associator Y d.dual unit).hom) ⋙
          (precomp _ αi ⋙ postcomp _ ((tensorHom (𝟙 Y) ((rightUnitor d.dual).inv)) ≫ d.ev)) ⋙
            precomp _ (tensorHom (𝟙 Y) P) := Iso.refl _
    _ ≅ (tensorLeft (tensorObj Y d.dual) (tensorObj Y A) unit ⋙
          postcomp _ (associator Y d.dual unit).hom) ⋙
          (postcomp _ ((tensorHom (𝟙 Y) ((rightUnitor d.dual).inv)) ≫ d.ev) ⋙ precomp _ αi) ⋙
            precomp _ (tensorHom (𝟙 Y) P) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompPostcomp _ _) _)
    _ ≅ tensorLeft (tensorObj Y d.dual) (tensorObj Y A) unit ⋙
          (postcomp _ (associator Y d.dual unit).hom ⋙
            postcomp _ ((tensorHom (𝟙 Y) ((rightUnitor d.dual).inv)) ≫ d.ev)) ⋙
          (precomp _ αi ⋙ precomp _ (tensorHom (𝟙 Y) P)) := Iso.refl _
    _ ≅ tensorLeft (tensorObj Y d.dual) (tensorObj Y A) unit ⋙
          (postcomp _ (tensorHom d.ev (𝟙 unit)) ⋙ postcomp _ (rightUnitor (unit : B)).inv) ⋙
          precomp _ ((tensorHom (𝟙 Y) P) ≫ αi) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
          (postcompComp _ _ _ ≪≫ postcompCongr _ ((α_ _ _ _).symm ≪≫
            whiskerRightIso (rightUnitorInvIso Y d.dual).symm _ ≪≫
            (rightUnitorNat d.ev).mate.symm) ≪≫ (postcompComp _ _ _).symm) _ ≪≫
          Functor.isoWhiskerLeft _ (precompComp _ _ _))
    _ ≅ (tensorLeft (tensorObj Y d.dual) (tensorObj Y A) unit ⋙
          postcomp _ (tensorHom d.ev (𝟙 unit))) ⋙
          postcomp _ (rightUnitor (unit : B)).inv ⋙ precomp _ ((tensorHom (𝟙 Y) P) ≫ αi) :=
                Iso.refl _
    _ ≅ (tensorLeft unit (tensorObj Y A) unit ⋙ precomp _ (tensorHom d.ev (𝟙 (tensorObj Y A)))) ⋙
          postcomp _ (rightUnitor (unit : B)).inv ⋙ precomp _ ((tensorHom (𝟙 Y) P) ≫ αi) :=
        Functor.isoWhiskerRight (tensorLeftInterchange _ _ _).symm _
    _ ≅ tensorLeft unit (tensorObj Y A) unit ⋙ (precomp _ (tensorHom d.ev (𝟙 (tensorObj Y A))) ⋙
          postcomp _ (rightUnitor (unit : B)).inv) ⋙ precomp _ ((tensorHom (𝟙 Y) P) ≫ αi) :=
                Iso.refl _
    _ ≅ tensorLeft unit (tensorObj Y A) unit ⋙ (postcomp _ (rightUnitor (unit : B)).inv ⋙
          precomp _ (tensorHom d.ev (𝟙 (tensorObj Y A)))) ⋙ precomp _ ((tensorHom (𝟙 Y) P) ≫ αi) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompPostcomp _ _) _)
    _ ≅ (tensorLeft unit (tensorObj Y A) unit) ⋙ postcomp _ (rightUnitor (unit : B)).inv ⋙
          precomp _ (((tensorHom (𝟙 Y) P) ≫ αi) ≫ (tensorHom d.ev (𝟙 (tensorObj Y A)))) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (precompComp _ _ _))
    _ ≅ (precomp unit (leftUnitor (tensorObj Y A)).hom ⋙ postcomp _ (leftUnitor (unit : B)).inv) ⋙
          postcomp _ (rightUnitor (unit : B)).inv ⋙
          precomp _ (((tensorHom (𝟙 Y) P) ≫ αi) ≫ (tensorHom d.ev (𝟙 (tensorObj Y A)))) :=
        Functor.isoWhiskerRight unitIso _
    _ ≅ precomp unit (leftUnitor (tensorObj Y A)).hom ⋙
          (postcomp _ (leftUnitor (unit : B)).inv ⋙ postcomp _ (rightUnitor (unit : B)).inv) ⋙
          precomp _ (((tensorHom (𝟙 Y) P) ≫ αi) ≫ (tensorHom d.ev (𝟙 (tensorObj Y A)))) :=
                Iso.refl _
    _ ≅ (precomp unit (leftUnitor (tensorObj Y A)).hom ⋙
          precomp _ (((tensorHom (𝟙 Y) P) ≫ αi) ≫ (tensorHom d.ev (𝟙 (tensorObj Y A))))) ⋙
          postcomp _ ((leftUnitor (unit : B)).inv ≫ (rightUnitor (unit : B)).inv) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (postcompComp _ _ _) _ ≪≫
          (precompPostcomp _ _).symm)
    _ ≅ 𝟭 _ ⋙ postcomp _ ((leftUnitor (unit : B)).inv ≫ (rightUnitor (unit : B)).inv) :=
        Functor.isoWhiskerRight (precompComp _ _ _ ≪≫
          precompCongr (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ d.zigzagTensorIso A) _ ≪≫ precompId _ _) _
    _ ≅ _ := Functor.leftUnitor _

/-- The evaluation functor is an equivalence of categories. -/
theorem isEquivalence_evFunctor : (d.evFunctor A).IsEquivalence := by
  have hGF : (d.coevFunctor A ⋙ d.evFunctor A).IsEquivalence := by
    have := isEquivalence_postcomp (tensorObj Y A)
      (((WeakInverse.ofEquivalence (leftUnitor (unit : B))).symm).comp
        ((WeakInverse.ofEquivalence (rightUnitor (unit : B))).symm))
    exact Functor.isEquivalence_of_iso (d.coevEvIso A).symm
  have hFG : (d.evFunctor A ⋙ d.coevFunctor A).IsEquivalence :=
    Functor.isEquivalence_of_iso (d.evCoevIso A).symm
  have : (d.coevFunctor A).IsEquivalence :=
    { faithful := Functor.Faithful.of_comp (d.coevFunctor A) (d.evFunctor A)
      full := by
        refine ⟨fun {x y} f => ?_⟩
        obtain ⟨x', ⟨ex⟩⟩ := Functor.EssSurj.mem_essImage
          (F := d.coevFunctor A ⋙ d.evFunctor A) x
        obtain ⟨y', ⟨ey⟩⟩ := Functor.EssSurj.mem_essImage
          (F := d.coevFunctor A ⋙ d.evFunctor A) y
        obtain ⟨g, hg⟩ := (d.evFunctor A ⋙ d.coevFunctor A).map_surjective
          ((d.coevFunctor A).map ex.hom ≫ f ≫ (d.coevFunctor A).map ey.inv)
        refine ⟨ex.inv ≫ (d.evFunctor A).map g ≫ ey.hom, ?_⟩
        generalize hG : d.coevFunctor A = G at *
        rw [Functor.map_comp, Functor.map_comp, show G.map ((d.evFunctor A).map g) = _ from hg]
        rw [Category.assoc, Category.assoc, ← G.map_comp_assoc ex.inv,
          ← G.map_comp ey.inv, ey.inv_hom_id, G.map_id, Category.comp_id, ex.inv_hom_id,
          G.map_id, Category.id_comp]
      essSurj := ⟨fun z => ⟨(d.evFunctor A).obj z, ⟨(d.evCoevIso A).app z⟩⟩⟩ }
  exact Functor.isEquivalence_of_comp_left (d.coevFunctor A) (d.evFunctor A)

end DualData

end Canon
