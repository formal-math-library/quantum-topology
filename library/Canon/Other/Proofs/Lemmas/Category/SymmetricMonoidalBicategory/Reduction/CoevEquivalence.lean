import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClassCategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bending 1-morphisms with a coevaluation

For an object `a` with a dual `a'`, the functor taking `g : a ⟶ b` to the coevaluation followed by
`a' ⊗ g` is an equivalence from the 1-morphisms `a ⟶ b` to those from the unit to `a' ⊗ b`; its
inverse bends back with the evaluation.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData HomFunctor

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A zigzag identity in a monoidal category, with a spectator tensored on. -/
theorem zigzag_whiskerRight {D : Type*} [Category D] [MonoidalCategory D] {X Y Z : D}
    (η : MonoidalCategoryStruct.tensorUnit D ⟶ MonoidalCategoryStruct.tensorObj Y X)
    (ε : MonoidalCategoryStruct.tensorObj X Y ⟶ MonoidalCategoryStruct.tensorUnit D)
    (h : open MonoidalCategory in
      (λ_ Y).inv ≫ η ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ε ≫ (ρ_ Y).hom = 𝟙 Y) :
    open MonoidalCategory in
    (λ_ (Y ⊗ Z)).inv ≫ η ▷ (Y ⊗ Z) ≫ (α_ Y X (Y ⊗ Z)).hom ≫
      Y ◁ ((α_ X Y Z).inv ≫ ε ▷ Z ≫ (λ_ Z).hom) = 𝟙 (Y ⊗ Z) := by
  open MonoidalCategory in
  calc _ = ((λ_ Y).inv ≫ η ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ε ≫ (ρ_ Y).hom) ▷ Z := by monoidal
    _ = _ := by rw [h]; simp

namespace DualData

variable {a : B} (d : DualData a) (b : B)

/-- Sends `g : a ⟶ b` to the coevaluation followed by `a' ⊗ g`. -/
abbrev coevTensor : (a ⟶ b) ⥤ ((unit : B) ⟶ tensorObj d.dual b) :=
  tensorLeft d.dual a b ⋙ precomp _ d.coev

/-- The 1-morphism `a ⊗ (a' ⊗ b) ⟶ b` contracting the first two factors. -/
abbrev contract : tensorObj a (tensorObj d.dual b) ⟶ b :=
  (associator a d.dual b).inv ≫ tensorHom d.ev (𝟙 b) ≫ (leftUnitor b).hom

/-- Sends `h : 1 ⟶ a' ⊗ b` to the 1-morphism `a ⟶ b` built from it and the evaluation. -/
abbrev evTensor : ((unit : B) ⟶ tensorObj d.dual b) ⥤ (a ⟶ b) :=
  tensorLeft a unit (tensorObj d.dual b) ⋙ precomp _ (rightUnitor a).hom ⋙
    postcomp a (d.contract b)

/-- Tensoring twice with identities is tensoring with the product, conjugated by associators. -/
def tensorLeftTwice (x y c c' : B) :
    tensorLeft y c c' ⋙ tensorLeft x (tensorObj y c) (tensorObj y c') ≅
      tensorLeft (tensorObj x y) c c' ⋙
        postcomp (tensorObj (tensorObj x y) c) (associator x y c').hom ⋙
          precomp (tensorObj x (tensorObj y c')) (associator x y c).inv :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ ((precompId _ _).symm ≪≫
      precompCongr (associator x y c).counit.symm _ ≪≫ (precompComp _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ _) ≪≫ tensorLeftAssociator _ _ _ _) _ ≪≫
    Functor.associator _ _ _

/-- Bending and bending back is composition in front with the zigzag. -/
noncomputable def coevTensorEvTensorIso : d.coevTensor b ⋙ d.evTensor b ≅ 𝟭 (a ⟶ b) :=
  calc d.coevTensor b ⋙ d.evTensor b
      ≅ tensorLeft d.dual a b ⋙ (precomp _ d.coev ⋙ tensorLeft a unit (tensorObj d.dual b)) ⋙
          precomp _ (rightUnitor a).hom ⋙ postcomp a (d.contract b) := Iso.refl _
    _ ≅ tensorLeft d.dual a b ⋙
          (tensorLeft a (tensorObj d.dual a) (tensorObj d.dual b) ⋙
            precomp _ (tensorHom (𝟙 a) d.coev)) ⋙
          precomp _ (rightUnitor a).hom ⋙ postcomp a (d.contract b) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLeftPrecomp _ _ _) _)
    _ ≅ (tensorLeft d.dual a b ⋙ tensorLeft a (tensorObj d.dual a) (tensorObj d.dual b)) ⋙
          (precomp _ (tensorHom (𝟙 a) d.coev) ⋙ precomp _ (rightUnitor a).hom) ⋙
            postcomp a (d.contract b) := Iso.refl _
    _ ≅ (tensorLeft (tensorObj a d.dual) a b ⋙ postcomp _ (associator a d.dual b).hom ⋙
            precomp _ (associator a d.dual a).inv) ⋙
          (precomp _ ((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev)) ⋙
            postcomp a (d.contract b) :=
        Functor.isoWhiskerRight (tensorLeftTwice _ _ _ _) _ ≪≫
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompComp _ _ _) _)
    _ ≅ tensorLeft (tensorObj a d.dual) a b ⋙ postcomp _ (associator a d.dual b).hom ⋙
          (precomp _ (associator a d.dual a).inv ⋙
            precomp _ ((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev)) ⋙
            postcomp a (d.contract b) := Iso.refl _
    _ ≅ tensorLeft (tensorObj a d.dual) a b ⋙ postcomp _ (associator a d.dual b).hom ⋙
          (postcomp _ (d.contract b) ⋙
            precomp _ (((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev) ≫
              (associator a d.dual a).inv)) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
          (Functor.isoWhiskerRight (precompComp _ _ _) _ ≪≫ precompPostcomp _ _))
    _ ≅ (tensorLeft (tensorObj a d.dual) a b ⋙
          postcomp _ (tensorHom d.ev (𝟙 b))) ⋙ postcomp _ (leftUnitor b).hom ⋙
            precomp _ (((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev) ≫
              (associator a d.dual a).inv) :=
        Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (postcompComp _ _ _ ≪≫ postcompCongr _ ((α_ _ _ _).symm ≪≫
            whiskerRightIso (associator a d.dual b).unit.symm _ ≪≫ λ_ _) ≪≫
            (postcompComp _ _ _).symm) _)
    _ ≅ (tensorLeft unit a b ⋙ precomp _ (tensorHom d.ev (𝟙 a))) ⋙
          postcomp _ (leftUnitor b).hom ⋙
            precomp _ (((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev) ≫
              (associator a d.dual a).inv) :=
        Functor.isoWhiskerRight (tensorLeftInterchange _ _ _).symm _
    _ ≅ tensorLeft unit a b ⋙
          (precomp _ (tensorHom d.ev (𝟙 a)) ⋙ postcomp _ (leftUnitor b).hom) ⋙
            precomp _ (((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev) ≫
              (associator a d.dual a).inv) := Iso.refl _
    _ ≅ (tensorLeft unit a b ⋙ postcomp _ (leftUnitor b).hom) ⋙
          (precomp _ (tensorHom d.ev (𝟙 a)) ⋙
            precomp _ (((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev) ≫
              (associator a d.dual a).inv)) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompPostcomp _ _) _)
    _ ≅ precomp b (leftUnitor a).hom ⋙
          precomp _ ((((rightUnitor a).hom ≫ tensorHom (𝟙 a) d.coev) ≫
              (associator a d.dual a).inv) ≫ tensorHom d.ev (𝟙 a)) :=
        Functor.isoWhiskerRight (tensorLeftUnit' _ _) _ ≪≫
          Functor.isoWhiskerLeft _ (precompComp _ _ _)
    _ ≅ 𝟭 (a ⟶ b) :=
        precompComp _ _ _ ≪≫
          precompCongr (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ d.zigzag.some) b ≪≫ precompId a b

/-- The coevaluation with the unit factor split off on the right. -/
def coevUnitIso :
    (d.coev ≫ tensorHom (𝟙 d.dual) (rightUnitor a).hom) ≫ (associator d.dual a unit).inv ≅
      (leftUnitor (unit : B)).inv ≫ tensorHom d.coev (𝟙 unit) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso (rightUnit d.dual a) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (associator d.dual a unit).unit.symm ≪≫ ρ_ _) ≪≫
    rightUnitorNat d.coev ≪≫ whiskerRightIso rightUnitorUnitIso _

/-- The zigzag on the dual, with a spectator. -/
theorem nonempty_zigzagTensorIso :
    Nonempty ((leftUnitor (tensorObj d.dual b)).inv ≫ tensorHom d.coev (𝟙 (tensorObj d.dual b)) ≫
      (associator d.dual a (tensorObj d.dual b)).hom ≫ tensorHom (𝟙 d.dual) (d.contract b) ≅
        𝟙 (tensorObj d.dual b)) := by
  refine ClassCategory.nonempty_iso ?_
  exact zigzag_whiskerRight (D := ClassCategory B) (X := ⟨a⟩) (Y := ⟨d.dual⟩) (Z := ⟨b⟩)
    (ClassCategory.cls d.coev) (ClassCategory.cls d.ev) (ClassCategory.cls_eq d.zigzag'.some)

/-- Bending back and bending is composition behind with the zigzag. -/
noncomputable def evTensorCoevTensorIso :
    d.evTensor b ⋙ d.coevTensor b ≅ 𝟭 ((unit : B) ⟶ tensorObj d.dual b) :=
  calc d.evTensor b ⋙ d.coevTensor b
      ≅ tensorLeft a unit (tensorObj d.dual b) ⋙ precomp _ (rightUnitor a).hom ⋙
          (postcomp a (d.contract b) ⋙ tensorLeft d.dual a b) ⋙ precomp _ d.coev := Iso.refl _
    _ ≅ tensorLeft a unit (tensorObj d.dual b) ⋙ precomp _ (rightUnitor a).hom ⋙
          (tensorLeft d.dual a (tensorObj a (tensorObj d.dual b)) ⋙
            postcomp _ (tensorHom (𝟙 d.dual) (d.contract b))) ⋙ precomp _ d.coev :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
          (Functor.isoWhiskerRight (tensorLeftPostcomp _ _ _) _))
    _ ≅ tensorLeft a unit (tensorObj d.dual b) ⋙
          (precomp _ (rightUnitor a).hom ⋙
            tensorLeft d.dual a (tensorObj a (tensorObj d.dual b))) ⋙
            (postcomp _ (tensorHom (𝟙 d.dual) (d.contract b)) ⋙ precomp _ d.coev) := Iso.refl _
    _ ≅ tensorLeft a unit (tensorObj d.dual b) ⋙
          (tensorLeft d.dual (tensorObj a unit) (tensorObj a (tensorObj d.dual b)) ⋙
            precomp _ (tensorHom (𝟙 d.dual) (rightUnitor a).hom)) ⋙
            (precomp _ d.coev ⋙ postcomp _ (tensorHom (𝟙 d.dual) (d.contract b))) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLeftPrecomp _ _ _) _ ≪≫
          Functor.isoWhiskerLeft _ (precompPostcomp _ _).symm)
    _ ≅ (tensorLeft a unit (tensorObj d.dual b) ⋙
          tensorLeft d.dual (tensorObj a unit) (tensorObj a (tensorObj d.dual b))) ⋙
          (precomp _ (tensorHom (𝟙 d.dual) (rightUnitor a).hom) ⋙ precomp _ d.coev) ⋙
            postcomp _ (tensorHom (𝟙 d.dual) (d.contract b)) := Iso.refl _
    _ ≅ (tensorLeft (tensorObj d.dual a) unit (tensorObj d.dual b) ⋙
            postcomp _ (associator d.dual a (tensorObj d.dual b)).hom ⋙
            precomp _ (associator d.dual a unit).inv) ⋙
          precomp _ (d.coev ≫ tensorHom (𝟙 d.dual) (rightUnitor a).hom) ⋙
            postcomp _ (tensorHom (𝟙 d.dual) (d.contract b)) :=
        Functor.isoWhiskerRight (tensorLeftTwice _ _ _ _) _ ≪≫
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompComp _ _ _) _)
    _ ≅ tensorLeft (tensorObj d.dual a) unit (tensorObj d.dual b) ⋙
          (postcomp _ (associator d.dual a (tensorObj d.dual b)).hom ⋙
            (precomp _ (associator d.dual a unit).inv ⋙
              precomp _ (d.coev ≫ tensorHom (𝟙 d.dual) (rightUnitor a).hom))) ⋙
            postcomp _ (tensorHom (𝟙 d.dual) (d.contract b)) := Iso.refl _
    _ ≅ tensorLeft (tensorObj d.dual a) unit (tensorObj d.dual b) ⋙
          (postcomp _ (associator d.dual a (tensorObj d.dual b)).hom ⋙
            precomp _ ((leftUnitor (unit : B)).inv ≫ tensorHom d.coev (𝟙 unit))) ⋙
            postcomp _ (tensorHom (𝟙 d.dual) (d.contract b)) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft _ (precompComp _ _ _ ≪≫ precompCongr d.coevUnitIso _)) _)
    _ ≅ tensorLeft (tensorObj d.dual a) unit (tensorObj d.dual b) ⋙
          (precomp _ ((leftUnitor (unit : B)).inv ≫ tensorHom d.coev (𝟙 unit)) ⋙
            postcomp _ (associator d.dual a (tensorObj d.dual b)).hom) ⋙
            postcomp _ (tensorHom (𝟙 d.dual) (d.contract b)) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompPostcomp _ _).symm _)
    _ ≅ tensorLeft (tensorObj d.dual a) unit (tensorObj d.dual b) ⋙
          (precomp _ (tensorHom d.coev (𝟙 unit)) ⋙ precomp _ (leftUnitor (unit : B)).inv) ⋙
            postcomp _ ((associator d.dual a (tensorObj d.dual b)).hom ≫
              tensorHom (𝟙 d.dual) (d.contract b)) :=
        Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerRight (precompComp _ _ _).symm _ ≪≫
          Functor.isoWhiskerLeft _ (postcompComp _ _ _))
    _ ≅ (tensorLeft (tensorObj d.dual a) unit (tensorObj d.dual b) ⋙
          precomp _ (tensorHom d.coev (𝟙 unit))) ⋙ precomp _ (leftUnitor (unit : B)).inv ⋙
            postcomp _ ((associator d.dual a (tensorObj d.dual b)).hom ≫
              tensorHom (𝟙 d.dual) (d.contract b)) := Iso.refl _
    _ ≅ (tensorLeft unit unit (tensorObj d.dual b) ⋙
          postcomp _ (tensorHom d.coev (𝟙 (tensorObj d.dual b)))) ⋙
          precomp _ (leftUnitor (unit : B)).inv ⋙
            postcomp _ ((associator d.dual a (tensorObj d.dual b)).hom ≫
              tensorHom (𝟙 d.dual) (d.contract b)) :=
        Functor.isoWhiskerRight (tensorLeftInterchange _ _ _) _
    _ ≅ tensorLeft unit unit (tensorObj d.dual b) ⋙
          (postcomp _ (tensorHom d.coev (𝟙 (tensorObj d.dual b))) ⋙
            precomp _ (leftUnitor (unit : B)).inv) ⋙
            postcomp _ ((associator d.dual a (tensorObj d.dual b)).hom ≫
              tensorHom (𝟙 d.dual) (d.contract b)) := Iso.refl _
    _ ≅ (tensorLeft unit unit (tensorObj d.dual b) ⋙ precomp _ (leftUnitor (unit : B)).inv) ⋙
          (postcomp _ (tensorHom d.coev (𝟙 (tensorObj d.dual b))) ⋙
            postcomp _ ((associator d.dual a (tensorObj d.dual b)).hom ≫
              tensorHom (𝟙 d.dual) (d.contract b))) :=
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompPostcomp _ _).symm _)
    _ ≅ postcomp _ (leftUnitor (tensorObj d.dual b)).inv ⋙
          postcomp _ (tensorHom d.coev (𝟙 (tensorObj d.dual b)) ≫
            (associator d.dual a (tensorObj d.dual b)).hom ≫
              tensorHom (𝟙 d.dual) (d.contract b)) :=
        Functor.isoWhiskerRight (tensorLeftUnit _ _) _ ≪≫
          Functor.isoWhiskerLeft _ (postcompComp _ _ _)
    _ ≅ 𝟭 ((unit : B) ⟶ tensorObj d.dual b) :=
        postcompComp _ _ _ ≪≫ postcompCongr _ (d.nonempty_zigzagTensorIso b).some ≪≫
          postcompId _ _

/-- Bending with the coevaluation is an equivalence of categories. -/
theorem isEquivalence_coevTensor : (d.coevTensor b).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (d.coevTensor b) (d.evTensor b)
    (d.coevTensorEvTensorIso b).symm (d.evTensorCoevTensorIso b)).isEquivalence_functor

end DualData

end Canon
