import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Serre

/-!
# The Serre automorphism as a zigzag

Moving the braiding of two strands across the evaluation turns the Serre automorphism into the
zigzag of the evaluation with the right adjoint, its ends exchanged. The isomorphism is a pasting of
coherence cells.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- A braiding tensored with an identity, moved across associators, is self-inverse. -/
abbrev blockExchangeSquare (a b : B) :
    ((associator a a b).inv ≫ tensorHom (braiding a a) (𝟙 b) ≫ (associator a a b).hom) ≫
        ((associator a a b).inv ≫ tensorHom (braiding a a) (𝟙 b) ≫ (associator a a b).hom) ≅
      𝟙 (tensorObj a (tensorObj a b)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((associator a a b).inv ≫ tensorHom (braiding a a) (𝟙 b))
      (whiskerRightIso (associator a a b).unit.symm
        (tensorHom (braiding a a) (𝟙 b) ≫ (associator a a b).hom)) ≪⊗≫
    whiskerLeftIso (associator a a b).inv
      (whiskerRightIso ((braidingInverse a a).tensorRight b).unit.symm (associator a a b).hom) ≪⊗≫
    (associator a a b).counit

/-- A braiding of a pair past a third object is the braiding of two strands, up to associators. -/
abbrev blockBraiding (a b : B) :
    tensorHom (𝟙 a) (braiding a b) ≫ (associator a b a).inv ≫ braiding (tensorObj a b) a ≅
      (associator a a b).inv ≫ tensorHom (braiding a a) (𝟙 b) ≫ (associator a a b).hom :=
  let R := (associator a a b).inv ≫ tensorHom (braiding a a) (𝟙 b) ≫ (associator a a b).hom
  let N := braiding a (tensorObj a b) ≫ (associator a b a).hom ≫ tensorHom (𝟙 a) (braiding b a)
  let M := tensorHom (𝟙 a) (braiding a b) ≫ (associator a b a).inv ≫ braiding (tensorObj a b) a
  let i : R ≅ N :=
    (ρ_ R).symm ≪≫
      whiskerLeftIso R (WeakInverse.tensorLeft a (braidingInverse a b)).unit ≪⊗≫
      whiskerLeftIso (associator a a b).inv
        (whiskerRightIso (hexagonatorForward a a b).symm (tensorHom (𝟙 a) (braiding b a))) ≪⊗≫
      whiskerRightIso (associator a a b).counit N ≪≫ λ_ N
  let j : M ≫ N ≅ 𝟙 _ :=
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (tensorHom (𝟙 a) (braiding a b) ≫ (associator a b a).inv)
        (whiskerRightIso (braidingInverse (tensorObj a b) a).unit.symm
          ((associator a b a).hom ≫ tensorHom (𝟙 a) (braiding b a))) ≪⊗≫
      whiskerLeftIso (tensorHom (𝟙 a) (braiding a b))
        (whiskerRightIso (associator a b a).counit (tensorHom (𝟙 a) (braiding b a))) ≪⊗≫
      (WeakInverse.tensorLeft a (braidingInverse a b)).unit.symm
  (ρ_ M).symm ≪≫ whiskerLeftIso M (blockExchangeSquare a b).symm ≪≫ (α_ M R R).symm ≪≫
    whiskerRightIso (whiskerLeftIso M i ≪≫ j) R ≪≫ λ_ R

/-- The braiding past the unit and the left unitor make the inverse right unitor. -/
abbrev braidingLeftUnitor (a : B) :
    braiding a unit ≫ (leftUnitor a).hom ≅ (rightUnitor a).inv :=
  (λ_ _).symm ≪≫ whiskerRightIso (rightUnitor a).counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (rightUnitor a).inv (braidingUnitIso a) ≪≫ ρ_ _

/-- The Serre automorphism is the zigzag of the evaluation with the braided right adjoint. -/
abbrev serreZigzagIso {X : B} (d : SerreData X) :
    serreAutomorphism d ≅ zigzagFst d.ev (d.evRight ≫ braiding X d.dual) :=
  let r := (rightUnitor X).hom
  let c := tensorHom (𝟙 X) d.evRight
  let e := tensorHom (𝟙 X) d.ev
  let q := tensorHom (𝟙 X) (braiding X d.dual)
  let z := (associator X d.dual X).inv
  let S := r ≫ c ≫ ((associator X X d.dual).inv ≫ tensorHom (braiding X X) (𝟙 d.dual) ≫
        (associator X X d.dual).hom) ≫ e ≫ (rightUnitor X).inv
  let i : S ≅ zigzagFst d.ev (d.evRight ≫ braiding X d.dual) :=
    Iso.refl S ≪⊗≫
    whiskerLeftIso (r ≫ c)
      (whiskerRightIso (blockBraiding X d.dual).symm (e ≫ (rightUnitor X).inv)) ≪⊗≫
    whiskerLeftIso (r ≫ c ≫ q ≫ z ≫ braiding (tensorObj X d.dual) X ≫ e)
      (braidingLeftUnitor X).symm ≪⊗≫
    whiskerLeftIso (r ≫ c ≫ q ≫ z)
      (whiskerRightIso (tensorSwap d.ev (𝟙 X)).symm (leftUnitor X).hom) ≪⊗≫
    whiskerLeftIso r (whiskerRightIso (compTensorLeft X d.evRight (braiding X d.dual))
        (z ≫ tensorHom d.ev (𝟙 X) ≫ (leftUnitor X).hom))
  whiskerLeftIso r (whiskerLeftIso c
    (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)) ≪≫ i

end Canon
