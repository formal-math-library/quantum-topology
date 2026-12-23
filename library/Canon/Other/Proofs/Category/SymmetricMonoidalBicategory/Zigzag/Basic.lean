import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data

/-!
# Zigzag composites

An evaluation `e : a ⊗ b ⟶ 1` and a coevaluation `c : 1 ⟶ b ⊗ a` give two zigzag composites, one
on `a` and one on `b`. Their comparisons with the identities are the cusps of a dual pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The zigzag on the first factor `a` of an evaluation `a ⊗ b ⟶ 1`, the composite whose
comparison with the identity is a cusp.

-/
abbrev zigzagFst {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) : a ⟶ a :=
  (rightUnitor a).hom ≫ tensorHom (𝟙 a) c ≫ (associator a b a).inv ≫ tensorHom e (𝟙 a) ≫
    (leftUnitor a).hom

/-- The zigzag on the second factor `b` of an evaluation `a ⊗ b ⟶ 1`, the composite whose
comparison with the identity is a cusp.

-/
abbrev zigzagSnd {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) : b ⟶ b :=
  (leftUnitor b).inv ≫ tensorHom c (𝟙 b) ≫ (associator b a b).hom ≫ tensorHom (𝟙 b) e ≫
    (rightUnitor b).inv

end Canon.SymmetricMonoidalBicategoryData
