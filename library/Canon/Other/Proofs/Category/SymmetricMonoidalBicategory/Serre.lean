import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Dual
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The Serre automorphism

For an object with a dual whose evaluation has a right adjoint, the Serre automorphism is
`(1 ⊗ ev) ∘ (β ⊗ 1) ∘ (1 ⊗ evᴿ)`, with the associators and unitors inserted. A 1-morphism `f`
carries it along as soon as it comes with a map of duals commuting with the evaluations; the
resulting 2-cell between `S_Y ∘ f` and `f ∘ S_X` is the pasting of the naturality cells of the
pieces.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- A dual of `X` together with a right adjoint of its evaluation: the choices from which the
Serre automorphism of `X` is built.


-/
structure SerreData (X : B) extends DualData X where
  /-- The right adjoint of the evaluation. -/
  evRight : unit ⟶ (tensorObj X dual)
  /-- The adjunction between the evaluation and its right adjoint. -/
  adj : ev ⊣ evRight

/-- The Serre automorphism of `X`: the composite of `1 ⊗ evᴿ`, the braiding of two copies of `X`
and `1 ⊗ ev`, with the unitors and associators inserted.

-/
def serreAutomorphism {X : B} (d : SerreData X) : X ⟶ X :=
  (rightUnitor X).hom ≫ (tensorHom (𝟙 X) d.evRight) ≫ (associator X X d.dual).inv ≫
    (tensorHom (braiding X X) (𝟙 d.dual)) ≫ (associator X X d.dual).hom ≫
    (tensorHom (𝟙 X) d.ev) ≫ (rightUnitor X).inv

/-- A lift of the 1-morphism `f : X ⟶ Y` to the chosen duals: a map of duals commuting with the
evaluations, together with the square on the right adjoints which is the mate of that one. -/
structure SerreData.EvalLift {X Y : B} (f : X ⟶ Y) (d : SerreData X) (d' : SerreData Y) where
  /-- The map of duals. -/
  dualMap : d.dual ⟶ d'.dual
  /-- The maps commute with the evaluations. -/
  evSquare : BicatSquare d.ev d'.ev (tensorHom f dualMap) (𝟙 unit)
  /-- The maps commute with the right adjoints of the evaluations. -/
  evRightSquare : BicatSquare d.evRight d'.evRight (𝟙 unit) (tensorHom f dualMap)
  /-- The second square is the mate of the first. -/
  isMate : evRightSquare.inv = Bicategory.mateEquiv d.adj d'.adj evSquare.hom

/-- The pasting of the naturality cells of the seven pieces of the Serre automorphism along a
lift of `f` to the duals, as a square. -/
def serrePasting {X Y : B} {f : X ⟶ Y} {d : SerreData X} {d' : SerreData Y}
    (l : SerreData.EvalLift f d d') :
    BicatSquare (serreAutomorphism d) (serreAutomorphism d') f f :=
  BicatSquare.paste (rightUnitorNat f) <|
    BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) l.evRightSquare) <|
    BicatSquare.paste (associatorInvNat f f l.dualMap) <|
    BicatSquare.paste (BicatSquare.tensor (braidingNat f f) (BicatSquare.id l.dualMap)) <|
    BicatSquare.paste (associatorNat f f l.dualMap) <|
    BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) l.evSquare)
      (rightUnitorNat f).mate

/-- The 2-cell `S_f` from `f ∘ S_X` to `S_Y ∘ f` given by a lift of `f` to the duals: the inverse of
the pasting of the naturality cells of the seven pieces of the Serre automorphism. An equivalence
has a lift, and all of its lifts give the same cell. -/
def serreSquare {X Y : B} {f : X ⟶ Y} {d : SerreData X} {d' : SerreData Y}
    (l : SerreData.EvalLift f d d') :
    serreAutomorphism d ≫ f ≅ f ≫ serreAutomorphism d' :=
  (serrePasting l).symm

end Canon
