import Canon.Other.Proofs.Category.RightExactLinear
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Deligne products of linear abelian categories

A bifunctor `B : C ⥤ D ⥤ P` of linear abelian categories is a Deligne product if it is universal
among bifunctors that are bilinear and right exact in each variable. Universality is stated
2-categorically: composition with `B` is an equivalence from right exact linear functors out of
`P` to such bifunctors. It is written out as essential surjectivity and full faithfulness.

The category `P` of a Deligne product is denoted `C ⊠ D` and `(B.obj X).obj Y` by `X ⊠ Y`.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace Canon

open CategoryTheory Limits

/-- A bifunctor is bilinear and right exact in both variables if each functor obtained by fixing
one of its arguments is linear over `k` and preserves finite colimits.


-/
structure IsRightExactBilinear (k : Type w) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
    {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P]
    (B : C ⥤ D ⥤ P) : Prop where
  /-- Right exact and linear in the second variable. -/
  rightExactLinear_left : ∀ X : C, IsRightExactLinear k (B.obj X)
  /-- Right exact and linear in the first variable. -/
  rightExactLinear_right : ∀ Y : D, IsRightExactLinear k (B.flip.obj Y)

/-- A bifunctor `B` from `C` and `D` to `P` exhibits `P` as Deligne's tensor product of `C` and
`D` if it is bilinear and right exact in both variables and is universal with this property:
every such bifunctor into a linear abelian category `A` is, up to natural isomorphism, `B`
followed by a right exact linear functor, and natural transformations between two right exact
linear functors out of `P` correspond bijectively to those between their composites with `B`.


-/
structure IsDeligneProduct (k : Type w) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
    {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P]
    (B : C ⥤ D ⥤ P) : Prop where
  /-- The bifunctor is bilinear and right exact in both variables. -/
  isRightExactBilinear : IsRightExactBilinear k B
  /-- Every bilinear bifunctor that is right exact in both variables factors through `B`. -/
  exists_iso : ∀ (A : Type (max u₁ u₂ u₃ v₁ v₂ v₃ w))
    [Category.{max v₁ v₂ v₃ w} A] [Abelian A] [Linear k A] (F : C ⥤ D ⥤ A),
    IsRightExactBilinear k F →
      ∃ G : P ⥤ A, IsRightExactLinear k G ∧
        Nonempty (B ⋙ (Functor.whiskeringRight D P A).obj G ≅ F)
  /-- The factorisation is unique up to a unique isomorphism. -/
  map_bijective : ∀ (A : Type (max u₁ u₂ u₃ v₁ v₂ v₃ w))
    [Category.{max v₁ v₂ v₃ w} A] [Abelian A] [Linear k A] (G G' : P ⥤ A),
    IsRightExactLinear k G → IsRightExactLinear k G' →
      Function.Bijective fun η : G ⟶ G' =>
        Functor.whiskerLeft B ((Functor.whiskeringRight D P A).map η)

end Canon
