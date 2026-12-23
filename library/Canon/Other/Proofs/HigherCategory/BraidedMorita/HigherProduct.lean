import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product

/-!
# Monoidal products of central algebras and of centred bimodules

The symmetric monoidal product of the Morita 4-category of braided tensor categories on 1- and
2-morphisms: the Deligne–Kelly product of the underlying categories, with pairs acting
componentwise.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A A' B B' PA PB : BraidedTensorCat.{w, v, u} k}

/-- The data exhibiting `E` as the product of an `A`-`B`-central algebra `C` and an
`A'`-`B'`-central algebra `D`: a product of the tensor categories on which the central functors of
pairs are the pairs of central functors, half-braidings included.

-/
structure CentralAlgebraProduct (πA : BraidedTensorCatProduct A A' PA)
    (πB : BraidedTensorCatProduct B B' PB) (C : CentralAlgebra A B) (D : CentralAlgebra A' B')
    (E : CentralAlgebra PA PB) extends
    TensorCatProduct C.toTensorCat D.toTensorCat E.toTensorCat where
  /-- The central functor on the first product is the pair of those of the factors. -/
  leftIso : πA.box ⋙ E.leftFunctor ≅ C.leftFunctor.prod D.leftFunctor ⋙ box
  leftIso_isMonoidal : NatTrans.IsMonoidal leftIso.hom
  leftIso_crossing (x : A.carrier × A'.carrier) (p : C.carrier × D.carrier) :
    ((E.central.left.obj (πA.box.obj x)).2.β (box.obj p)).hom ≫ box.obj p ◁ leftIso.hom.app x =
      leftIso.hom.app x ▷ box.obj p ≫
        pairCrossing box (C.central.left.obj x.1) (D.central.left.obj x.2) p
  /-- The central functor on the second product is the pair of those of the factors. -/
  rightIso : πB.box ⋙ E.rightFunctor ≅ C.rightFunctor.prod D.rightFunctor ⋙ box
  rightIso_isMonoidal : NatTrans.IsMonoidal rightIso.hom
  rightIso_crossing (y : B.carrier × B'.carrier) (p : C.carrier × D.carrier) :
    ((E.central.right.obj (πB.box.obj y)).2.β (box.obj p)).hom ≫ box.obj p ◁ rightIso.hom.app y =
      rightIso.hom.app y ▷ box.obj p ≫
        pairCrossing box (C.central.right.obj y.1) (D.central.right.obj y.2) p

variable {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}

/-- The data exhibiting `Z` as the product of centred bimodules `M : C ⟶ C₁` and `N : D ⟶ D₁`,
relative to a product `E` of `C` and `D` and a product `E₁` of `C₁` and `D₁`: a Deligne–Kelly
product of the underlying categories on which pairs act, and are centred, componentwise.

-/
structure CenteredBimoduleProduct (π : CentralAlgebraProduct πA πB C D E)
    (π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁) (M : CenteredBimodule C C₁)
    (N : CenteredBimodule D D₁) (Z : CenteredBimodule E E₁) where
  /-- The functor on pairs. -/
  box : M.carrier × N.carrier ⥤ Z.carrier
  /-- It is a Deligne–Kelly product. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k (Functor.curry.obj box)
  /-- A pair acts from the left componentwise. -/
  leftIso (p : C.carrier × D.carrier) (m : M.carrier) (n : N.carrier) :
    π.box.obj p ⊙ₗ box.obj (m, n) ≅ box.obj (p.1 ⊙ₗ m, p.2 ⊙ₗ n)
  /-- A pair acts from the right componentwise. -/
  rightIso (m : M.carrier) (n : N.carrier) (q : C₁.carrier × D₁.carrier) :
    box.obj (m, n) ⊙ᵣ π₁.box.obj q ≅ box.obj (m ⊙ᵣ q.1, n ⊙ᵣ q.2)
  leftIso_naturality {p p' : C.carrier × D.carrier} (f : p ⟶ p') {m m' : M.carrier}
      (g : m ⟶ m') {n n' : N.carrier} (h : n ⟶ n') :
    (π.box.map f ⊙ₗₘ box.map (g ×ₘ h)) ≫ (leftIso p' m' n').hom =
      (leftIso p m n).hom ≫ box.map ((f.1 ⊙ₗₘ g) ×ₘ (f.2 ⊙ₗₘ h))
  rightIso_naturality {m m' : M.carrier} (g : m ⟶ m') {n n' : N.carrier} (h : n ⟶ n')
      {q q' : C₁.carrier × D₁.carrier} (f : q ⟶ q') :
    (box.map (g ×ₘ h) ⊙ᵣₘ π₁.box.map f) ≫ (rightIso m' n' q').hom =
      (rightIso m n q).hom ≫ box.map ((g ⊙ᵣₘ f.1) ×ₘ (h ⊙ᵣₘ f.2))
  leftIso_assoc (p p' : C.carrier × D.carrier) (m : M.carrier) (n : N.carrier) :
    (leftIso (p ⊗ p') m n).hom ≫ box.map ((MonoidalLeftAction.actionAssocIso p.1 p'.1 m).hom ×ₘ
        (MonoidalLeftAction.actionAssocIso p.2 p'.2 n).hom) =
      δ π.box p p' ⊵ₗ _ ≫
        (MonoidalLeftAction.actionAssocIso (π.box.obj p) (π.box.obj p') _).hom ≫
          π.box.obj p ⊴ₗ (leftIso p' m n).hom ≫ (leftIso p _ _).hom
  rightIso_assoc (m : M.carrier) (n : N.carrier) (q q' : C₁.carrier × D₁.carrier) :
    (rightIso m n (q ⊗ q')).hom ≫
        box.map ((MonoidalRightAction.actionAssocIso m q.1 q'.1).hom ×ₘ
          (MonoidalRightAction.actionAssocIso n q.2 q'.2).hom) =
      _ ⊴ᵣ δ π₁.box q q' ≫
        (MonoidalRightAction.actionAssocIso _ (π₁.box.obj q) (π₁.box.obj q')).hom ≫
          (rightIso m n q).hom ⊵ᵣ π₁.box.obj q' ≫ (rightIso _ _ q').hom
  leftIso_unit (m : M.carrier) (n : N.carrier) :
    (leftIso (𝟙_ _) m n).hom ≫ box.map ((MonoidalLeftAction.actionUnitIso m).hom ×ₘ
        (MonoidalLeftAction.actionUnitIso n).hom) =
      η π.box ⊵ₗ _ ≫ (MonoidalLeftAction.actionUnitIso _).hom
  rightIso_unit (m : M.carrier) (n : N.carrier) :
    (rightIso m n (𝟙_ _)).hom ≫ box.map ((MonoidalRightAction.actionUnitIso m).hom ×ₘ
        (MonoidalRightAction.actionUnitIso n).hom) =
      _ ⊴ᵣ η π₁.box ≫ (MonoidalRightAction.actionUnitIso _).hom
  /-- The two componentwise actions commute. -/
  leftIso_rightIso (p : C.carrier × D.carrier) (m : M.carrier) (n : N.carrier)
      (q : C₁.carrier × D₁.carrier) :
    (leftIso p m n).hom ⊵ᵣ π₁.box.obj q ≫ (rightIso _ _ q).hom ≫
        box.map ((BimoduleCategory.middle k p.1 m q.1).hom ×ₘ
          (BimoduleCategory.middle k p.2 n q.2).hom) =
      (BimoduleCategory.middle k (π.box.obj p) _ (π₁.box.obj q)).hom ≫
        π.box.obj p ⊴ₗ (rightIso m n q).hom ≫ (leftIso p _ _).hom
  /-- The centred structure for the first product is componentwise. -/
  centeredLeft (x : A.carrier × A'.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredLeft.iso (πA.box.obj x) (box.obj (m, n))).hom ≫ _ ⊴ᵣ π₁.leftIso.hom.app x ≫
        (rightIso m n ((C₁.central.left.obj x.1).1, (D₁.central.left.obj x.2).1)).hom =
      π.leftIso.hom.app x ⊵ₗ _ ≫
        (leftIso ((C.central.left.obj x.1).1, (D.central.left.obj x.2).1) m n).hom ≫
          box.map ((M.centeredLeft.iso x.1 m).hom ×ₘ (N.centeredLeft.iso x.2 n).hom)
  /-- The centred structure for the reverse of the second product is componentwise. -/
  centeredRight (y : B.carrier × B'.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredRight.iso (πB.box.obj y) (box.obj (m, n))).hom ≫ _ ⊴ᵣ π₁.rightIso.hom.app y ≫
        (rightIso m n ((C₁.central.right.obj y.1).1, (D₁.central.right.obj y.2).1)).hom =
      π.rightIso.hom.app y ⊵ₗ _ ≫
        (leftIso ((C.central.right.obj y.1).1, (D.central.right.obj y.2).1) m n).hom ≫
          box.map ((M.centeredRight.iso y.1 m).hom ×ₘ (N.centeredRight.iso y.2 n).hom)

end Canon
