import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Lemmas.Category.Center.TensorLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullbackMap

/-!
# Translates of a balanced functor by pairs of objects of two central algebras

For a balanced functor `U` on a `B`-`E`- and an `A`-`B`-central algebra, the bifunctors
`(c', d') ↦ U (c ⊗ c', d ⊗ d')` and `(c', d') ↦ U (c' ⊗ c, d' ⊗ d)` are balanced, by the
associators and the half-braidings of `B`, functorially in the pair `(c, d)`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxRightLinear
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace AlgebraComposite

/-- The right action of the middle category on the first algebra. -/
@[instance_reducible]
noncomputable def rightAction (C : CentralAlgebra A B) : MonoidalRightAction B.carrier C.carrier :=
  restrictRightAction C.rightFunctor C.carrier

/-- The left action of the middle category on the second algebra. -/
@[instance_reducible]
noncomputable def leftAction (D : CentralAlgebra B E) : MonoidalLeftAction B.carrier D.carrier :=
  restrictLeftAction D.leftFunctor D.carrier

attribute [local instance] rightAction leftAction

/-- Tensoring on the left in the first algebra is linear for the middle category. -/
@[instance_reducible]
noncomputable def tensorLeftLinearC (C : CentralAlgebra A B) (c : C.carrier) :
    (tensorLeft c).RightLinear B.carrier :=
  tensorLeftRightLinearAlong C.rightFunctor c

/-- Tensoring on the right in the first algebra is linear for the middle category. -/
@[instance_reducible]
noncomputable def tensorRightLinearC (C : CentralAlgebra A B) (c : C.carrier) :
    (tensorRight c).RightLinear B.carrier :=
  tensorRightRightLinearCrossing C.central.right c

/-- Tensoring on the left in the second algebra is linear for the middle category. -/
@[instance_reducible]
noncomputable def tensorLeftLinearD (D : CentralAlgebra B E) (d : D.carrier) :
    (tensorLeft d).LeftLinear B.carrier :=
  tensorLeftLeftLinearCrossing D.central.left d

/-- Tensoring on the right in the second algebra is linear for the middle category. -/
@[instance_reducible]
noncomputable def tensorRightLinearD (D : CentralAlgebra B E) (d : D.carrier) :
    (tensorRight d).LeftLinear B.carrier :=
  tensorRightLeftLinearAlong D.leftFunctor d

attribute [local instance] tensorLeftLinearC tensorRightLinearC tensorLeftLinearD tensorRightLinearD

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E}
  {P : PresentableLinearCategory.{w, v, u} k}
  (U : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier)

/-- The balanced functor `(c', d') ↦ U (c ⊗ c', d ⊗ d')`. -/
noncomputable def leftTensor (x : C.carrier × D.carrier) :
    BalancedFunctor k B.carrier C.carrier D.carrier P.carrier :=
  U.pullback (tensorLeft x.1) (tensorLeft x.2)
    ((C.isCocontinuousLinear_tensorLeft x.1).isRightExactLinear k)
    ((D.isCocontinuousLinear_tensorLeft x.2).isRightExactLinear k)

/-- The balanced functor `(c', d') ↦ U (c' ⊗ c, d' ⊗ d)`. -/
noncomputable def rightTensor (y : C.carrier × D.carrier) :
    BalancedFunctor k B.carrier C.carrier D.carrier P.carrier :=
  U.pullback (tensorRight y.1) (tensorRight y.2)
    ((C.isCocontinuousLinear_tensorRight y.1).isRightExactLinear k)
    ((D.isCocontinuousLinear_tensorRight y.2).isRightExactLinear k)

/-- A morphism of pairs acts between translates from the left. -/
noncomputable def leftTensorMap {x x' : C.carrier × D.carrier} (h : x ⟶ x') :
    leftTensor U x ⟶ leftTensor U x' :=
  U.pullbackMap _ _ _ _ ((tensoringLeft C.carrier).map h.1) ((tensoringLeft D.carrier).map h.2)
    (fun m a ↦ by
      change h.1 ▷ (m ⊗ C.rightFunctor.obj a) ≫ (α_ x'.1 m (C.rightFunctor.obj a)).inv =
        (α_ x.1 m (C.rightFunctor.obj a)).inv ≫ (h.1 ▷ m) ▷ C.rightFunctor.obj a
      simp)
    (fun a n ↦ by
      have := crossSquare (D := D) a n h.2
      exact this)
where
  crossSquare {D : CentralAlgebra B E} (a : B.carrier) (n : D.carrier) {d d' : D.carrier}
      (g : d ⟶ d') : (D.central.left.obj a).1 ◁ (g ▷ n) ≫ ((α_ (D.central.left.obj a).1 d' n).inv ≫
        ((D.central.left.obj a).2.β d').hom ▷ n ≫ (α_ d' (D.central.left.obj a).1 n).hom) =
      ((α_ (D.central.left.obj a).1 d n).inv ≫ ((D.central.left.obj a).2.β d).hom ▷ n ≫
        (α_ d (D.central.left.obj a).1 n).hom) ≫ g ▷ ((D.central.left.obj a).1 ⊗ n) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      (D.central.left.obj a).2.naturality]
    simp

/-- A morphism of pairs acts between translates from the right. -/
noncomputable def rightTensorMap {y y' : C.carrier × D.carrier} (h : y ⟶ y') :
    rightTensor U y ⟶ rightTensor U y' :=
  U.pullbackMap _ _ _ _ ((tensoringRight C.carrier).map h.1) ((tensoringRight D.carrier).map h.2)
    (fun m a ↦ by
      have e := crossSquare (C := C) a m h.1
      change (m ⊗ (C.central.right.obj a).1) ◁ h.1 ≫ ((α_ m (C.central.right.obj a).1 y'.1).hom ≫
          m ◁ ((C.central.right.obj a).2.β y'.1).hom) ≫
            (α_ m y'.1 (C.central.right.obj a).1).inv =
        (((α_ m (C.central.right.obj a).1 y.1).hom ≫ m ◁ ((C.central.right.obj a).2.β y.1).hom) ≫
          (α_ m y.1 (C.central.right.obj a).1).inv) ≫ (m ◁ h.1) ▷ (C.central.right.obj a).1
      simpa using e)
    (fun a n ↦ by
      change D.leftFunctor.obj a ◁ (n ◁ h.2) ≫ (α_ (D.leftFunctor.obj a) n y'.2).inv =
        (α_ (D.leftFunctor.obj a) n y.2).inv ≫ (D.leftFunctor.obj a ⊗ n) ◁ h.2
      simp)
where
  crossSquare {C : CentralAlgebra A B} (a : B.carrier) (m : C.carrier) {c c' : C.carrier}
      (f : c ⟶ c') : (m ⊗ (C.central.right.obj a).1) ◁ f ≫
        ((α_ m (C.central.right.obj a).1 c').hom ≫ m ◁ ((C.central.right.obj a).2.β c').hom ≫
          (α_ m c' (C.central.right.obj a).1).inv) =
      ((α_ m (C.central.right.obj a).1 c).hom ≫ m ◁ ((C.central.right.obj a).2.β c).hom ≫
        (α_ m c (C.central.right.obj a).1).inv) ≫ (m ◁ f) ▷ (C.central.right.obj a).1 := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      (C.central.right.obj a).2.naturality]
    simp

/-- On pairs, the action of a morphism on translates from the left is its tensor product. -/
theorem leftTensorMap_app {x x' : C.carrier × D.carrier} (h : x ⟶ x') (m : C.carrier)
    (n : D.carrier) : ((leftTensorMap U h).toNatTrans.app m).app n =
      (U.toFunctor.map (h.1 ▷ m)).app (x.2 ⊗ n) ≫ (U.toFunctor.obj (x'.1 ⊗ m)).map (h.2 ▷ n) :=
  rfl

/-- Tensoring a composite of pairs of morphisms with a pair is composing the tensored ones. -/
theorem map_whiskerRight_comp {c c' c'' : C.carrier} (f : c ⟶ c') (g : c' ⟶ c'')
    {d d' d'' : D.carrier} (p : d ⟶ d') (q : d' ⟶ d'') (m : C.carrier) (n : D.carrier) :
    (U.toFunctor.map ((f ≫ g) ▷ m)).app (d ⊗ n) ≫
        (U.toFunctor.obj (c'' ⊗ m)).map ((p ≫ q) ▷ n) =
      ((U.toFunctor.map (f ▷ m)).app (d ⊗ n) ≫ (U.toFunctor.obj (c' ⊗ m)).map (p ▷ n)) ≫
        (U.toFunctor.map (g ▷ m)).app (d' ⊗ n) ≫ (U.toFunctor.obj (c'' ⊗ m)).map (q ▷ n) := by
  simp

/-- Translates from the left, functorially in the pair. -/
noncomputable def leftTensorFunctor (hU : IsCocontinuousBilinear k U.toFunctor) :
    C.carrier × D.carrier ⥤
      CocontinuousBalancedFunctor k B.carrier C.carrier D.carrier P.carrier where
  obj x := ⟨leftTensor U x,
    ⟨fun m ↦ (D.isCocontinuousLinear_tensorLeft x.2).comp (hU.cocontinuousLinear_left _),
      fun n ↦ (C.isCocontinuousLinear_tensorLeft x.1).comp (hU.cocontinuousLinear_right _)⟩⟩
  map h := ObjectProperty.homMk (leftTensorMap U h)
  map_id x := ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext (by
    ext m n
    change ((leftTensorMap U (𝟙 x)).toNatTrans.app m).app n = 𝟙 _
    simp [leftTensorMap_app]
    rfl))
  map_comp {x y z} f g := ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext (by
    ext m n
    exact map_whiskerRight_comp U f.1 g.1 f.2 g.2 m n))

end AlgebraComposite

end Canon
