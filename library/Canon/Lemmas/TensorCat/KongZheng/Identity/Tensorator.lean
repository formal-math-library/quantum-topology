/-
The tensorator of the canonical functor to the centre of the bimodule endofunctors, objectwise.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.TensorCat.BimoduleEndCentre

/-!
# The tensorator of `(a, b) ↦ (a ⊙ₗ -) ⊙ᵣ b`, objectwise

For the two central objects given by `(a, b)` and `(a', b')`, the composite
`(a ⊙ₗ ((a' ⊙ₗ m) ⊙ᵣ b')) ⊙ᵣ b` is brought to `((a ⊗ a') ⊙ₗ m) ⊙ᵣ (b ⊗ b')` by the associators
and one braiding of `b'` past `b`.

* `TensorCat.FinBimodCat.μ_toMonoidalOpposite_oppositeEndCentreFunctor_app`.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- A morphism whiskered under two factors moves past an exchange of those factors. -/
theorem actionHomLeft_exchange {Q X Y : M.carrier} {p p' : D.carrier} (c : p' ⊗ p ⟶ p ⊗ p')
    (h : Q ⟶ X) (f : X ⟶ Y) :
    (h ⊵ᵣ p') ⊵ᵣ p ≫ (αᵣ X p' p).inv ≫ X ⊴ᵣ c ≫ (αᵣ X p p').hom ≫ (f ⊵ᵣ p) ⊵ᵣ p' ≫
        (αᵣ Y p p').inv =
      ((h ≫ f) ⊵ᵣ p') ⊵ᵣ p ≫ (αᵣ Y p' p).inv ≫ Y ⊴ᵣ c := by
  rw [show (αᵣ X p p').hom ≫ (f ⊵ᵣ p) ⊵ᵣ p' ≫ (αᵣ Y p p').inv = f ⊵ᵣ (p ⊗ p') by simp,
    MonoidalRightAction.action_exchange]
  simp

variable (a a' : Center C.carrier) (b b' : Center D.carrier) (m : M.carrier)

/-- The tensorator of the canonical functor in the convention `F ⊗ G = G ∘ F`. -/
theorem μ_oppositeEndCentreFunctor_app :
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (Functor.LaxMonoidal.μ M.oppositeEndCentreFunctor (a, b) (a', b')))).1.app m =
      (BimoduleCategory.middleAssocIso a'.1 (a.1 ⊙ₗ m) b.1).inv ⊵ᵣ b'.1 ≫
        (((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m) ⊵ᵣ b.1) ⊵ᵣ b'.1 ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b.1 b'.1).inv := by
  change (((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
      (tensorμ (M.leftCentreFunctor.obj a) (M.rightCentreFunctor.obj b)
        (M.leftCentreFunctor.obj a') (M.rightCentreFunctor.obj b') ≫
        (Functor.LaxMonoidal.μ M.leftCentreFunctor a a' ⊗ₘ
          Functor.LaxMonoidal.μ M.rightCentreFunctor b b'))))).1.app m = _
  simp only [tensorμ, MonoidalCategory.tensorHom_def, Functor.map_comp,
    DrinfeldCenter.forget_map_associator_inv, DrinfeldCenter.forget_map_associator_hom,
    DrinfeldCenter.forget_map_whiskerLeft, DrinfeldCenter.forget_map_whiskerRight,
    DrinfeldCenter.forget_map_braiding_hom, oppositeEndCat.toHom]
  change (𝟙 _ ≫ 𝟙 _ ≫ (BimoduleCategory.middleAssocIso a'.1 (a.1 ⊙ₗ m) b.1).inv ⊵ᵣ b'.1 ≫
      𝟙 _ ≫ 𝟙 _) ≫ (((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m) ⊵ᵣ b.1) ⊵ᵣ b'.1 ≫
        (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b.1 b'.1).inv = _
  simp only [Category.id_comp, Category.comp_id]

/-- The inverse of the half-braiding of the central object of `(a, b)` at a bimodule functor:
the two inverse lineators. -/
theorem halfBraiding_oppositeEndCentreFunctor_inv_app (G : M.oppositeEndCat) :
    ((oppositeEndCat.toHom M).map
        (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj (a, b)) G).inv).1.app m =
      μₗ ((oppositeEndCat.toHom M).obj G).toFunctor a.1 m ⊵ᵣ b.1 ≫
        μᵣ ((oppositeEndCat.toHom M).obj G).toFunctor (a.1 ⊙ₗ m) b.1 := by
  have h : (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj (a, b)) G) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (DrinfeldCenter.halfBraiding (M.rightCentreFunctor.obj b) G) ≪≫
        (α_ _ _ _).symm ≪≫
          whiskerRightIso (DrinfeldCenter.halfBraiding (M.leftCentreFunctor.obj a) G) _ ≪≫
            α_ _ _ _ :=
    Iso.ext (DrinfeldCenter.halfBraiding_tensorObj (M.leftCentreFunctor.obj a)
      (M.rightCentreFunctor.obj b) G)
  rw [h]
  change ((((𝟙 _ ≫ μₗ ((oppositeEndCat.toHom M).obj G).toFunctor a.1 m ⊵ᵣ b.1) ≫ 𝟙 _) ≫
      μᵣ ((oppositeEndCat.toHom M).obj G).toFunctor (a.1 ⊙ₗ m) b.1) ≫ 𝟙 _) = _
  simp

/-- The tensorator of the canonical functor followed by `toMonoidalOpposite`: the braiding used
is that of `b'` past `b`. -/
theorem μ_toMonoidalOpposite_oppositeEndCentreFunctor_app :
    ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
        (Functor.LaxMonoidal.μ (M.oppositeEndCentreFunctor ⋙
          DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat) (a, b) (a', b')))).1.app m =
      (BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m) b'.1).inv ⊵ᵣ b.1 ≫
        ((αₗ a.1 a'.1 m).inv ⊵ᵣ b'.1) ⊵ᵣ b.1 ≫ (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b'.1 b.1).inv ≫
          ((a.1 ⊗ a'.1) ⊙ₗ m) ⊴ᵣ (b'.2.β b.1).hom := by
  have hX : (DrinfeldCenter.forget M.oppositeEndCat).map
      (β_ (M.oppositeEndCentreFunctor.obj (a, b)) (M.oppositeEndCentreFunctor.obj (a', b'))).inv =
      (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj (a, b))
        ((DrinfeldCenter.forget M.oppositeEndCat).obj
          (M.oppositeEndCentreFunctor.obj (a', b')))).inv :=
    DrinfeldCenter.forget_map_braiding_inv _ _
  change (𝟙 _ ≫ ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget M.oppositeEndCat).map
      (β_ (M.oppositeEndCentreFunctor.obj (a, b))
        (M.oppositeEndCentreFunctor.obj (a', b'))).inv)).1.app m) ≫
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (Functor.LaxMonoidal.μ M.oppositeEndCentreFunctor (a, b) (a', b')))).1.app m = _
  erw [Category.id_comp]
  rw [hX]
  refine (congrArg₂ (· ≫ ·) (halfBraiding_oppositeEndCentreFunctor_inv_app M a b m _)
    (μ_oppositeEndCentreFunctor_app M a a' b b' m)).trans ?_
  change (((BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m) b'.1).inv ≫
        ((αₗ a.1 a'.1 m).inv ≫ (a'.2.β a.1).inv ⊵ₗ m ≫ (αₗ a'.1 a.1 m).hom) ⊵ᵣ b'.1) ⊵ᵣ b.1 ≫
      ((αᵣ (a'.1 ⊙ₗ (a.1 ⊙ₗ m)) b'.1 b.1).inv ≫
        (a'.1 ⊙ₗ (a.1 ⊙ₗ m)) ⊴ᵣ (b'.2.β b.1).hom ≫ (αᵣ (a'.1 ⊙ₗ (a.1 ⊙ₗ m)) b.1 b'.1).hom) ≫
        (BimoduleCategory.middleAssocIso a'.1 (a.1 ⊙ₗ m) b.1).hom ⊵ᵣ b'.1) ≫
      (BimoduleCategory.middleAssocIso a'.1 (a.1 ⊙ₗ m) b.1).inv ⊵ᵣ b'.1 ≫
        (((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m) ⊵ᵣ b.1) ⊵ᵣ b'.1 ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b.1 b'.1).inv = _
  have hf : (αₗ a.1 a'.1 m).inv ≫ (a'.2.β a.1).inv ⊵ₗ m ≫ (αₗ a'.1 a.1 m).hom ≫
      (αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m = (αₗ a.1 a'.1 m).inv := by simp
  refine Eq.trans (b := (BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m) b'.1).inv ⊵ᵣ b.1 ≫
    (((αₗ a.1 a'.1 m).inv ≫ (a'.2.β a.1).inv ⊵ₗ m ≫ (αₗ a'.1 a.1 m).hom) ⊵ᵣ b'.1) ⊵ᵣ b.1 ≫
      (αᵣ (a'.1 ⊙ₗ (a.1 ⊙ₗ m)) b'.1 b.1).inv ≫
        (a'.1 ⊙ₗ (a.1 ⊙ₗ m)) ⊴ᵣ (b'.2.β b.1).hom ≫
          (αᵣ (a'.1 ⊙ₗ (a.1 ⊙ₗ m)) b.1 b'.1).hom ≫
            (((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m) ⊵ᵣ b.1) ⊵ᵣ b'.1 ≫
              (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b.1 b'.1).inv) ?_ ?_
  · simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      MonoidalRightAction.hom_inv_actionHomLeft_assoc]
  · rw [actionHomLeft_exchange]
    simp only [Category.assoc, hf]

/-- The tensorator of the canonical functor: the associators and the inverse of the half-braiding
of `b` at `b'`. -/
theorem μ_endCentreFunctor_app :
    ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
        (Functor.LaxMonoidal.μ M.endCentreFunctor (a, b) (a', b')))).1.app m =
      (BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m) b'.1).inv ⊵ᵣ b.1 ≫
        ((αₗ a.1 a'.1 m).inv ⊵ᵣ b'.1) ⊵ᵣ b.1 ≫ (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b'.1 b.1).inv ≫
          ((a.1 ⊗ a'.1) ⊙ₗ m) ⊴ᵣ (b.2.β b'.1).inv := by
  let T := (β_ (b : DrinfeldCenter D.carrier) b' ≪≫ β_ (b' : DrinfeldCenter D.carrier) b).inv
  have hmap : ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (M.endCentreFunctor.map (Prod.mkHom (𝟙 ((a : DrinfeldCenter C.carrier) ⊗ a')) T)))).1.app m =
      ((a.1 ⊗ a'.1) ⊙ₗ m) ⊴ᵣ (DrinfeldCenter.forget D.carrier).map T := by
    change ((𝟙 (a.1 ⊗ a'.1)) ⊵ₗ m) ⊵ᵣ (b.1 ⊗ b'.1) ≫
      ((a.1 ⊗ a'.1) ⊙ₗ m) ⊴ᵣ (DrinfeldCenter.forget D.carrier).map T = _
    simp
    rfl
  change ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (Functor.LaxMonoidal.μ (M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat)
          (a, b) (a', b') ≫
        M.endCentreFunctor.map (Prod.mkHom (𝟙 ((a : DrinfeldCenter C.carrier) ⊗ a')) T)))).1.app m =
    _
  erw [Functor.map_comp]
  change ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (Functor.LaxMonoidal.μ (M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat)
        (a, b) (a', b')))).1.app m ≫ _ = _
  rw [M.μ_toMonoidalOpposite_oppositeEndCentreFunctor_app a a' b b' m]
  erw [hmap]
  have hT : (b'.2.β b.1).hom ≫ (DrinfeldCenter.forget D.carrier).map T = (b.2.β b'.1).inv := by
    have h₁ := DrinfeldCenter.forget_map_braiding_inv (b : DrinfeldCenter D.carrier) b'
    have h₂ := DrinfeldCenter.forget_map_braiding_inv (b' : DrinfeldCenter D.carrier) b
    refine (congrArg ((b'.2.β b.1).hom ≫ ·) ((Functor.map_comp _ (β_ (b' : DrinfeldCenter D.carrier) b).inv
      (β_ (b : DrinfeldCenter D.carrier) b').inv).trans (congrArg₂ (· ≫ ·) h₂ h₁))).trans ?_
    exact Iso.hom_inv_id_assoc _ _
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))))
  exact (MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans
    (congrArg (((a.1 ⊗ a'.1) ⊙ₗ m) ⊴ᵣ ·) hT)

/-- The unit constraint of the canonical functor: the inverse unit constraints of the two
actions. -/
theorem ε_endCentreFunctor_app (m : M.carrier) :
    ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
        (Functor.LaxMonoidal.ε M.endCentreFunctor))).1.app m =
      (λₗ m).inv ≫ (ρᵣ (𝟙_ C.carrier ⊙ₗ m)).inv := by
  have h : ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget M.oppositeEndCat).map
      (Functor.LaxMonoidal.ε M.oppositeEndCentreFunctor))).1.app m =
      (λₗ m).inv ≫ (ρᵣ (𝟙_ C.carrier ⊙ₗ m)).inv := by
    change ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget M.oppositeEndCat).map
      ((λ_ (𝟙_ (DrinfeldCenter M.oppositeEndCat))).inv ≫
        (Functor.LaxMonoidal.ε M.leftCentreFunctor ⊗ₘ
          Functor.LaxMonoidal.ε M.rightCentreFunctor)))).1.app m = _
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_leftUnitor_inv,
      MonoidalCategory.tensorHom_def, DrinfeldCenter.forget_map_whiskerLeft,
      DrinfeldCenter.forget_map_whiskerRight, oppositeEndCat.toHom]
    change 𝟙 m ≫ (λₗ m).inv ≫ (ρᵣ (𝟙_ C.carrier ⊙ₗ m)).inv = _
    rw [Category.id_comp]
  change (𝟙 m ≫ ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget M.oppositeEndCat).map
      (Functor.LaxMonoidal.ε M.oppositeEndCentreFunctor))).1.app m) ≫
    ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map (M.endCentreFunctor.map
      (Prod.mkHom (𝟙 (𝟙_ (DrinfeldCenter C.carrier)))
        (𝟙 (𝟙_ (DrinfeldCenter D.carrier)) ≫ 𝟙 _))))).1.app m = _
  refine (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans h) (?_ : _ = 𝟙 _)).trans
    (Category.comp_id _)
  rw [Category.comp_id]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

end TensorCat.FinBimodCat
