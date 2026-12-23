/-
Tensor products of 2-cells with identities.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# Tensor products of 2-cells with identities

The tensor product of a 2-cell between composites with identities of another object, written between
composites of tensor products. If the composites end in an identity, it can be left out.

* `TensorAssociator.tensorIso33_left`, `TensorAssociator.tensorIso33_right`: for composites of three
  1-cells.
* `TensorAssociator.tensorIso13_left`, `TensorAssociator.tensorIso13_right`: for a 1-cell and a
  composite of three.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorAssociator

variable {B : Type u} [Bicategory.{w, v} B]

theorem _root_.CategoryTheory.Pseudofunctor.map₂_comp_rightUnitor {A : Type u₁}
    [Bicategory.{w₁, v₁} A] (F : A ⥤ᵖ B) {a b c : A} {x : a ⟶ b} {y : b ⟶ c} {z : a ⟶ c}
    (η : x ≫ y ⟶ z) :
    F.map x ◁ (F.mapComp y (𝟙 c)).inv ≫ (F.mapComp x (y ≫ 𝟙 c)).inv ≫
        F.map₂ (x ◁ (ρ_ y).hom ≫ η) =
      F.map x ◁ (F.map y ◁ (F.mapId c).hom ≫ (ρ_ _).hom) ≫ (F.mapComp x y).inv ≫ F.map₂ η := by
  rw [F.map₂_comp, F.map₂_whisker_left, F.map₂_right_unitor]
  simp

variable (T : TensorAssociator B) {a b c b' c' e : B}

theorem tensorIso33_right {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c}
    (ω : y₁ ≫ y₂ ≫ y₃ ≅ x₁ ≫ x₂) :
    (T.tensorIso33 (ω ≪≫ (whiskerLeftIso x₁ (ρ_ x₂)).symm).symm
        (Iso.refl (𝟙 e ≫ 𝟙 e ≫ 𝟙 e))).hom =
      T.tensorHom x₁ (𝟙 e) ◁ (T.tensorHom x₂ (𝟙 e) ◁ (T.tensorIdIso c e).hom ≫ (ρ_ _).hom) ≫
        (T.tensorIso3 ω (whiskerLeftIso (𝟙 e) (λ_ (𝟙 e)))).inv := by
  have h := T.tensor.map₂_comp_rightUnitor (x := x₁ ×ₘ 𝟙 e) (y := x₂ ×ₘ 𝟙 e)
    (z := (y₁ ×ₘ 𝟙 e) ≫ (y₂ ×ₘ 𝟙 e) ≫ (y₃ ×ₘ 𝟙 e)) (ω.inv ×ₘ 𝟙 e ◁ (λ_ (𝟙 e)).inv)
  have h' : (x₁ ×ₘ 𝟙 e) ◁ (ρ_ (x₂ ×ₘ 𝟙 e)).hom ≫ (ω.inv ×ₘ 𝟙 e ◁ (λ_ (𝟙 e)).inv) =
      (x₁ ◁ (ρ_ x₂).hom ≫ ω.inv ×ₘ 𝟙 (𝟙 e ≫ 𝟙 e ≫ 𝟙 e)) :=
    Prod.ext rfl (show 𝟙 e ◁ (ρ_ (𝟙 e)).hom ≫ 𝟙 e ◁ (λ_ (𝟙 e)).inv = 𝟙 _ by bicategory)
  rw [h'] at h
  refine Eq.trans ?_ ((congrArg (· ≫ (T.tensor.mapComp (y₁ ×ₘ 𝟙 e) (y₂ ≫ y₃ ×ₘ 𝟙 e ≫ 𝟙 e)).hom ≫
    T.tensorHom y₁ (𝟙 e) ◁ (T.tensor.mapComp (y₂ ×ₘ 𝟙 e) (y₃ ×ₘ 𝟙 e)).hom) h).trans ?_)
  · simp only [Category.assoc]
    rfl
  · simp only [Category.assoc, tensorIso3, Iso.trans_inv]
    rfl

theorem tensorIso33_left {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c}
    (ω : y₁ ≫ y₂ ≫ y₃ ≅ x₁ ≫ x₂) :
    (T.tensorIso33 (Iso.refl (𝟙 e ≫ 𝟙 e ≫ 𝟙 e))
        (ω ≪≫ (whiskerLeftIso x₁ (ρ_ x₂)).symm).symm).hom =
      T.tensorHom (𝟙 e) x₁ ◁ (T.tensorHom (𝟙 e) x₂ ◁ (T.tensorIdIso e c).hom ≫ (ρ_ _).hom) ≫
        (T.tensorIso3 (whiskerLeftIso (𝟙 e) (λ_ (𝟙 e))) ω).inv := by
  have h := T.tensor.map₂_comp_rightUnitor (x := 𝟙 e ×ₘ x₁) (y := 𝟙 e ×ₘ x₂)
    (z := (𝟙 e ×ₘ y₁) ≫ (𝟙 e ×ₘ y₂) ≫ (𝟙 e ×ₘ y₃)) (𝟙 e ◁ (λ_ (𝟙 e)).inv ×ₘ ω.inv)
  have h' : (𝟙 e ×ₘ x₁) ◁ (ρ_ (𝟙 e ×ₘ x₂)).hom ≫ (𝟙 e ◁ (λ_ (𝟙 e)).inv ×ₘ ω.inv) =
      (𝟙 (𝟙 e ≫ 𝟙 e ≫ 𝟙 e) ×ₘ x₁ ◁ (ρ_ x₂).hom ≫ ω.inv) :=
    Prod.ext (show 𝟙 e ◁ (ρ_ (𝟙 e)).hom ≫ 𝟙 e ◁ (λ_ (𝟙 e)).inv = 𝟙 _ by bicategory) rfl
  rw [h'] at h
  refine Eq.trans ?_ ((congrArg (· ≫ (T.tensor.mapComp (𝟙 e ×ₘ y₁) (𝟙 e ≫ 𝟙 e ×ₘ y₂ ≫ y₃)).hom ≫
    T.tensorHom (𝟙 e) y₁ ◁ (T.tensor.mapComp (𝟙 e ×ₘ y₂) (𝟙 e ×ₘ y₃)).hom) h).trans ?_)
  · simp only [Category.assoc]
    rfl
  · simp only [Category.assoc, tensorIso3, Iso.trans_inv]
    rfl

theorem tensorIso13_left {x : a ⟶ b} {y : b ⟶ c} {z : a ⟶ c} (γ : x ≫ y ≅ z) :
    (T.tensorIso13 (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm (whiskerLeftIso x (ρ_ y) ≪≫ γ).symm).inv =
      T.tensorHom (𝟙 e) x ◁ (T.tensorHom (𝟙 e) y ◁ (T.tensorIdIso e c).hom ≫ (ρ_ _).hom) ≫
        (tensorator T.tensor (𝟙 e) (𝟙 e) x y ≪≫ T.tensorHomIso (λ_ (𝟙 e)) γ).hom := by
  have h := T.tensor.map₂_comp_rightUnitor (x := 𝟙 e ×ₘ x) (y := 𝟙 e ×ₘ y) (z := 𝟙 e ×ₘ z)
    ((λ_ (𝟙 e)).hom ×ₘ γ.hom)
  have h' : (𝟙 e ×ₘ x) ◁ (ρ_ (𝟙 e ×ₘ y)).hom ≫ ((λ_ (𝟙 e)).hom ×ₘ γ.hom) =
      ((λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom ×ₘ x ◁ (ρ_ y).hom ≫ γ.hom) :=
    Prod.ext (show 𝟙 e ◁ (ρ_ (𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom =
      (λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom by bicategory) rfl
  rw [h'] at h
  exact (Category.assoc _ _ _).trans h

theorem tensorIso13_right {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ a} {t : b ⟶ a} (η : x ≫ t ≅ 𝟙 a)
    (δ : y ≫ z ≅ t) :
    (T.tensorIso13 (η.symm ≪≫ whiskerLeftIso x δ.symm) (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm).hom =
      (tensorator T.tensor x t (𝟙 e) (𝟙 e) ≪≫ T.tensorHomIso η (λ_ (𝟙 e))).inv ≫
        T.tensorHom x (𝟙 e) ◁
          (tensorator T.tensor y z (𝟙 e) (𝟙 e) ≪≫ T.tensorHomIso δ (λ_ (𝟙 e))).inv := by
  let D : (y ×ₘ 𝟙 e) ≫ (z ×ₘ 𝟙 e) ≅ (t ×ₘ 𝟙 e) := Iso.prod δ (λ_ (𝟙 e))
  have h : (η.inv ≫ x ◁ δ.inv ×ₘ (λ_ (𝟙 e)).inv ≫ (λ_ (𝟙 e ≫ 𝟙 e)).inv) =
      (η.inv ×ₘ (λ_ (𝟙 e)).inv) ≫ (x ×ₘ 𝟙 e) ◁ D.inv :=
    Prod.ext rfl (show (λ_ (𝟙 e)).inv ≫ (λ_ (𝟙 e ≫ 𝟙 e)).inv =
      (λ_ (𝟙 e)).inv ≫ 𝟙 e ◁ (λ_ (𝟙 e)).inv by bicategory)
  have h' := congrArg (fun θ => T.tensor.map₂ (f := 𝟙 a ×ₘ 𝟙 e)
    (g := (x ×ₘ 𝟙 e) ≫ (y ×ₘ 𝟙 e) ≫ (z ×ₘ 𝟙 e)) θ ≫
      (T.tensor.mapComp (x ×ₘ 𝟙 e) ((y ×ₘ 𝟙 e) ≫ (z ×ₘ 𝟙 e))).hom ≫
        T.tensorHom x (𝟙 e) ◁ (T.tensor.mapComp (y ×ₘ 𝟙 e) (z ×ₘ 𝟙 e)).hom) h
  rw [T.tensor.map₂_comp, T.tensor.map₂_whisker_left] at h'
  refine h'.trans ?_
  simp only [tensorator, tensorHomIso, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeft_comp,
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end CategoryTheory.Bicategory.TensorAssociator
