import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Tensorators of composites of several 1-morphisms

The tensorator is associative, and an exchange of two middle factors in a composite of four
tensor products is taken through the tensorators.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

namespace SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]
  {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : B}

/-- The tensorator is associative. -/
theorem tensorComp_assoc (f₁ : a₁ ⟶ a₂) (g₁ : b₁ ⟶ b₂) (f₂ : a₂ ⟶ a₃) (g₂ : b₂ ⟶ b₃)
    (f₃ : a₃ ⟶ a₄) (g₃ : b₃ ⟶ b₄) :
    (tensorComp f₁ g₁ f₂ g₂).hom ▷ tensorHom f₃ g₃ ≫
        (tensorComp (f₁ ≫ f₂) (g₁ ≫ g₂) f₃ g₃).hom =
      (α_ _ _ _).hom ≫ tensorHom f₁ g₁ ◁ (tensorComp f₂ g₂ f₃ g₃).hom ≫
        (tensorComp f₁ g₁ (f₂ ≫ f₃) (g₂ ≫ g₃)).hom ≫
        tensorHom₂ (α_ f₁ f₂ f₃).inv (α_ g₁ g₂ g₃).inv := by
  have hA := tensor.map₂_associator (f₁ ×ₘ g₁ : (a₁, b₁) ⟶ (a₂, b₂)) (f₂ ×ₘ g₂) (f₃ ×ₘ g₃)
  have hA' : tensorHom₂ (α_ f₁ f₂ f₃).hom (α_ g₁ g₂ g₃).hom = _ := hA
  rw [← cancel_mono (tensorIso (α_ f₁ f₂ f₃) (α_ g₁ g₂ g₃)).hom]
  change _ ≫ tensorHom₂ (α_ f₁ f₂ f₃).hom (α_ g₁ g₂ g₃).hom =
    _ ≫ tensorHom₂ (α_ f₁ f₂ f₃).hom (α_ g₁ g₂ g₃).hom
  simp only [Category.assoc]
  rw [← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, hA']
  simp

/-- The tensorator of two composites of two, in the right bracketing. -/
theorem tensorComp_comp_comp (f₁ : a₁ ⟶ a₂) (g₁ : b₁ ⟶ b₂) (f₂ : a₂ ⟶ a₃) (g₂ : b₂ ⟶ b₃)
    (f₃ : a₃ ⟶ a₄) (g₃ : b₃ ⟶ b₄) (f₄ : a₄ ⟶ a₅) (g₄ : b₄ ⟶ b₅) :
    (tensorComp f₁ g₁ f₂ g₂).hom ▷ (tensorHom f₃ g₃ ≫ tensorHom f₄ g₄) ≫
        tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) ◁ (tensorComp f₃ g₃ f₄ g₄).hom ≫
        (tensorComp (f₁ ≫ f₂) (g₁ ≫ g₂) (f₃ ≫ f₄) (g₃ ≫ g₄)).hom =
      (α_ _ _ _).hom ≫ tensorHom f₁ g₁ ◁ (tensorHom f₂ g₂ ◁ (tensorComp f₃ g₃ f₄ g₄).hom ≫
          (tensorComp f₂ g₂ (f₃ ≫ f₄) (g₃ ≫ g₄)).hom) ≫
        (tensorComp f₁ g₁ (f₂ ≫ f₃ ≫ f₄) (g₂ ≫ g₃ ≫ g₄)).hom ≫
        tensorHom₂ (α_ f₁ f₂ (f₃ ≫ f₄)).inv (α_ g₁ g₂ (g₃ ≫ g₄)).inv := by
  rw [← whisker_exchange_assoc, tensorComp_assoc]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc]

/-- An exchange in a composite of three, taken through the tensorators. -/
theorem exchange_tensorComp {m n : B} (f₂ : a₁ ⟶ a₂) (g₂ : b₁ ⟶ b₂) (f₃ : a₂ ⟶ a₃) (g₃ : b₂ ⟶ b₃)
    (f₂' : a₁ ⟶ m) (g₂' : b₁ ⟶ n) (f₃' : m ⟶ a₃) (g₃' : n ⟶ b₃) (f₄ : a₃ ⟶ a₄) (g₄ : b₃ ⟶ b₄)
    (c : f₂ ≫ f₃ ≅ f₂' ≫ f₃') (d : g₂ ≫ g₃ ≅ g₂' ≫ g₃') :
    (tensorComp f₂ g₂ f₃ g₃ ≪≫ tensorIso c d ≪≫ (tensorComp f₂' g₂' f₃' g₃').symm).hom ▷
          tensorHom f₄ g₄ ≫ (α_ _ _ _).hom ≫
        tensorHom f₂' g₂' ◁ (tensorComp f₃' g₃' f₄ g₄).hom ≫
        (tensorComp f₂' g₂' (f₃' ≫ f₄) (g₃' ≫ g₄)).hom =
      (α_ _ _ _).hom ≫ tensorHom f₂ g₂ ◁ (tensorComp f₃ g₃ f₄ g₄).hom ≫
        (tensorComp f₂ g₂ (f₃ ≫ f₄) (g₃ ≫ g₄)).hom ≫
        tensorHom₂ ((α_ _ _ _).inv ≫ c.hom ▷ f₄ ≫ (α_ _ _ _).hom)
          ((α_ _ _ _).inv ≫ d.hom ▷ g₄ ≫ (α_ _ _ _).hom) := by
  have e₁ : (α_ _ _ _).hom ≫ tensorHom f₂' g₂' ◁ (tensorComp f₃' g₃' f₄ g₄).hom ≫
        (tensorComp f₂' g₂' (f₃' ≫ f₄) (g₃' ≫ g₄)).hom =
      (tensorComp f₂' g₂' f₃' g₃').hom ▷ tensorHom f₄ g₄ ≫
        (tensorComp (f₂' ≫ f₃') (g₂' ≫ g₃') f₄ g₄).hom ≫
        tensorHom₂ (α_ f₂' f₃' f₄).hom (α_ g₂' g₃' g₄).hom := by
    rw [← Category.assoc ((tensorComp f₂' g₂' f₃' g₃').hom ▷ _), tensorComp_assoc]
    simp only [Category.assoc, ← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id,
      HomFunctor.tensorHom₂_id, Category.comp_id]
  have h₀ := HomFunctor.tensorComp_natural c.hom d.hom (𝟙 f₄) (𝟙 g₄)
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h₀
  change ((tensorComp f₂ g₂ f₃ g₃).hom ≫ tensorHom₂ c.hom d.hom ≫
      (tensorComp f₂' g₂' f₃' g₃').inv) ▷ _ ≫ _ = _
  rw [e₁]
  simp only [comp_whiskerRight, Category.assoc]
  rw [inv_hom_whiskerRight_assoc, reassoc_of% h₀, ← HomFunctor.tensorHom₂_comp,
    reassoc_of% tensorComp_assoc, ← HomFunctor.tensorHom₂_comp]

/-- The two ways from four alternating factors to the tensor product of the composites. -/
theorem interchange_comp_comp {a a' a'' b b' b'' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (P : b ⟶ b')
    (Q : b' ⟶ b'') :
    ((α_ (tensorHom f (𝟙 b)) (tensorHom f' (𝟙 b)) (tensorHom (𝟙 a'') P)).inv ▷
          tensorHom (𝟙 a'') Q ≫ (α_ _ _ _).hom) ≫
        (compTensorRight f f' b).hom ▷ (tensorHom (𝟙 a'') P ≫ tensorHom (𝟙 a'') Q) ≫
        tensorHom (f ≫ f') (𝟙 b) ◁ (compTensorLeft a'' P Q).hom ≫
        (tensorComp (f ≫ f') (𝟙 b) (𝟙 a'') (P ≫ Q)).hom ≫
        tensorHom₂ (ρ_ (f ≫ f')).hom (λ_ (P ≫ Q)).hom =
      (tensorHom f (𝟙 b) ◁ (interchange f' P).hom) ▷ tensorHom (𝟙 a'') Q ≫
        ((α_ (tensorHom f (𝟙 b)) (tensorHom (𝟙 a') P) (tensorHom f' (𝟙 b'))).inv ▷
          tensorHom (𝟙 a'') Q ≫ (α_ _ _ _).hom) ≫
        ((tensorComp f (𝟙 b) (𝟙 a') P).hom ≫ tensorHom₂ (ρ_ f).hom (λ_ P).hom) ▷
          (tensorHom f' (𝟙 b') ≫ tensorHom (𝟙 a'') Q) ≫
        tensorHom f P ◁
          ((tensorComp f' (𝟙 b') (𝟙 a'') Q).hom ≫ tensorHom₂ (ρ_ f').hom (λ_ Q).hom) ≫
        (tensorComp f P f' Q).hom := by
  have hL := HomFunctor.tensorComp_natural (𝟙 (f ≫ f')) (λ_ (𝟙 b)).hom (λ_ (𝟙 a'')).hom
    (𝟙 (P ≫ Q))
  have hR := HomFunctor.tensorComp_natural (ρ_ f).hom (λ_ P).hom (ρ_ f').hom (λ_ Q).hom
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    at hL hR
  change _ ≫ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 b)).hom) ▷ _ ≫
    _ ◁ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 a'')).hom (𝟙 _)) ≫ _ = _
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc (tensorHom₂ (𝟙 (f ≫ f')) (λ_ (𝟙 b)).hom),
    reassoc_of% hL, reassoc_of% tensorComp_comp_comp,
    ← whisker_exchange_assoc (tensorHom₂ (ρ_ f).hom (λ_ P).hom), hR,
    reassoc_of% tensorComp_comp_comp]
  have pent : ∀ {p q r t s : B} (X : p ⟶ q) (Y : q ⟶ r) (Z : r ⟶ t) (W : t ⟶ s),
      (α_ X Y Z).inv ▷ W ≫ (α_ (X ≫ Y) Z W).hom ≫ (α_ X Y (Z ≫ W)).hom =
        (α_ X (Y ≫ Z) W).hom ≫ X ◁ (α_ Y Z W).hom := fun X Y Z W => by bicategory
  rw [reassoc_of% pent, reassoc_of% pent, associator_naturality_middle_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc]
  rw [exchange_tensorComp f' (𝟙 b) (𝟙 a'') P (𝟙 a') P f' (𝟙 b') (𝟙 a'') Q
    (ρ_ f' ≪≫ (λ_ f').symm) (λ_ P ≪≫ (ρ_ P).symm)]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  have hN := fun {X X' : a' ⟶ a''} {Y Y' : b ⟶ b''} (η : X ⟶ X') (θ : Y ⟶ Y') =>
    HomFunctor.tensorComp_natural (𝟙 f) (𝟙 (𝟙 b)) η θ
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp] at hN
  rw [reassoc_of% hN]
  simp only [← HomFunctor.tensorHom₂_comp, Iso.trans_hom, Iso.symm_hom]
  congr 5
  exact congrArg₂ tensorHom₂ (by bicategory) (by bicategory)

/-- An exchange in the second factor, followed by the interchange with the first, passes through
the tensorators. -/
theorem interchange_tensorPath {a a' b b' b'' b₁ : B} (f : a ⟶ a') (P : b ⟶ b') (Q' : b' ⟶ b'')
    (Qy : b ⟶ b₁) (P' : b₁ ⟶ b'') (e : P ≫ Q' ⟶ Qy ≫ P') :
    ((tensorComp f (𝟙 b) (𝟙 a') P).hom ≫ tensorHom₂ (ρ_ f).hom (λ_ P).hom) ▷
          tensorHom (𝟙 a') Q' ≫ (tensorComp f P (𝟙 a') Q').hom ≫
        tensorHom₂ ((ρ_ f).hom ≫ (λ_ f).inv) e ≫ (tensorComp (𝟙 a) Qy f P').inv =
      (α_ _ _ _).hom ≫
        tensorHom f (𝟙 b) ◁ ((compTensorLeft a' P Q').hom ≫ tensorHom₂ (𝟙 (𝟙 a')) e ≫
          (compTensorLeft a' Qy P').inv) ≫
        (α_ _ _ _).inv ≫ (interchange f Qy).hom ▷ tensorHom (𝟙 a') P' ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 a) Qy ◁
          ((tensorComp f (𝟙 b₁) (𝟙 a') P').hom ≫ tensorHom₂ (ρ_ f).hom (λ_ P').hom) := by
  have hN₁ := HomFunctor.tensorComp_natural (ρ_ f).hom (λ_ P).hom (𝟙 (𝟙 a')) (𝟙 Q')
  have hN₂ := HomFunctor.tensorComp_natural (𝟙 (𝟙 a)) (𝟙 Qy) (ρ_ f).hom (λ_ P').hom
  have hN₃ := fun {X X' : a' ⟶ a'} {Y Y' : b ⟶ b''} (η : X ⟶ X') (θ : Y ⟶ Y') =>
    HomFunctor.tensorComp_natural (𝟙 f) (𝟙 (𝟙 b)) η θ
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id] at hN₁ hN₂ hN₃
  have hX : ((compTensorLeft a' P Q').hom ≫ tensorHom₂ (𝟙 (𝟙 a')) e ≫
        (compTensorLeft a' Qy P').inv) ≫ (tensorComp (𝟙 a') Qy (𝟙 a') P').hom =
      (tensorComp (𝟙 a') P (𝟙 a') Q').hom ≫ tensorHom₂ (𝟙 (𝟙 a' ≫ 𝟙 a')) e := by
    simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 a')).hom (𝟙 _)) ≫
      tensorHom₂ (𝟙 _) e ≫ tensorHom₂ (λ_ (𝟙 a')).inv (𝟙 _) = _
    rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  rw [← cancel_mono (tensorComp (𝟙 a) Qy f P').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, comp_whiskerRight,
    Bicategory.whiskerLeft_comp]
  rw [hN₂, reassoc_of% hN₁, reassoc_of% tensorComp_assoc,
    reassoc_of% (exchange_tensorComp f (𝟙 b) (𝟙 a') Qy (𝟙 a) Qy f (𝟙 b₁) (𝟙 a') P'
      (ρ_ f ≪≫ (λ_ f).symm) (λ_ Qy ≪≫ (ρ_ Qy).symm)), Iso.inv_hom_id_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Category.assoc] at hX ⊢
  rw [hX, Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% hN₃]
  simp only [← HomFunctor.tensorHom₂_comp, Iso.trans_hom, Iso.symm_hom]
  congr 3
  refine congrArg₂ tensorHom₂ ?_ ?_
  · bicategory
  · calc _ = 𝟙 _ ⊗≫ e ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by bicategory

end SymmetricMonoidalBicategoryData

end Canon
