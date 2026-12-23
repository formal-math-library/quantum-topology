import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule

/-!
# Comparisons of central actions, conjugated

In a bimodule category, a comparison `g ⊙ z ≅ z ⊙ g'` of the two actions that respects given
crossings of `g` and `g'`, or is multiplicative, keeps this property after replacing the two
objects by isomorphic ones whose crossings and multiplications correspond.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v₁ v₂ u u₁ u₂

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalLeftAction C Z]
  [MonoidalRightAction D Z] [BimoduleCategory k C D Z]

/-- A comparison conjugated by isomorphisms of the two acting objects. -/
def conjCentering {f g : C} {f' g' : D} (ι : f ≅ g) (ι' : f' ≅ g')
    (e : ∀ z : Z, g ⊙ₗ z ≅ z ⊙ᵣ g') (z : Z) : f ⊙ₗ z ≅ z ⊙ᵣ f' :=
  ((MonoidalLeftAction.curriedAction C Z).mapIso ι).app z ≪≫ e z ≪≫
    (((MonoidalRightAction.curriedAction D Z).mapIso ι').app z).symm

omit [Preadditive C] [Preadditive D] [Preadditive Z] in
@[simp]
theorem conjCentering_hom {f g : C} {f' g' : D} (ι : f ≅ g) (ι' : f' ≅ g')
    (e : ∀ z : Z, g ⊙ₗ z ≅ z ⊙ᵣ g') (z : Z) :
    (conjCentering ι ι' e z).hom = ι.hom ⊵ₗ z ≫ (e z).hom ≫ z ⊴ᵣ ι'.inv :=
  rfl

omit [Preadditive C] [Preadditive D] [Preadditive Z] in
/-- The conjugated comparison is natural. -/
theorem conjCentering_natural {f g : C} {f' g' : D} (ι : f ≅ g) (ι' : f' ≅ g')
    (e : ∀ z : Z, g ⊙ₗ z ≅ z ⊙ᵣ g')
    (he : ∀ {z z' : Z} (φ : z ⟶ z'), g ⊴ₗ φ ≫ (e z').hom = (e z).hom ≫ φ ⊵ᵣ g')
    {z z' : Z} (φ : z ⟶ z') :
    f ⊴ₗ φ ≫ (conjCentering ι ι' e z').hom = (conjCentering ι ι' e z).hom ≫ φ ⊵ᵣ f' := by
  simp only [conjCentering_hom, Category.assoc]
  rw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% he,
    ← MonoidalRightAction.action_exchange]

omit [Preadditive C] [Preadditive D] [Preadditive Z] in
/-- The conjugated comparison is natural in the two objects, along corresponding morphisms. -/
theorem conjCentering_naturality_left {f g f₁ g₁ : C} {f' g' f₁' g₁' : D}
    (ι : f ≅ g) (ι' : f' ≅ g') (ι₁ : f₁ ≅ g₁) (ι₁' : f₁' ≅ g₁')
    (e : ∀ z : Z, g ⊙ₗ z ≅ z ⊙ᵣ g') (e₁ : ∀ z : Z, g₁ ⊙ₗ z ≅ z ⊙ᵣ g₁')
    {φ : f ⟶ f₁} {ψ : g ⟶ g₁} (hφ : φ ≫ ι₁.hom = ι.hom ≫ ψ)
    {φ' : f' ⟶ f₁'} {ψ' : g' ⟶ g₁'} (hφ' : φ' ≫ ι₁'.hom = ι'.hom ≫ ψ') (z : Z)
    (he : ψ ⊵ₗ z ≫ (e₁ z).hom = (e z).hom ≫ z ⊴ᵣ ψ') :
    φ ⊵ₗ z ≫ (conjCentering ι₁ ι₁' e₁ z).hom = (conjCentering ι ι' e z).hom ≫ z ⊴ᵣ φ' := by
  simp only [conjCentering_hom, Category.assoc]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hφ,
    MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% he,
    ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ z ⊴ᵣ t) ?_
  rw [Iso.comp_inv_eq, Category.assoc, hφ', Iso.inv_hom_id_assoc]

/-- The conjugated comparison respects corresponding crossings in the first category. -/
theorem conjCentering_left_crossing {f g c : C} {f' g' : D} (ι : f ≅ g) (ι' : f' ≅ g')
    (e : ∀ z : Z, g ⊙ₗ z ≅ z ⊙ᵣ g') {β : f ⊗ c ⟶ c ⊗ f} {β' : g ⊗ c ⟶ c ⊗ g}
    (hι : β ≫ c ◁ ι.hom = ι.hom ▷ c ≫ β') (z : Z)
    (he : (e (c ⊙ₗ z)).hom = (αₗ g c z).inv ≫ β' ⊵ₗ z ≫ (αₗ c g z).hom ≫ c ⊴ₗ (e z).hom ≫
      (BimoduleCategory.middle k c z g').inv) :
    (conjCentering ι ι' e (c ⊙ₗ z)).hom =
      (αₗ f c z).inv ≫ β ⊵ₗ z ≫ (αₗ c f z).hom ≫ c ⊴ₗ (conjCentering ι ι' e z).hom ≫
        (BimoduleCategory.middle k c z f').inv := by
  have hm : (BimoduleCategory.middle k c z g').inv ≫ (c ⊙ₗ z) ⊴ᵣ ι'.inv =
      c ⊴ₗ (z ⊴ᵣ ι'.inv) ≫ (BimoduleCategory.middle k c z f').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      BimoduleCategory.middle_naturality_right]
  simp only [conjCentering_hom, he, Category.assoc, hm,
    MonoidalLeftAction.actionHomRight_comp]
  have hl : ι.hom ⊵ₗ (c ⊙ₗ z) ≫ (αₗ g c z).inv = (αₗ f c z).inv ≫ (ι.hom ▷ c) ⊵ₗ z := by
    simp
  rw [reassoc_of% hl, ← MonoidalLeftAction.comp_actionHomLeft_assoc, ← hι,
    MonoidalLeftAction.comp_actionHomLeft_assoc, MonoidalLeftAction.whiskerLeft_actionHomLeft]
  simp

/-- The conjugated comparison respects corresponding crossings in the second category. -/
theorem conjCentering_right_crossing {f g : C} {f' g' d : D} (ι : f ≅ g) (ι' : f' ≅ g')
    (e : ∀ z : Z, g ⊙ₗ z ≅ z ⊙ᵣ g') {β : f' ⊗ d ⟶ d ⊗ f'} {β' : g' ⊗ d ⟶ d ⊗ g'}
    (hι : β ≫ d ◁ ι'.hom = ι'.hom ▷ d ≫ β') (z : Z)
    (he : (e (z ⊙ᵣ d)).hom = (BimoduleCategory.middle k g z d).inv ≫ (e z).hom ⊵ᵣ d ≫
      (αᵣ z g' d).inv ≫ z ⊴ᵣ β' ≫ (αᵣ z d g').hom) :
    (conjCentering ι ι' e (z ⊙ᵣ d)).hom =
      (BimoduleCategory.middle k f z d).inv ≫ (conjCentering ι ι' e z).hom ⊵ᵣ d ≫
        (αᵣ z f' d).inv ≫ z ⊴ᵣ β ≫ (αᵣ z d f').hom := by
  have hm : ι.hom ⊵ₗ (z ⊙ᵣ d) ≫ (BimoduleCategory.middle k g z d).inv =
      (BimoduleCategory.middle k f z d).inv ≫ (ι.hom ⊵ₗ z) ⊵ᵣ d := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      BimoduleCategory.middle_naturality_left]
  have hι' : β' ≫ d ◁ ι'.inv = ι'.inv ▷ d ≫ β := by
    rw [← cancel_mono (d ◁ ι'.hom), Category.assoc, Category.assoc, hι, whiskerLeft_inv_hom,
      Category.comp_id, inv_hom_whiskerRight_assoc]
  have hr : (αᵣ z d g').hom ≫ (z ⊙ᵣ d) ⊴ᵣ ι'.inv = z ⊴ᵣ (d ◁ ι'.inv) ≫ (αᵣ z d f').hom := by
    simp
  simp only [conjCentering_hom, he, Category.assoc, reassoc_of% hm,
    MonoidalRightAction.comp_actionHomLeft, hr]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, hι',
    MonoidalRightAction.actionHomRight_comp_assoc]
  simp

/-- The conjugated comparison is multiplicative along corresponding multiplications. -/
theorem conjCentering_tensor {f₁ f₂ f₃ g₁ g₂ g₃ : C} {f₁' f₂' f₃' g₁' g₂' g₃' : D}
    (ι₁ : f₁ ≅ g₁) (ι₁' : f₁' ≅ g₁') (ι₂ : f₂ ≅ g₂) (ι₂' : f₂' ≅ g₂')
    (ι₃ : f₃ ≅ g₃) (ι₃' : f₃' ≅ g₃')
    (e₁ : ∀ z : Z, g₁ ⊙ₗ z ≅ z ⊙ᵣ g₁') (e₂ : ∀ z : Z, g₂ ⊙ₗ z ≅ z ⊙ᵣ g₂')
    (e₃ : ∀ z : Z, g₃ ⊙ₗ z ≅ z ⊙ᵣ g₃')
    {δ : f₃ ⟶ f₁ ⊗ f₂} {δ' : g₃ ⟶ g₁ ⊗ g₂} (hδ : δ ≫ (ι₁.hom ⊗ₘ ι₂.hom) = ι₃.hom ≫ δ')
    {π : f₁' ⊗ f₂' ⟶ f₃'} {π' : g₁' ⊗ g₂' ⟶ g₃'} (hπ : π ≫ ι₃'.hom = (ι₁'.hom ⊗ₘ ι₂'.hom) ≫ π')
    (z : Z)
    (he : (e₃ z).hom = δ' ⊵ₗ z ≫ (αₗ g₁ g₂ z).hom ≫ g₁ ⊴ₗ (e₂ z).hom ≫
      (BimoduleCategory.middle k g₁ z g₂').inv ≫ (e₁ z).hom ⊵ᵣ g₂' ≫
        (αᵣ z g₁' g₂').inv ≫ z ⊴ᵣ π') :
    (conjCentering ι₃ ι₃' e₃ z).hom =
      δ ⊵ₗ z ≫ (αₗ f₁ f₂ z).hom ≫ f₁ ⊴ₗ (conjCentering ι₂ ι₂' e₂ z).hom ≫
        (BimoduleCategory.middle k f₁ z f₂').inv ≫ (conjCentering ι₁ ι₁' e₁ z).hom ⊵ᵣ f₂' ≫
          (αᵣ z f₁' f₂').inv ≫ z ⊴ᵣ π := by
  have hπ' : π' ≫ ι₃'.inv = (ι₁'.inv ⊗ₘ ι₂'.inv) ≫ π := by
    rw [Iso.comp_inv_eq, Category.assoc, hπ, ← Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hl : δ ⊵ₗ z ≫ (αₗ f₁ f₂ z).hom ≫ f₁ ⊴ₗ (ι₂.hom ⊵ₗ z) ≫ ι₁.hom ⊵ₗ (g₂ ⊙ₗ z) =
      ι₃.hom ⊵ₗ z ≫ δ' ⊵ₗ z ≫ (αₗ g₁ g₂ z).hom := by
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← hδ, MonoidalCategory.tensorHom_def']
    simp
  have hm : ι₁.hom ⊵ₗ (z ⊙ᵣ g₂') ≫ (BimoduleCategory.middle k g₁ z g₂').inv =
      (BimoduleCategory.middle k f₁ z g₂').inv ≫ (ι₁.hom ⊵ₗ z) ⊵ᵣ g₂' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      BimoduleCategory.middle_naturality_left]
  have hm' : (BimoduleCategory.middle k f₁ z g₂').inv ≫ (f₁ ⊙ₗ z) ⊴ᵣ ι₂'.inv =
      f₁ ⊴ₗ (z ⊴ᵣ ι₂'.inv) ≫ (BimoduleCategory.middle k f₁ z f₂').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      BimoduleCategory.middle_naturality_right]
  have hr : (αᵣ z g₁' g₂').inv ≫ z ⊴ᵣ π' ≫ z ⊴ᵣ ι₃'.inv =
      (z ⊴ᵣ ι₁'.inv) ⊵ᵣ g₂' ≫ (z ⊙ᵣ f₁') ⊴ᵣ ι₂'.inv ≫ (αᵣ z f₁' f₂').inv ≫ z ⊴ᵣ π := by
    rw [← MonoidalRightAction.actionHomRight_comp, hπ', MonoidalCategory.tensorHom_def]
    simp
  simp only [conjCentering_hom, he, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, hr]
  rw [← reassoc_of% hl, ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% hm,
    ← MonoidalRightAction.action_exchange_assoc (z ⊴ᵣ ι₁'.inv),
    ← MonoidalRightAction.action_exchange_assoc (e₁ z).hom,
    ← MonoidalRightAction.action_exchange_assoc (ι₁.hom ⊵ₗ z), reassoc_of% hm']

end Canon
