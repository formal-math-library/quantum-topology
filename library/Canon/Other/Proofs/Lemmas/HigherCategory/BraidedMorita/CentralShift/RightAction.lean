import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Action.Cocontinuous
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralShift

/-!
# Multiplying by central objects on the right

The right multiplication by the images of a functor to the centre is their action in the left
action from both sides, from the right directly and from the left by the half-braidings. Both
comparisons are multiplicative up to a swap.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ u₁

attribute [local instance] endofunctorMonoidalCategory

section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- Multiplying by a product on the right is multiplying by one factor and then the other. -/
theorem coCentralRight_tensor (x : V) {u v w w₁ w₂ : V} (f : w ⟶ w₁) (g : w₁ ⟶ w₂)
    (h : w₂ ⟶ u ⊗ v) :
    (λ_ x).hom ▷ w ≫ x ◁ (f ≫ g ≫ h) ≫ (α_ x u v).inv =
      (𝟙 (𝟙_ V) ▷ x ⊗ₘ f) ≫
        ((𝟙 (𝟙_ V) ▷ x ⊗ₘ g) ≫ (𝟙 (𝟙_ V) ▷ x ⊗ₘ h) ≫
          ((λ_ (𝟙_ V)).inv ▷ x ⊗ₘ 𝟙 (u ⊗ v)) ≫
            ((α_ _ u v).inv ≫ ((α_ (𝟙_ V) (𝟙_ V) x).hom ▷ _ ≫
              (α_ (𝟙_ V) (𝟙_ V ⊗ x) u).hom) ▷ v) ≫ 𝟙 _) ≫
          (λ_ ((𝟙_ V ⊗ x) ⊗ u)).hom ▷ v ≫ ((λ_ x).hom ▷ u) ▷ v := by
  simp only [id_whiskerRight, id_tensorHom, tensorHom_id, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.id_comp]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  monoidal

/-- A central object mapping to the unit is moved to the right as the unit is. -/
theorem coCentralLeft_unit (x : V) {w : V} (e : w ⟶ 𝟙_ V) (β : w ⊗ x ≅ x ⊗ w)
    (h : e ▷ x ≫ ((λ_ x).hom ≫ (ρ_ x).inv) = β.hom ≫ x ◁ e) :
    ((ρ_ _).hom ≫ β.hom) ≫ x ◁ (e ≫ 𝟙 (𝟙_ V)) ≫ (ρ_ x).hom =
      ((e ≫ 𝟙 (𝟙_ V)) ▷ x ⊗ₘ 𝟙 (𝟙_ V)) ≫ (𝟙 (𝟙_ V) ▷ x ⊗ₘ 𝟙 (𝟙_ V)) ≫
        ((ρ_ _).hom ≫ (λ_ x).hom) ≫ 𝟙 x := by
  simp only [Category.comp_id, id_whiskerRight, id_tensorHom_id, Category.id_comp, Category.assoc]
  rw [← reassoc_of% h, tensorHom_id, rightUnitor_naturality_assoc]
  simp

/-- A product of central objects moved to the right is one and then the other. -/
theorem coCentralLeft_tensor (x : V) {u v w w₁ : V} (hv : HalfBraiding v) (βu : u ⊗ x ≅ x ⊗ u)
    (βw : w ⊗ x ≅ x ⊗ w) (f : w ⟶ w₁) (g : w₁ ⟶ v ⊗ u) (d : w ⟶ u ⊗ v)
    (ht : f ≫ g ≫ (hv.β u).hom = d)
    (hd : d ▷ x ≫ ((α_ u v x).hom ≫ u ◁ (hv.β x).hom ≫ (α_ u x v).inv ≫ βu.hom ▷ v ≫
      (α_ x u v).hom) = βw.hom ≫ x ◁ d) :
    ((ρ_ (w ⊗ x)).hom ≫ βw.hom) ≫ x ◁ d ≫ (α_ x u v).inv =
      (f ▷ x ⊗ₘ 𝟙 (𝟙_ V)) ≫
        ((g ▷ x ⊗ₘ 𝟙 (𝟙_ V)) ≫ (𝟙 (v ⊗ u) ▷ x ⊗ₘ (ρ_ (𝟙_ V)).inv) ≫
          ((α_ _ (𝟙_ V) (𝟙_ V)).inv ≫ ((α_ v u x).hom ▷ _ ≫
            (α_ v (u ⊗ x) (𝟙_ V)).hom) ▷ 𝟙_ V) ≫ 𝟙 _) ≫
          ((ρ_ (v ⊗ (u ⊗ x) ⊗ 𝟙_ V)).hom ≫ (hv.β ((u ⊗ x) ⊗ 𝟙_ V)).hom) ≫
            ((ρ_ (u ⊗ x)).hom ≫ βu.hom) ▷ v := by
  have hn : (hv.β ((u ⊗ x) ⊗ 𝟙_ V)).hom ≫ (ρ_ (u ⊗ x)).hom ▷ v =
      v ◁ (ρ_ (u ⊗ x)).hom ≫ (hv.β (u ⊗ x)).hom := (hv.naturality (ρ_ (u ⊗ x)).hom).symm
  calc _ = ((ρ_ (w ⊗ x)).hom ≫ d ▷ x ≫ (α_ u v x).hom ≫ u ◁ (hv.β x).hom ≫ (α_ u x v).inv) ≫
        βu.hom ▷ v := by
        simp only [Category.assoc]
        rw [← reassoc_of% hd]
        simp
    _ = ((ρ_ (w ⊗ x)).hom ≫ f ▷ x ≫ g ▷ x ≫ (α_ v u x).hom ≫ (hv.β (u ⊗ x)).hom) ≫
        βu.hom ▷ v := by
        rw [← ht, hv.monoidal]
        simp
    _ = _ := by
        simp only [comp_whiskerRight, id_whiskerRight, tensorHom_def, Category.assoc,
          Category.id_comp]
        rw [reassoc_of% hn]
        monoidal

end

namespace TensorCat

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] (F : A ⥤ DrinfeldCenter C.carrier)
  [F.Monoidal]

/-- The images of a functor to the centre, moved to the opposite, in the left action. -/
noncomputable abbrev coCentralRight : A ⥤ (C.carrier ⥤ C.carrier)ᴹᵒᵖ :=
  (((F ⋙ DrinfeldCenter.mopFunctor) ⋙ DrinfeldCenter.forget C.carrierᴹᵒᵖ) ⋙
    inclLeft C.carrierᴹᵒᵖ C.carrier ⋙ C.twoSidedTensorMop) ⋙ cocontinuousMopι

/-- The images of a functor to the centre in the left action. -/
noncomputable abbrev coCentralLeft : A ⥤ (C.carrier ⥤ C.carrier)ᴹᵒᵖ :=
  ((F ⋙ DrinfeldCenter.forget C.carrier) ⋙
    inclRight C.carrierᴹᵒᵖ C.carrier ⋙ C.twoSidedTensorMop) ⋙ cocontinuousMopι

/-- The action of a central object from the right is right multiplication by it. -/
noncomputable def ofCoCentralRight (a : A) (x : C.carrier) :
    ((C.coCentralRight F).obj a).unmop.obj x ≅ x ⊗ (F.obj a).1 :=
  whiskerRightIso (λ_ x) (F.obj a).1

/-- The action of a central object from the left is right multiplication by it. -/
noncomputable def ofCoCentralLeft (a : A) (x : C.carrier) :
    ((C.coCentralLeft F).obj a).unmop.obj x ≅ x ⊗ (F.obj a).1 :=
  ρ_ _ ≪≫ (F.obj a).2.β x

omit [MonoidalCategory A] [F.Monoidal] in
theorem ofCoCentralRight_left {a a' : A} (f : a ⟶ a') (x : C.carrier) :
    ((C.coCentralRight F).map f).unmop.app x ≫ (C.ofCoCentralRight F a' x).hom =
      (C.ofCoCentralRight F a x).hom ≫ x ◁ (F.map f).f := by
  change (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ (F.map f).f) ≫ (λ_ x).hom ▷ _ =
    (λ_ x).hom ▷ _ ≫ x ◁ (F.map f).f
  simp [tensorHom_def]

omit [MonoidalCategory A] [F.Monoidal] in
theorem ofCoCentralRight_right (a : A) {x y : C.carrier} (g : x ⟶ y) :
    ((C.coCentralRight F).obj a).unmop.map g ≫ (C.ofCoCentralRight F a y).hom =
      (C.ofCoCentralRight F a x).hom ≫ g ▷ (F.obj a).1 := by
  change (𝟙_ C.carrier ◁ g) ▷ _ ≫ (λ_ y).hom ▷ _ = (λ_ x).hom ▷ _ ≫ g ▷ _
  rw [← comp_whiskerRight, ← comp_whiskerRight, leftUnitor_naturality]

omit [MonoidalCategory A] [F.Monoidal] in
theorem ofCoCentralLeft_left {a a' : A} (f : a ⟶ a') (x : C.carrier) :
    ((C.coCentralLeft F).map f).unmop.app x ≫ (C.ofCoCentralLeft F a' x).hom =
      (C.ofCoCentralLeft F a x).hom ≫ x ◁ (F.map f).f := by
  change ((F.map f).f ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ _).hom ≫ ((F.obj a').2.β x).hom =
    ((ρ_ _).hom ≫ ((F.obj a).2.β x).hom) ≫ x ◁ (F.map f).f
  rw [tensorHom_id, rightUnitor_naturality_assoc, Category.assoc, ← (F.map f).comm x]

omit [MonoidalCategory A] [F.Monoidal] in
theorem ofCoCentralLeft_right (a : A) {x y : C.carrier} (g : x ⟶ y) :
    ((C.coCentralLeft F).obj a).unmop.map g ≫ (C.ofCoCentralLeft F a y).hom =
      (C.ofCoCentralLeft F a x).hom ≫ g ▷ (F.obj a).1 := by
  change ((F.obj a).1 ◁ g) ▷ 𝟙_ C.carrier ≫ (ρ_ _).hom ≫ ((F.obj a).2.β y).hom =
    ((ρ_ _).hom ≫ ((F.obj a).2.β x).hom) ≫ g ▷ (F.obj a).1
  rw [rightUnitor_naturality_assoc, Category.assoc, ← (F.obj a).2.naturality g]

theorem ofCoCentralRight_unit (x : C.carrier) :
    (C.ofCoCentralRight F (𝟙_ A) x).hom ≫
        x ◁ η (F ⋙ DrinfeldCenter.forget C.carrier) ≫ (ρ_ x).hom =
      (η (C.coCentralRight F)).unmop.app x := by
  have e₁ : η (inclLeft C.carrierᴹᵒᵖ C.carrier) = 𝟙 _ := Prod.ext (by simp) (by simp; rfl)
  have e₂ : η (DrinfeldCenter.forget C.carrierᴹᵒᵖ) = 𝟙 _ := rfl
  have e₃ : η (DrinfeldCenter.forget C.carrier) = 𝟙 _ := rfl
  have e₄ : (DrinfeldCenter.forget C.carrierᴹᵒᵖ).map
      (η (DrinfeldCenter.mopFunctor (C := C.carrier))) =
      𝟙 (MonoidalOpposite.mop (𝟙_ C.carrier)) := by
    have h := congrArg (DrinfeldCenter.forget C.carrierᴹᵒᵖ).map
      (Functor.Monoidal.ε_η (DrinfeldCenter.mopFunctor (C := C.carrier)))
    exact ((Category.id_comp _).symm.trans ((Functor.map_comp _ _ _).symm.trans h)).trans
      (CategoryTheory.Functor.map_id _ _)
  simp only [comp_η, Category.assoc, Functor.map_comp, e₁, e₂, e₃]
  erw [e₄]
  change (λ_ x).hom ▷ _ ≫ x ◁ ((η F).f ≫ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ x).hom =
    (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ (((η F).f ≫ 𝟙 (𝟙_ C.carrier)) ≫ 𝟙 (𝟙_ C.carrier))) ≫
      (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ ((ρ_ _).hom ≫ (λ_ x).hom) ≫ 𝟙 x
  simp only [id_whiskerRight, id_tensorHom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]
  rw [← whisker_exchange_assoc]
  simp

theorem ofCoCentralRight_tensor (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F a b ≫ F.map (s b a) = (β_ (F.obj a) (F.obj b)).hom ≫ μ F b a)
    (a b : A) (x : C.carrier) :
    (C.ofCoCentralRight F (a ⊗ b) x).hom ≫
        x ◁ δ (F ⋙ DrinfeldCenter.forget C.carrier) a b ≫ (α_ x _ _).inv =
      ((C.coCentralRight F).map (s b a)).unmop.app x ≫
        (δ (C.coCentralRight F) b a).unmop.app x ≫
          (C.ofCoCentralRight F b (((C.coCentralRight F).obj a).unmop.obj x)).hom ≫
            (C.ofCoCentralRight F a x).hom ▷ (F.obj b).1 := by
  have e₁ : δ (inclLeft C.carrierᴹᵒᵖ C.carrier) (MonoidalOpposite.mop (F.obj b).1)
        (MonoidalOpposite.mop (F.obj a).1) =
      (𝟙 (MonoidalOpposite.mop (F.obj b).1 ⊗ MonoidalOpposite.mop (F.obj a).1) ×ₘ
        (λ_ (𝟙_ C.carrier)).inv) := Prod.ext (by simp) (by simp; rfl)
  have f₁ : ∀ X Y : DrinfeldCenter C.carrierᴹᵒᵖ,
      δ (DrinfeldCenter.forget C.carrierᴹᵒᵖ) X Y = 𝟙 _ := fun _ _ ↦ rfl
  have f₂ : ∀ X Y : DrinfeldCenter C.carrier,
      δ (DrinfeldCenter.forget C.carrier) X Y = 𝟙 _ := fun _ _ ↦ rfl
  have hm : (δ DrinfeldCenter.mopFunctor (F.obj b) (F.obj a)).f.unmop =
      ((F.obj a).2.β (F.obj b).1).inv := by
    refine (Category.comp_id _).symm.trans ?_
    refine (congrArg (_ ≫ ·) ((F.obj a).2.β (F.obj b).1).hom_inv_id.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact congrArg (fun f ↦ (Center.Hom.f f).unmop)
      (Functor.Monoidal.δ_μ (DrinfeldCenter.mopFunctor (C := C.carrier)) (F.obj b) (F.obj a))
  have hf : (F.map (s b a)).f ≫ (δ F b a).f ≫ ((F.obj a).2.β (F.obj b).1).inv =
      (δ F a b).f := by
    have h₁ : F.map (s b a) ≫ δ F b a = δ F a b ≫ (β_ (F.obj a) (F.obj b)).hom := by
      have h := congrArg (fun f ↦ δ F a b ≫ f ≫ δ F b a) (hs a b)
      simpa using h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (congrArg Center.Hom.f h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((F.obj a).2.β _).hom_inv_id).trans
        (Category.comp_id _))))
  simp only [comp_δ, Category.assoc, Functor.map_comp]
  erw [e₁, f₁, f₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  change (λ_ x).hom ▷ _ ≫ x ◁ (δ F a b).f ≫ (α_ x (F.obj a).1 (F.obj b).1).inv =
    (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ (F.map (s b a)).f) ≫
      ((𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ (δ F b a).f) ≫
        (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ (δ DrinfeldCenter.mopFunctor (F.obj b) (F.obj a)).f.unmop) ≫
          ((λ_ (𝟙_ C.carrier)).inv ▷ x ⊗ₘ 𝟙 ((F.obj a).1 ⊗ (F.obj b).1)) ≫
            ((α_ _ (F.obj a).1 (F.obj b).1).inv ≫ ((α_ (𝟙_ C.carrier) (𝟙_ C.carrier) x).hom ▷ _ ≫
              (α_ (𝟙_ C.carrier) (𝟙_ C.carrier ⊗ x) (F.obj a).1).hom) ▷ (F.obj b).1) ≫ 𝟙 _) ≫
        (λ_ ((𝟙_ C.carrier ⊗ x) ⊗ (F.obj a).1)).hom ▷ (F.obj b).1 ≫
          ((λ_ x).hom ▷ (F.obj a).1) ▷ (F.obj b).1
  rw [hm, ← hf]
  exact coCentralRight_tensor x _ _ _

theorem ofCoCentralLeft_unit (x : C.carrier) :
    (C.ofCoCentralLeft F (𝟙_ A) x).hom ≫
        x ◁ η (F ⋙ DrinfeldCenter.forget C.carrier) ≫ (ρ_ x).hom =
      (η (C.coCentralLeft F)).unmop.app x := by
  have e₁ : η (inclRight C.carrierᴹᵒᵖ C.carrier) = 𝟙 _ := Prod.ext (by simp; rfl) (by simp)
  have e₂ : η (DrinfeldCenter.forget C.carrier) = 𝟙 _ := rfl
  simp only [comp_η, Category.assoc, Functor.map_comp, e₁, e₂]
  change ((ρ_ _).hom ≫ ((F.obj (𝟙_ A)).2.β x).hom) ≫ x ◁ ((η F).f ≫ 𝟙 (𝟙_ C.carrier)) ≫
      (ρ_ x).hom =
    (((η F).f ≫ 𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
      (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ ((ρ_ _).hom ≫ (λ_ x).hom) ≫ 𝟙 x
  have h : (η F).f ▷ x ≫ ((λ_ x).hom ≫ (ρ_ x).inv) =
      ((F.obj (𝟙_ A)).2.β x).hom ≫ x ◁ (η F).f := (η F).comm x
  exact coCentralLeft_unit x _ _ h

theorem ofCoCentralLeft_tensor (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F a b ≫ F.map (s b a) = (β_ (F.obj b) (F.obj a)).inv ≫ μ F b a)
    (a b : A) (x : C.carrier) :
    (C.ofCoCentralLeft F (a ⊗ b) x).hom ≫
        x ◁ δ (F ⋙ DrinfeldCenter.forget C.carrier) a b ≫ (α_ x _ _).inv =
      ((C.coCentralLeft F).map (s b a)).unmop.app x ≫
        (δ (C.coCentralLeft F) b a).unmop.app x ≫
          (C.ofCoCentralLeft F b (((C.coCentralLeft F).obj a).unmop.obj x)).hom ≫
            (C.ofCoCentralLeft F a x).hom ▷ (F.obj b).1 := by
  have e₁ : δ (inclRight C.carrierᴹᵒᵖ C.carrier) (F.obj b).1 (F.obj a).1 =
      ((λ_ (MonoidalOpposite.mop (𝟙_ C.carrier))).inv ×ₘ 𝟙 ((F.obj b).1 ⊗ (F.obj a).1)) :=
    Prod.ext (by simp; rfl) (by simp)
  have f₂ : ∀ X Y : DrinfeldCenter C.carrier,
      δ (DrinfeldCenter.forget C.carrier) X Y = 𝟙 _ := fun _ _ ↦ rfl
  have hf : (F.map (s b a)).f ≫ (δ F b a).f ≫ ((F.obj b).2.β (F.obj a).1).hom =
      (δ F a b).f := by
    have h₁ : F.map (s b a) ≫ δ F b a = δ F a b ≫ (β_ (F.obj b) (F.obj a)).inv := by
      have h := congrArg (fun f ↦ δ F a b ≫ f ≫ δ F b a) (hs a b)
      simpa using h
    exact congrArg Center.Hom.f (((Category.assoc _ _ _).symm.trans (h₁ =≫ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (β_ (F.obj b) (F.obj a)).inv_hom_id).trans
        (Category.comp_id _))))
  simp only [comp_δ, Category.assoc, Functor.map_comp]
  erw [e₁, f₂, f₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  exact coCentralLeft_tensor x (F.obj b).2 ((F.obj a).2.β x) ((F.obj (a ⊗ b)).2.β x) _ _
    (δ F a b).f hf ((δ F a b).comm x)

end TensorCat

end Canon
