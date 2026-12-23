import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralShift

/-!
# Multiplying by central objects on the left

The left multiplication by the images of a functor to the centre is the action of these objects
from the right, by the half-braidings, and their action from the left in the action from both
sides. Both comparisons are multiplicative up to a swap.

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

/-- A central object mapping to the unit is moved to the right as the unit is. -/
theorem centralRight_unit {a : V} (x : V) (β : a ⊗ x ≅ x ⊗ a) (e : a ⟶ 𝟙_ V)
    (h : e ▷ x ≫ ((λ_ x).hom ≫ (ρ_ x).inv) = β.hom ≫ x ◁ e) :
    (β.hom ≫ (λ_ x).inv ▷ a) ≫ (𝟙 (𝟙_ V) ▷ x ⊗ₘ (e ≫ 𝟙 (𝟙_ V))) ≫
        (𝟙 (𝟙_ V) ▷ x ⊗ₘ 𝟙 (𝟙_ V)) ≫ ((ρ_ _).hom ≫ (λ_ x).hom) ≫ 𝟙 x =
      (e ≫ 𝟙 (𝟙_ V)) ▷ x ≫ (λ_ x).hom := by
  simp only [id_whiskerRight, id_tensorHom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, Category.assoc]
  rw [← whisker_exchange_assoc, ← reassoc_of% h]
  simp

/-- Moving a product of central objects to the right is moving one and then the other. -/
theorem centralRight_tensor {a b w : V} (x : V) (ha : HalfBraiding a) (βb : b ⊗ x ≅ x ⊗ b)
    (βw : w ⊗ x ≅ x ⊗ w) (d : w ⟶ a ⊗ b) (m : a ⊗ b ⟶ w) {w' : V} (t₁ : b ⊗ a ⟶ w')
    (t₂ : w' ⟶ w) (hdm : d ≫ m = 𝟙 w) (ht : t₁ ≫ t₂ = (ha.β b).inv ≫ m)
    (hm : m ▷ x ≫ βw.hom = ((α_ a b x).hom ≫ a ◁ βb.hom ≫ (α_ a x b).inv ≫
      (ha.β x).hom ▷ b ≫ (α_ x a b).hom) ≫ x ◁ m) :
    βw.hom ≫ (λ_ x).inv ▷ w =
      (d ▷ x ≫ (α_ a b x).hom) ≫ a ◁ (βb.hom ≫ (λ_ x).inv ▷ b) ≫
        ((ha.β ((𝟙_ V ⊗ x) ⊗ b)).hom ≫ (λ_ ((𝟙_ V ⊗ x) ⊗ b)).inv ▷ a) ≫
          ((((α_ (𝟙_ V) (𝟙_ V ⊗ x) b).inv ≫ (α_ (𝟙_ V) (𝟙_ V) x).inv ▷ b) ▷ a ≫
              (α_ _ b a).hom) ≫ ((ρ_ (𝟙_ V)).hom ▷ x ⊗ₘ 𝟙 (b ⊗ a)) ≫
                (𝟙 (𝟙_ V) ▷ x ⊗ₘ t₁)) ≫
            (𝟙 (𝟙_ V) ▷ x ⊗ₘ t₂) := by
  have hn : a ◁ ((λ_ x).inv ▷ b) ≫ (ha.β ((𝟙_ V ⊗ x) ⊗ b)).hom =
      (ha.β (x ⊗ b)).hom ≫ ((λ_ x).inv ▷ b) ▷ a := (ha.naturality ((λ_ x).inv ▷ b))
  have hw : βw.hom = d ▷ x ≫ m ▷ x ≫ βw.hom := by
    rw [← comp_whiskerRight_assoc, hdm, id_whiskerRight, Category.id_comp]
  calc _ = d ▷ x ≫ (m ▷ x ≫ βw.hom) ≫ (λ_ x).inv ▷ w := by
        rw [Category.assoc, ← reassoc_of% hw]
    _ = d ▷ x ≫ (α_ a b x).hom ≫ a ◁ βb.hom ≫ (α_ a x b).inv ≫ (ha.β x).hom ▷ b ≫
        (α_ x a b).hom ≫ (λ_ x).inv ▷ (a ⊗ b) ≫ (𝟙_ V ⊗ x) ◁ ((ha.β b).hom ≫ t₁ ≫ t₂) := by
        rw [hm, ht, Iso.hom_inv_id_assoc]
        simp only [Category.assoc, whisker_exchange]
    _ = (d ▷ x ≫ (α_ a b x).hom) ≫ a ◁ βb.hom ≫ ((ha.β (x ⊗ b)).hom ≫ ((λ_ x).inv ▷ b) ▷ a) ≫
        (α_ (𝟙_ V ⊗ x) b a).hom ≫ (𝟙_ V ⊗ x) ◁ (t₁ ≫ t₂) := by
        rw [ha.monoidal]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = _ := by
        rw [← hn]
        simp only [id_whiskerRight, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        monoidal

/-- A product of central objects on the left is one and then the other. -/
theorem centralLeft_tensor {a b w : V} (x : V) (β : b ⊗ a ≅ a ⊗ b) (d : w ⟶ a ⊗ b)
    (m : a ⊗ b ⟶ w) {w' : V} (t₁ : b ⊗ a ⟶ w') (t₂ : w' ⟶ w) (hdm : d ≫ m = 𝟙 w)
    (ht : t₁ ≫ t₂ = β.hom ≫ m) :
    (ρ_ (w ⊗ x)).inv =
      (d ▷ x ≫ (α_ a b x).hom) ≫ a ◁ (ρ_ (b ⊗ x)).inv ≫ (ρ_ (a ⊗ (b ⊗ x) ⊗ 𝟙_ V)).inv ≫
          ((((α_ a (b ⊗ x) (𝟙_ V)).inv ≫ (α_ a b x).inv ▷ 𝟙_ V) ▷ 𝟙_ V ≫ (α_ _ _ _).hom) ≫
            (𝟙 (a ⊗ b) ▷ x ⊗ₘ (λ_ (𝟙_ V)).hom) ≫ (β.inv ▷ x ⊗ₘ 𝟙 (𝟙_ V)) ≫
              (t₁ ▷ x ⊗ₘ 𝟙 (𝟙_ V))) ≫ (t₂ ▷ x ⊗ₘ 𝟙 (𝟙_ V)) := by
  calc _ = ((d ≫ m) ▷ x) ≫ (ρ_ (w ⊗ x)).inv := by rw [hdm]; simp
    _ = (d ≫ β.inv ≫ t₁ ≫ t₂) ▷ x ≫ (ρ_ (w ⊗ x)).inv := by rw [ht]; simp
    _ = _ := by
        simp only [id_whiskerRight, tensorHom_def, comp_whiskerRight, Category.assoc]
        monoidal

end

namespace TensorCat

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] (F : A ⥤ DrinfeldCenter C.carrier)
  [F.Monoidal]

/-- The images of a functor to the centre, acting from the right. -/
noncomputable abbrev centralRight : A ⥤ C.carrier ⥤ C.carrier :=
  ((F ⋙ DrinfeldCenter.forget C.carrier) ⋙ inclLeft C.carrier C.carrierᴹᵒᵖ ⋙ C.twoSidedTensor) ⋙
    ObjectProperty.ι _

/-- The images of a functor to the centre of the opposite, acting from the left. -/
noncomputable abbrev centralLeft : A ⥤ C.carrier ⥤ C.carrier :=
  (((F ⋙ DrinfeldCenter.mopFunctorInv) ⋙ DrinfeldCenter.forget C.carrierᴹᵒᵖ) ⋙
    inclRight C.carrier C.carrierᴹᵒᵖ ⋙ C.twoSidedTensor) ⋙ ObjectProperty.ι _

/-- Left multiplication by a central object is its action from the right. -/
noncomputable def toCentralRight (a : A) (x : C.carrier) :
    (F.obj a).1 ⊗ x ≅ ((C.centralRight F).obj a).obj x :=
  (F.obj a).2.β x ≪≫ whiskerRightIso (λ_ x).symm _

/-- Left multiplication by a central object is its action from the left. -/
noncomputable def toCentralLeft (a : A) (x : C.carrier) :
    (F.obj a).1 ⊗ x ≅ ((C.centralLeft F).obj a).obj x :=
  (ρ_ _).symm

omit [MonoidalCategory A] [F.Monoidal] in
theorem toCentralRight_left {a a' : A} (f : a ⟶ a') (x : C.carrier) :
    (F.map f).f ▷ x ≫ (C.toCentralRight F a' x).hom =
      (C.toCentralRight F a x).hom ≫ ((C.centralRight F).map f).app x := by
  change (F.map f).f ▷ x ≫ ((F.obj a').2.β x).hom ≫ (λ_ x).inv ▷ _ =
    (((F.obj a).2.β x).hom ≫ (λ_ x).inv ▷ _) ≫ (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ (F.map f).f)
  refine ((Category.assoc _ _ _).symm.trans (((F.map f).comm x) =≫ _)).trans ?_
  simp

omit [MonoidalCategory A] [F.Monoidal] in
theorem toCentralRight_right (a : A) {x y : C.carrier} (g : x ⟶ y) :
    (F.obj a).1 ◁ g ≫ (C.toCentralRight F a y).hom =
      (C.toCentralRight F a x).hom ≫ ((C.centralRight F).obj a).map g := by
  change (F.obj a).1 ◁ g ≫ ((F.obj a).2.β y).hom ≫ (λ_ y).inv ▷ _ =
    (((F.obj a).2.β x).hom ≫ (λ_ x).inv ▷ _) ≫ (𝟙_ C.carrier ◁ g) ▷ _
  rw [reassoc_of% ((F.obj a).2.naturality g), ← comp_whiskerRight, Category.assoc,
    ← comp_whiskerRight, leftUnitor_inv_naturality]

omit [MonoidalCategory A] [F.Monoidal] in
theorem toCentralLeft_left {a a' : A} (f : a ⟶ a') (x : C.carrier) :
    (F.map f).f ▷ x ≫ (C.toCentralLeft F a' x).hom =
      (C.toCentralLeft F a x).hom ≫ ((C.centralLeft F).map f).app x := by
  change (F.map f).f ▷ x ≫ (ρ_ _).inv = (ρ_ _).inv ≫ ((F.map f).f ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier))
  simp [tensorHom_def]

omit [MonoidalCategory A] [F.Monoidal] in
theorem toCentralLeft_right (a : A) {x y : C.carrier} (g : x ⟶ y) :
    (F.obj a).1 ◁ g ≫ (C.toCentralLeft F a y).hom =
      (C.toCentralLeft F a x).hom ≫ ((C.centralLeft F).obj a).map g := by
  change (F.obj a).1 ◁ g ≫ (ρ_ _).inv = (ρ_ _).inv ≫ ((F.obj a).1 ◁ g) ▷ 𝟙_ C.carrier
  simp

theorem toCentralRight_unit (x : C.carrier) :
    (C.toCentralRight F (𝟙_ A) x).hom ≫ (η (C.centralRight F)).app x =
      η (F ⋙ DrinfeldCenter.forget C.carrier) ▷ x ≫ (λ_ x).hom := by
  have e₁ : η (inclLeft C.carrier C.carrierᴹᵒᵖ) = 𝟙 _ := Prod.ext (by simp) (by simp; rfl)
  have e₂ : η (DrinfeldCenter.forget C.carrier) = 𝟙 _ := rfl
  simp only [comp_η, Category.assoc, Functor.map_comp, e₁, e₂]
  change (((F.obj (𝟙_ A)).2.β x).hom ≫ (λ_ x).inv ▷ _) ≫
      (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ ((η F).f ≫ 𝟙 (𝟙_ C.carrier))) ≫
        (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ ((ρ_ _).hom ≫ (λ_ x).hom) ≫ 𝟙 x =
    ((η F).f ≫ 𝟙 (𝟙_ C.carrier)) ▷ x ≫ (λ_ x).hom
  have h : (η F).f ▷ x ≫ ((λ_ x).hom ≫ (ρ_ x).inv) =
      ((F.obj (𝟙_ A)).2.β x).hom ≫ x ◁ (η F).f := (η F).comm x
  exact centralRight_unit x ((F.obj (𝟙_ A)).2.β x) (η F).f h

theorem toCentralLeft_unit (x : C.carrier) :
    (C.toCentralLeft F (𝟙_ A) x).hom ≫ (η (C.centralLeft F)).app x =
      η (F ⋙ DrinfeldCenter.forget C.carrier) ▷ x ≫ (λ_ x).hom := by
  have e₁ : η (inclRight C.carrier C.carrierᴹᵒᵖ) = 𝟙 _ := Prod.ext (by simp; rfl) (by simp)
  have e₂ : η (DrinfeldCenter.forget C.carrierᴹᵒᵖ) = 𝟙 _ := rfl
  have e₃ : η (DrinfeldCenter.forget C.carrier) = 𝟙 _ := rfl
  have e₄ : (DrinfeldCenter.forget C.carrierᴹᵒᵖ).map
      (η (DrinfeldCenter.mopFunctorInv (C := C.carrier))) =
      𝟙 (MonoidalOpposite.mop (𝟙_ C.carrier)) := by
    have h := congrArg (DrinfeldCenter.forget C.carrierᴹᵒᵖ).map
      (Functor.Monoidal.ε_η (DrinfeldCenter.mopFunctorInv (C := C.carrier)))
    exact ((Category.id_comp _).symm.trans ((Functor.map_comp _ _ _).symm.trans h)).trans
      (CategoryTheory.Functor.map_id _ _)
  simp only [comp_η, Category.assoc, Functor.map_comp, e₁, e₂, e₃]
  erw [e₄]
  change (ρ_ _).inv ≫
      ((((η F).f ≫ 𝟙 (𝟙_ C.carrier)) ≫ 𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        (𝟙 (𝟙_ C.carrier) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ ((ρ_ _).hom ≫ (λ_ x).hom) ≫ 𝟙 x =
    ((η F).f ≫ 𝟙 (𝟙_ C.carrier)) ▷ x ≫ (λ_ x).hom
  simp

theorem toCentralRight_tensor (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F b a ≫ F.map (s a b) = (β_ (F.obj a) (F.obj b)).inv ≫ μ F a b)
    (a b : A) (x : C.carrier) :
    (C.toCentralRight F (a ⊗ b) x).hom =
      (δ (F ⋙ DrinfeldCenter.forget C.carrier) a b ▷ x ≫ (α_ _ _ x).hom) ≫
        (F.obj a).1 ◁ (C.toCentralRight F b x).hom ≫
          (C.toCentralRight F a (((C.centralRight F).obj b).obj x)).hom ≫
            (μ (C.centralRight F) b a).app x ≫ ((C.centralRight F).map (s a b)).app x := by
  have h₁ : (β_ (F.obj a) (F.obj b)).inv.f = ((F.obj a).2.β (F.obj b).1).inv := by
    refine (cancel_epi ((F.obj a).2.β (F.obj b).1).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
    exact congrArg Center.Hom.f (β_ (F.obj a) (F.obj b)).hom_inv_id
  have hdm : (δ F a b).f ≫ (μ F a b).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.δ_μ F a b)
  have ht : (μ F b a).f ≫ (F.map (s a b)).f =
      ((F.obj a).2.β (F.obj b).1).inv ≫ (μ F a b).f :=
    (congrArg Center.Hom.f (hs a b)).trans (congrArg (· ≫ _) h₁)
  have hm := (μ F a b).comm x
  have e₁ : μ (inclLeft C.carrier C.carrierᴹᵒᵖ) (F.obj b).1 (F.obj a).1 =
      (𝟙 ((F.obj b).1 ⊗ (F.obj a).1) ×ₘ (λ_ (MonoidalOpposite.mop (𝟙_ C.carrier))).hom) :=
    Prod.ext (by simp) (by simp; rfl)
  simp only [comp_μ, comp_δ, Category.assoc, Functor.map_comp]
  have f₁ : ∀ X Y : DrinfeldCenter C.carrier,
      μ (DrinfeldCenter.forget C.carrier) X Y = 𝟙 _ := fun _ _ ↦ rfl
  have f₂ : ∀ X Y : DrinfeldCenter C.carrier,
      δ (DrinfeldCenter.forget C.carrier) X Y = 𝟙 _ := fun _ _ ↦ rfl
  erw [e₁, f₁, f₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  erw [Category.id_comp]
  exact (centralRight_tensor x (F.obj a).2 ((F.obj b).2.β x) ((F.obj (a ⊗ b)).2.β x)
    (δ F a b).f (μ F a b).f (μ F b a).f (F.map (s a b)).f hdm ht hm).trans
      (Category.assoc _ _ _)

theorem toCentralLeft_tensor (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F b a ≫ F.map (s a b) = (β_ (F.obj b) (F.obj a)).hom ≫ μ F a b)
    (a b : A) (x : C.carrier) :
    (C.toCentralLeft F (a ⊗ b) x).hom =
      (δ (F ⋙ DrinfeldCenter.forget C.carrier) a b ▷ x ≫ (α_ _ _ x).hom) ≫
        (F.obj a).1 ◁ (C.toCentralLeft F b x).hom ≫
          (C.toCentralLeft F a (((C.centralLeft F).obj b).obj x)).hom ≫
            (μ (C.centralLeft F) b a).app x ≫ ((C.centralLeft F).map (s a b)).app x := by
  have hdm : (δ F a b).f ≫ (μ F a b).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.δ_μ F a b)
  have ht : (μ F b a).f ≫ (F.map (s a b)).f =
      ((F.obj b).2.β (F.obj a).1).hom ≫ (μ F a b).f := congrArg Center.Hom.f (hs a b)
  have e₁ : μ (inclRight C.carrier C.carrierᴹᵒᵖ) (MonoidalOpposite.mop (F.obj b).1)
        (MonoidalOpposite.mop (F.obj a).1) =
      ((λ_ (𝟙_ C.carrier)).hom ×ₘ
        𝟙 (MonoidalOpposite.mop (F.obj b).1 ⊗ MonoidalOpposite.mop (F.obj a).1)) :=
    Prod.ext (by simp; rfl) (by simp)
  have f₃ : ((DrinfeldCenter.forget C.carrierᴹᵒᵖ).map
      (μ DrinfeldCenter.mopFunctorInv (F.obj b) (F.obj a))).unmop =
        ((F.obj b).2.β (F.obj a).1).inv :=
    DrinfeldCenter.mopμInvIso_hom (F.obj b) (F.obj a)
  simp only [comp_μ, comp_δ, Category.assoc, Functor.map_comp]
  have f₁ : ∀ X Y : DrinfeldCenter C.carrierᴹᵒᵖ,
      μ (DrinfeldCenter.forget C.carrierᴹᵒᵖ) X Y = 𝟙 _ := fun _ _ ↦ rfl
  have f₂ : ∀ X Y : DrinfeldCenter C.carrier,
      δ (DrinfeldCenter.forget C.carrier) X Y = 𝟙 _ := fun _ _ ↦ rfl
  erw [e₁, f₁, f₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  erw [Category.id_comp]
  have f₄ : (DrinfeldCenter.forget C.carrierᴹᵒᵖ).map
      (μ DrinfeldCenter.mopFunctorInv (F.obj b) (F.obj a)) =
        ((F.obj b).2.β (F.obj a).1).inv.mop := MonoidalOpposite.hom_ext f₃
  erw [f₄]
  exact (centralLeft_tensor x ((F.obj b).2.β (F.obj a).1) (δ F a b).f (μ F a b).f
    (μ F b a).f (F.map (s a b)).f hdm ht).trans (Category.assoc _ _ _)

end TensorCat

end Canon
