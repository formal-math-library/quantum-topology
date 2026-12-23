import Canon.Other.Proofs.Category.MiddleBalance
import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Middle
import Canon.Other.Proofs.Lemmas.Category.TwoSidedTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralAlgebraOpposite

/-!
# Shifting central objects to the other side

In the action of a tensor category on itself from both sides, an object of the centre acts from
the right as it does from the left, by its half-braiding. For a monoidal functor to the centre
this is a monoidal isomorphism between the two actions, once the functor is moved to the centre
of the opposite category.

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

/-- A morphism out of the unit that crosses an object by unitors shifts it to the other side. -/
theorem shift_unit {a : V} (x : V) (e : 𝟙_ V ⟶ a) (β : a ⊗ x ≅ x ⊗ a)
    (h : e ▷ x ≫ β.hom = ((λ_ x).hom ≫ (ρ_ x).inv) ≫ x ◁ e) :
    ((λ_ x).inv ≫ (ρ_ _).inv) ≫ (𝟙 (𝟙_ V ⊗ x) ⊗ₘ e) ≫ (λ_ x).hom ▷ a ≫ β.inv ≫ (ρ_ _).inv =
      ((λ_ x).inv ≫ (ρ_ _).inv) ≫ (e ▷ x ⊗ₘ 𝟙 (𝟙_ V)) := by
  have h' : x ◁ e ≫ β.inv = (ρ_ x).hom ≫ (λ_ x).inv ≫ e ▷ x := by
    rw [Iso.comp_inv_eq]
    simp [h]
  simp only [id_tensorHom, tensorHom_id]
  rw [whisker_exchange_assoc, reassoc_of% h']
  simp

/-- Shifting two objects one after the other is shifting their product, through the half-braiding
of the second at the first. -/
theorem shift_tensor {u v w : V} (x : V) (βu : u ⊗ x ≅ x ⊗ u) (βw : w ⊗ x ≅ x ⊗ w)
    (hv : HalfBraiding v) (m : u ⊗ v ⟶ w)
    (h : m ▷ x ≫ βw.hom = ((α_ u v x).hom ≫ u ◁ (hv.β x).hom ≫ (α_ u x v).inv ≫ βu.hom ▷ v ≫
      (α_ x u v).hom) ≫ x ◁ m) :
    (((α_ (𝟙_ V) (𝟙_ V ⊗ x) u).inv ≫ (α_ (𝟙_ V) (𝟙_ V) x).inv ▷ u) ▷ v ≫ (α_ _ u v).hom) ≫
        ((ρ_ (𝟙_ V)).hom ▷ x ⊗ₘ 𝟙 (u ⊗ v)) ≫ (𝟙 (𝟙_ V) ▷ x ⊗ₘ m) ≫
          (λ_ x).hom ▷ w ≫ βw.inv ≫ (ρ_ _).inv =
      ((λ_ ((𝟙_ V ⊗ x) ⊗ u)).hom ▷ v ≫ (hv.β ((𝟙_ V ⊗ x) ⊗ u)).inv ≫ (ρ_ _).inv) ≫
        (v ◁ ((λ_ x).hom ▷ u ≫ βu.inv ≫ (ρ_ (u ⊗ x)).inv)) ▷ 𝟙_ V ≫
          (((α_ v (u ⊗ x) (𝟙_ V)).inv ≫ (α_ v u x).inv ▷ 𝟙_ V) ▷ 𝟙_ V ≫ (α_ _ _ _).hom) ≫
            (𝟙 (v ⊗ u) ▷ x ⊗ₘ (λ_ (𝟙_ V)).hom) ≫ ((hv.β u).hom ▷ x ⊗ₘ 𝟙 (𝟙_ V)) ≫
              (m ▷ x ⊗ₘ 𝟙 (𝟙_ V)) := by
  have hx : (hv.β ((𝟙_ V ⊗ x) ⊗ u)).inv ≫ v ◁ ((λ_ x).hom ▷ u) =
      ((λ_ x).hom ▷ u) ▷ v ≫ (hv.β (x ⊗ u)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hv.naturality]
  have hβ : (hv.β (x ⊗ u)).inv ≫ v ◁ βu.inv = βu.inv ▷ v ≫ (hv.β (u ⊗ x)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hv.naturality]
  have hux : (hv.β (u ⊗ x)).inv = (α_ u x v).hom ≫ u ◁ (hv.β x).inv ≫ (α_ u v x).inv ≫
      (hv.β u).inv ▷ x ≫ (α_ v u x).hom := by
    rw [← cancel_mono (hv.β (u ⊗ x)).hom, Iso.inv_hom_id, hv.monoidal]
    simp
  have hm : x ◁ m ≫ βw.inv = (α_ x u v).inv ≫ βu.inv ▷ v ≫ (α_ u x v).hom ≫
      u ◁ (hv.β x).inv ≫ (α_ u v x).inv ≫ m ▷ x := by
    rw [Iso.comp_inv_eq]
    simp [h]
  calc _ = (((λ_ _).hom ≫ (λ_ x).hom ▷ u) ▷ v ≫ (α_ x u v).hom ≫ x ◁ m ≫ βw.inv) ≫
        (ρ_ _).inv := by
        simp only [id_whiskerRight, tensorHom_def, Category.assoc]
        monoidal
    _ = (((λ_ _).hom ≫ (λ_ x).hom ▷ u) ▷ v ≫
        ((hv.β (x ⊗ u)).inv ≫ v ◁ βu.inv) ≫ (α_ v u x).inv ≫ (hv.β u).hom ▷ x ≫ m ▷ x) ≫
          (ρ_ _).inv := by
        rw [hm, hβ, hux]
        simp
    _ = ((λ_ ((𝟙_ V ⊗ x) ⊗ u)).hom ▷ v ≫ ((hv.β ((𝟙_ V ⊗ x) ⊗ u)).inv ≫
        v ◁ ((λ_ x).hom ▷ u)) ≫ v ◁ βu.inv ≫ (α_ v u x).inv ≫ (hv.β u).hom ▷ x ≫ m ▷ x) ≫
          (ρ_ _).inv := by
        rw [hx]
        simp
    _ = _ := by
        simp only [id_whiskerRight, tensorHom_def, Category.assoc]
        monoidal

/-- Crossing a pair before shifting is shifting and then crossing it. -/
theorem shift_crossing {v : V} (x c e : V) (hv : HalfBraiding v) :
    ((α_ ((e ⊗ 𝟙_ V) ⊗ x) v c).inv ≫ ((α_ e (𝟙_ V) x).hom ▷ v ≫ (α_ e (𝟙_ V ⊗ x) v).hom) ▷ c) ≫
        (e ◁ ((λ_ x).hom ▷ v ≫ (hv.β x).inv ≫ (ρ_ (v ⊗ x)).inv)) ▷ c ≫
          ((α_ e (v ⊗ x) (𝟙_ V)).inv ≫ (α_ e v x).inv ▷ 𝟙_ V) ▷ c ≫ (α_ _ _ _).hom =
      (((ρ_ e).hom ≫ (λ_ e).inv) ▷ x ⊗ₘ (hv.β c).hom) ≫
        (((α_ ((𝟙_ V ⊗ e) ⊗ x) c v).inv ≫
              ((α_ (𝟙_ V) e x).hom ▷ c ≫ (α_ (𝟙_ V) (e ⊗ x) c).hom) ▷ v) ≫
            ((λ_ ((e ⊗ x) ⊗ c)).hom ▷ v ≫ (hv.β ((e ⊗ x) ⊗ c)).inv ≫ (ρ_ _).inv) ≫
              ((α_ v (e ⊗ x) c).inv ≫ (α_ v e x).inv ▷ c) ▷ 𝟙_ V ≫ (α_ _ _ _).hom) ≫
          ((hv.β e).hom ▷ x ⊗ₘ ((ρ_ c).hom ≫ (λ_ c).inv)) := by
  have h : (hv.β ((e ⊗ x) ⊗ c)).inv = (α_ _ c v).hom ≫ (e ⊗ x) ◁ (hv.β c).inv ≫
      (α_ (e ⊗ x) v c).inv ≫ ((α_ e x v).hom ≫ e ◁ (hv.β x).inv ≫ (α_ e v x).inv ≫
        (hv.β e).inv ▷ x ≫ (α_ v e x).hom) ▷ c ≫ (α_ v _ c).hom := by
    rw [← cancel_mono (hv.β ((e ⊗ x) ⊗ c)).hom, Iso.inv_hom_id, hv.monoidal, hv.monoidal]
    simp
  rw [h]
  symm
  calc _ = ((ρ_ e).hom ▷ x) ▷ (v ⊗ c) ≫ (e ⊗ x) ◁ ((hv.β c).hom ≫ (hv.β c).inv) ≫
        (α_ (e ⊗ x) v c).inv ≫ ((α_ e x v).hom ≫ e ◁ (hv.β x).inv ≫ (α_ e v x).inv ≫
          ((hv.β e).inv ≫ (hv.β e).hom) ▷ x) ▷ c ≫ ((e ⊗ v) ⊗ x) ◁ (λ_ c).inv := by
        simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id, Iso.inv_hom_id]
        simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.comp_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal

end

namespace TensorCat

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)

/-- A central object acts from the right as it does from the left. -/
noncomputable def centralShift (z : DrinfeldCenter C.carrier) :
    C.twoSidedTensor.obj (z.1, MonoidalOpposite.mop (𝟙_ C.carrier)) ≅
      C.twoSidedTensor.obj (𝟙_ C.carrier, MonoidalOpposite.mop z.1) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun x ↦ whiskerRightIso (λ_ x) z.1 ≪≫ (z.2.β x).symm ≪≫ (ρ_ _).symm) fun {x y} g ↦ by
      change (𝟙_ C.carrier ◁ g) ▷ z.1 ≫ (λ_ y).hom ▷ z.1 ≫ (z.2.β y).inv ≫ (ρ_ _).inv =
        ((λ_ x).hom ▷ z.1 ≫ (z.2.β x).inv ≫ (ρ_ _).inv) ≫ (z.1 ◁ g) ▷ 𝟙_ C.carrier
      rw [← comp_whiskerRight_assoc, leftUnitor_naturality, comp_whiskerRight_assoc]
      have h : g ▷ z.1 ≫ (z.2.β y).inv = (z.2.β x).inv ≫ z.1 ◁ g := by
        rw [Iso.comp_inv_eq, Category.assoc, z.2.naturality, Iso.inv_hom_id_assoc]
      rw [reassoc_of% h]
      simp)

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  (F : B ⥤ DrinfeldCenter C.carrier) [F.Monoidal]

/-- The right action through a monoidal functor to the centre is the left action through it, moved
to the centre of the opposite. -/
noncomputable def rightShift :
    (F ⋙ DrinfeldCenter.forget C.carrier) ⋙ inclLeft C.carrier C.carrierᴹᵒᵖ ⋙ C.twoSidedTensor ≅
      ((F ⋙ DrinfeldCenter.mopFunctor) ⋙ DrinfeldCenter.forget C.carrierᴹᵒᵖ) ⋙
        inclRight C.carrier C.carrierᴹᵒᵖ ⋙ C.twoSidedTensor :=
  NatIso.ofComponents (fun b ↦ C.centralShift (F.obj b)) fun {b b'} f ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
      change ((𝟙 (𝟙_ C.carrier) ▷ x) ⊗ₘ (F.map f).f) ≫ (λ_ x).hom ▷ (F.obj b').1 ≫
          ((F.obj b').2.β x).inv ≫ (ρ_ _).inv =
        ((λ_ x).hom ▷ (F.obj b).1 ≫ ((F.obj b).2.β x).inv ≫ (ρ_ _).inv) ≫
          (((F.map f).f ▷ x) ⊗ₘ 𝟙 (𝟙_ C.carrier))
      have h : x ◁ (F.map f).f ≫ ((F.obj b').2.β x).inv =
          ((F.obj b).2.β x).inv ≫ (F.map f).f ▷ x := by
        rw [Iso.comp_inv_eq, Category.assoc, (F.map f).comm, Iso.inv_hom_id_assoc]
      simp only [id_whiskerRight, id_tensorHom, tensorHom_id, Category.assoc]
      rw [whisker_exchange_assoc, reassoc_of% h]
      simp))

/-- The shift is monoidal. -/
instance rightShift_isMonoidal : NatTrans.IsMonoidal (C.rightShift F).hom where
  unit := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
    have h := (ε F).comm x
    have e₁ : ε (inclLeft C.carrier C.carrierᴹᵒᵖ) = 𝟙 (𝟙_ (C.carrier × C.carrierᴹᵒᵖ)) :=
      Prod.ext (by simp) (by simp; rfl)
    have e₂ : ε (inclRight C.carrier C.carrierᴹᵒᵖ) = 𝟙 (𝟙_ (C.carrier × C.carrierᴹᵒᵖ)) :=
      Prod.ext (by simp; rfl) (by simp)
    simp only [comp_ε, Category.assoc, Functor.map_comp, e₁, e₂]
    change ((λ_ x).inv ≫ (ρ_ _).inv) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ (ε F).f) ≫
          (λ_ x).hom ▷ (F.obj (𝟙_ B)).1 ≫ ((F.obj (𝟙_ B)).2.β x).inv ≫ (ρ_ _).inv =
      ((λ_ x).inv ≫ (ρ_ _).inv) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
          ((ε F).f ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier))
    simp only [id_whiskerRight, id_tensorHom_id, Category.id_comp]
    exact shift_unit x (ε F).f ((F.obj (𝟙_ B)).2.β x) h))
  tensor a b := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
    have e₁ : μ (inclLeft C.carrier C.carrierᴹᵒᵖ) (F.obj a).1 (F.obj b).1 =
        (𝟙 ((F.obj a).1 ⊗ (F.obj b).1) ×ₘ (λ_ (MonoidalOpposite.mop (𝟙_ C.carrier))).hom) :=
      Prod.ext (by simp) (by simp; rfl)
    have e₂ : μ (inclRight C.carrier C.carrierᴹᵒᵖ) (MonoidalOpposite.mop (F.obj a).1)
          (MonoidalOpposite.mop (F.obj b).1) =
        ((λ_ (𝟙_ C.carrier)).hom ×ₘ
          𝟙 (MonoidalOpposite.mop (F.obj a).1 ⊗ MonoidalOpposite.mop (F.obj b).1)) :=
      Prod.ext (by simp; rfl) (by simp)
    have f₁ : ∀ X Y : DrinfeldCenter C.carrier,
        μ (DrinfeldCenter.forget C.carrier) X Y = 𝟙 _ := fun _ _ ↦ rfl
    have f₂ : ∀ X Y : DrinfeldCenter C.carrierᴹᵒᵖ,
        μ (DrinfeldCenter.forget C.carrierᴹᵒᵖ) X Y = 𝟙 _ := fun _ _ ↦ rfl
    simp only [comp_μ, Category.assoc, Functor.map_comp]
    erw [e₁, e₂, f₁, f₂, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    have h := (μ F a b).comm x
    exact (shift_tensor x ((F.obj a).2.β x) ((F.obj (a ⊗ b)).2.β x) (F.obj b).2 (μ F a b).f h).trans
      (Category.assoc _ _ _).symm))

omit [MonoidalCategory B] [F.Monoidal] in
/-- The shift crosses pairs by the half-braidings. -/
theorem rightShift_crossing (b : B) (y : C.carrier × C.carrierᴹᵒᵖ) :
    δ C.twoSidedTensor ((F.obj b).1, MonoidalOpposite.mop (𝟙_ C.carrier)) y ≫
        (C.rightShift F).hom.app b ▷ C.twoSidedTensor.obj y ≫
          μ C.twoSidedTensor (𝟙_ C.carrier, MonoidalOpposite.mop (F.obj b).1) y =
      C.twoSidedTensor.map
          (((F.obj b).2.β y.1).hom ×ₘ ((𝟙_ (DrinfeldCenter C.carrierᴹᵒᵖ)).2.β y.2).hom) ≫
        whiskeredMiddle (l := fun b ↦ ((F.obj b).1, MonoidalOpposite.mop (𝟙_ C.carrier)))
          (r := fun b ↦ (𝟙_ C.carrier, MonoidalOpposite.mop (F.obj b).1)) C.twoSidedTensor
          (fun b ↦ (C.rightShift F).hom.app b) y b ≫
        C.twoSidedTensor.map (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).inv ×ₘ
          ((DrinfeldCenter.mopFunctor.obj (F.obj b)).2.β y.2).inv) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦
    shift_crossing x y.1 y.2.unmop (F.obj b).2))

end TensorCat

end Canon
