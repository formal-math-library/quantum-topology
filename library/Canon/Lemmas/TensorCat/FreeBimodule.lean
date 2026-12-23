import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The free bimodule on one element and units of products of bimodules

`A ⊗ B` is the free `A`–`B`-bimodule on the image of the units.  An element of a bimodule `P`
turns an action of `K` on `P` into a morphism of bimodules `K ⟶ P`.
-/

universe v u

namespace TensorCat.BimoduleModelModels

open CategoryTheory MonoidalCategory MonObj

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

variable (A B : E) [MonObj A] [MonObj B]

/-- The free bimodule on one element. -/
def free : Bimod (Mon.mk A) (Mon.mk B) where
  X := A ⊗ B
  actLeft := (α_ A A B).inv ≫ μ[A] ▷ B
  actRight := (α_ A B B).hom ≫ A ◁ μ[B]
  one_actLeft := by simp [← comp_whiskerRight]
  left_assoc := by
    dsimp
    simp [← comp_whiskerRight, MonObj.mul_assoc]
    monoidal
  actRight_one := by simp [← MonoidalCategory.whiskerLeft_comp]
  right_assoc := by
    dsimp
    simp only [tensor_whiskerLeft, comp_whiskerRight,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp _ (μ[B] ▷ B),
      MonObj.mul_assoc]
    simp
  middle_assoc := by
    dsimp
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
    monoidal

/-- Its generator. -/
def gen : 𝟙_ E ⟶ A ⊗ B :=
  (λ_ (𝟙_ E)).inv ≫ (η[A] ⊗ₘ η[B])

variable {A B}

/-- The map from the free bimodule to an element. -/
def freeHom (K : Bimod (Mon.mk A) (Mon.mk B)) (x : 𝟙_ E ⟶ K.X) : A ⊗ B ⟶ K.X :=
  A ◁ ((λ_ B).inv ≫ x ▷ B ≫ K.actRight) ≫ K.actLeft

theorem freeHom_left (K : Bimod (Mon.mk A) (Mon.mk B)) (x : 𝟙_ E ⟶ K.X) :
    ((α_ A A B).inv ≫ μ[A] ▷ B) ≫ freeHom K x = A ◁ freeHom K x ≫ K.actLeft := by
  simp only [freeHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    K.left_assoc]
  simp

theorem freeHom_right (K : Bimod (Mon.mk A) (Mon.mk B)) (x : 𝟙_ E ⟶ K.X) :
    ((α_ A B B).hom ≫ A ◁ μ[B]) ≫ freeHom K x = freeHom K x ▷ B ≫ K.actRight := by
  simp only [freeHom, comp_whiskerRight, Category.assoc]
  rw [K.middle_assoc]
  have h : μ[B] ≫ (λ_ B).inv ≫ x ▷ B ≫ K.actRight =
      ((λ_ B).inv ≫ x ▷ B ≫ K.actRight) ▷ B ≫ K.actRight := by
    have := K.right_assoc
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, this]
    simp
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h]
  simp

/-- The morphism from the free bimodule to an element. -/
def freeMap (K : Bimod (Mon.mk A) (Mon.mk B)) (x : 𝟙_ E ⟶ K.X) : free A B ⟶ K where
  hom := freeHom K x
  left_act_hom := freeHom_left K x
  right_act_hom := freeHom_right K x

theorem gen_freeMap (K : Bimod (Mon.mk A) (Mon.mk B)) (x : 𝟙_ E ⟶ K.X) :
    gen A B ≫ freeHom K x = x := by
  simp only [gen, freeHom, tensorHom_def, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, K.actRight_one, ← whisker_exchange_assoc, K.one_actLeft]
  simp
  monoidal

theorem eq_freeHom (K : Bimod (Mon.mk A) (Mon.mk B)) (f : A ⊗ B ⟶ K.X)
    (hl : ((α_ A A B).inv ≫ μ[A] ▷ B) ≫ f = A ◁ f ≫ K.actLeft)
    (hr : ((α_ A B B).hom ≫ A ◁ μ[B]) ≫ f = f ▷ B ≫ K.actRight) :
    f = freeHom K (gen A B ≫ f) := by
  simp only [freeHom, gen, comp_whiskerRight, Category.assoc]
  rw [← hr]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← hl]
  simp only [Category.assoc]
  have k₁ : (λ_ B).inv ≫ (λ_ (𝟙_ E)).inv ▷ B ≫ (η[A] ⊗ₘ η[B]) ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] =
      (λ_ B).inv ≫ η[A] ▷ B := by
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    monoidal
  have key : A ◁ (λ_ B).inv ≫ A ◁ η[A] ▷ B ≫ (α_ A A B).inv ≫ μ[A] ▷ B = 𝟙 (A ⊗ B) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    simp
  refine ((Category.id_comp f).symm.trans (congrArg (· ≫ f) key.symm)).trans ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (λ_ B).inv, ← k₁]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

theorem free_hom_ext {K : Bimod (Mon.mk A) (Mon.mk B)} (f : free A B ⟶ K) :
    f.hom = freeHom K (gen A B ≫ f.hom) :=
  eq_freeHom K f.hom f.left_act_hom f.right_act_hom

/-- Multiplication by an element `u` of `P`, followed by a morphism to `P`. -/
def unitInv {K P R : Bimod (Mon.mk A) (Mon.mk B)} (m : K.X ⊗ P.X ⟶ R.X) (g : R ⟶ P)
    (u : 𝟙_ E ⟶ P.X) : K.X ⟶ P.X :=
  (ρ_ K.X).inv ≫ K.X ◁ u ≫ m ≫ g.hom

theorem unitInv_left {K P R : Bimod (Mon.mk A) (Mon.mk B)} (m : K.X ⊗ P.X ⟶ R.X) (g : R ⟶ P)
    (u : 𝟙_ E ⟶ P.X)
    (hm : A ◁ m ≫ R.actLeft = (α_ A K.X P.X).inv ≫ K.actLeft ▷ P.X ≫ m) :
    K.actLeft ≫ unitInv m g u = A ◁ unitInv m g u ≫ P.actLeft := by
  simp only [unitInv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← g.left_act_hom, reassoc_of% hm, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  simp

theorem unitInv_right [BraidedCategory E] {K P R : Bimod (Mon.mk A) (Mon.mk B)} (m : K.X ⊗ P.X ⟶ R.X) (g : R ⟶ P)
    (u : 𝟙_ E ⟶ P.X)
    (hm : m ▷ B ≫ R.actRight = (α_ K.X P.X B).hom ≫ K.X ◁ P.actRight ≫ m)
    (hb : K.actRight ▷ P.X ≫ m =
      (α_ K.X B P.X).hom ≫ K.X ◁ ((β_ P.X B).inv ≫ P.actRight) ≫ m) :
    K.actRight ≫ unitInv m g u = unitInv m g u ▷ B ≫ P.actRight := by
  simp only [unitInv, comp_whiskerRight, Category.assoc]
  rw [← g.right_act_hom, reassoc_of% hm, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    reassoc_of% hb, associator_naturality_right_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have h : B ◁ u ≫ (β_ P.X B).inv ≫ P.actRight =
      (ρ_ B).hom ≫ (λ_ B).inv ≫ u ▷ B ≫ P.actRight := by
    rw [BraidedCategory.braiding_inv_naturality_right_assoc, braiding_inv_tensorUnit_left]
    simp
  rw [h]
  simp

theorem elt_unitInv {K P R : Bimod (Mon.mk A) (Mon.mk B)} (m : K.X ⊗ P.X ⟶ R.X) (g : R ⟶ P)
    (u : 𝟙_ E ⟶ P.X) (x : 𝟙_ E ⟶ K.X) (hl : (λ_ P.X).hom = x ▷ P.X ≫ m ≫ g.hom) :
    x ≫ unitInv m g u = u := by
  simp only [unitInv]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← hl, leftUnitor_naturality]
  simp [unitors_equal]

theorem unitInv_comp {K P R R' : Bimod (Mon.mk A) (Mon.mk B)} (m : K.X ⊗ P.X ⟶ R.X) (g : R ⟶ P)
    (u : 𝟙_ E ⟶ P.X) (f : P ⟶ K) (m' : K.X ⊗ K.X ⟶ R'.X) (r : R ⟶ R') (g' : R' ⟶ K)
    (hnat : m ≫ r.hom = K.X ◁ f.hom ≫ m') (hg : g ≫ f = r ≫ g')
    (hr : (ρ_ K.X).hom = K.X ◁ (u ≫ f.hom) ≫ m' ≫ g'.hom) :
    unitInv m g u ≫ f.hom = 𝟙 K.X := by
  have hg' : g.hom ≫ f.hom = r.hom ≫ g'.hom := congrArg Bimod.Hom.hom hg
  simp only [unitInv, Category.assoc]
  rw [hg', reassoc_of% hnat, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hr]
  simp

end TensorCat.BimoduleModelModels
