import Canon.Other.Proofs.Lemmas.Category.Absorption.Transfer
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Word
import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Monoidal functors and the values of words

A braided monoidal functor carries the value of a word of Frobenius operations at an object to the
value at its image, with the induced product and coproduct.

## Main results

* `FrobeniusWord.map_eval`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj CategoryTheory.Obj
open CategoryTheory.Functor.OplaxMonoidal (δ)

namespace Canon.FrobeniusWord

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : C}

attribute [local instance] CategoryTheory.Functor.obj.instComonObj

/-- A monoidal functor carries a factor in front to a factor in front. -/
theorem map_lift {a b : ℕ} (f : tensorPow A a ⟶ tensorPow A b)
    (g : tensorPow (F.obj A) a ⟶ tensorPow (F.obj A) b)
    (h : F.map f ≫ (tensorPowMapIso F A b).hom = (tensorPowMapIso F A a).hom ≫ g) :
    F.map (lift A f) ≫ (tensorPowMapIso F A (b + 1)).hom =
      (tensorPowMapIso F A (a + 1)).hom ≫ lift (F.obj A) g := by
  have key {Q R : C} {Q' R' : D} (f : Q ⟶ R) (g : Q' ⟶ R') (p : F.obj Q ⟶ Q')
      (r : F.obj R ⟶ R') (h : F.map f ≫ r = p ≫ g) :
      F.map (A ◁ f) ≫ δ F A R ≫ F.obj A ◁ r = (δ F A Q ≫ F.obj A ◁ p) ≫ F.obj A ◁ g := by
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, h,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact key f g _ _ h

/-- The crossing of the first two factors goes to that crossing. -/
theorem map_tensorCrossing [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided]
    (P : C) {P' : D} (p : F.obj P ⟶ P') :
    F.map (tensorCrossing A A P) ≫ δ F A (A ⊗ P) ≫ F.obj A ◁ (δ F A P ≫ F.obj A ◁ p) =
      (δ F A (A ⊗ P) ≫ F.obj A ◁ (δ F A P ≫ F.obj A ◁ p)) ≫
        tensorCrossing (F.obj A) (F.obj A) P' := by
  have hβ : F.map (β_ A A).hom ≫ δ F A A = δ F A A ≫ (β_ (F.obj A) (F.obj A)).hom := by
    rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  have nat : F.obj A ◁ F.obj A ◁ p ≫ tensorCrossing (F.obj A) (F.obj A) P' =
      tensorCrossing (F.obj A) (F.obj A) (F.obj P) ≫ F.obj A ◁ F.obj A ◁ p := by
    simpa using tensorCrossing_naturality (𝟙 (F.obj A)) (𝟙 (F.obj A)) p
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, nat]
  simp only [tensorCrossing, Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight_assoc, hβ,
    comp_whiskerRight_assoc, ← Functor.OplaxMonoidal.associativity_inv_assoc]

variable [MonObj A] [ComonObj A]

/-- A braided monoidal functor carries the value of a word to its value at the image. -/
theorem map_eval [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided] {a b : ℕ}
    (w : FrobeniusWord a b) :
    F.map (w.eval A) ≫ (tensorPowMapIso F A b).hom =
      (tensorPowMapIso F A a).hom ≫ w.eval (F.obj A) := by
  induction w with
  | id n => simp [eval]
  | unit n =>
    have key {P : C} {P' : D} (p : F.obj P ⟶ P') (s : 𝟙_ C ⟶ A) :
        F.map ((λ_ P).inv ≫ s ▷ P) ≫ δ F A P ≫ F.obj A ◁ p =
          p ≫ (λ_ P').inv ≫ (Functor.LaxMonoidal.ε F ≫ F.map s) ▷ P' := by
      rw [Functor.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
        leftUnitor_inv_naturality_assoc, whisker_exchange, comp_whiskerRight_assoc,
        Functor.OplaxMonoidal.left_unitality]
      simp
    exact key (tensorPowMapIso F A n).hom η[A]
  | counit n =>
    have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
        F.map (ε[A] ▷ P ≫ (λ_ P).hom) ≫ p =
          (δ F A P ≫ F.obj A ◁ p) ≫
            (F.map ε[A] ≫ Functor.OplaxMonoidal.η F) ▷ P' ≫ (λ_ P').hom := by
      rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality, comp_whiskerRight_assoc,
        Functor.OplaxMonoidal.δ_natural_left_assoc,
        Functor.OplaxMonoidal.left_unitality_hom_assoc, Functor.map_comp, Category.assoc]
    exact key (tensorPowMapIso F A n).hom
  | mul n =>
    have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
        F.map ((α_ A A P).inv ≫ μ[A] ▷ P) ≫ δ F A P ≫ F.obj A ◁ p =
          (δ F A (A ⊗ P) ≫ F.obj A ◁ (δ F A P ≫ F.obj A ◁ p)) ≫
            (α_ (F.obj A) (F.obj A) P').inv ≫
              (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ▷ P' := by
      simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Functor.OplaxMonoidal.δ_natural_left_assoc,
        associator_inv_naturality_right_assoc, whisker_exchange,
        reassoc_of% (Functor.OplaxMonoidal.associativity_inv (F := F) A A P),
        comp_whiskerRight_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc]
    exact key (tensorPowMapIso F A n).hom
  | comul n =>
    have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
        F.map (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ δ F A (A ⊗ P) ≫
            F.obj A ◁ (δ F A P ≫ F.obj A ◁ p) =
          (δ F A P ≫ F.obj A ◁ p) ≫
            (F.map Δ[A] ≫ δ F A A) ▷ P' ≫ (α_ (F.obj A) (F.obj A) P').hom := by
      simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← Functor.OplaxMonoidal.associativity_assoc,
        ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← associator_naturality_right,
        whisker_exchange_assoc, comp_whiskerRight_assoc]
    exact key (tensorPowMapIso F A n).hom
  | swap k =>
    rename_i n
    induction n with
    | zero => exact k.elim0
    | succ n ih =>
      induction k using Fin.cases with
      | zero => exact map_tensorCrossing _ (tensorPowMapIso F A n).hom
      | succ k => exact map_lift F _ _ (ih k)
  | comp f g hf hg => simp only [eval, Functor.map_comp, Category.assoc, hg, reassoc_of% hf]

end Canon.FrobeniusWord
