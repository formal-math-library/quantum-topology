import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Int
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Sections of products with shifted values

Let `z` be a map from the unit to a product `Q ⊗ Y`. It turns maps from `Y` into sections of
products with `Q`. If this is bijective for the maps to `W`, it is bijective for the maps from the
shift `Y ⊗ 𝟙⟦a⟧` to that of `W`.

## Main results

* `SatakeTheory.MainEquivalence.bijective_whiskerRight`: products with an invertible object.
* `SatakeTheory.MainEquivalence.exists_vectors_of_products`: sequences of vectors.
* `SatakeTheory.MainEquivalence.bijective_shift_unit`: shifts.
* `SatakeTheory.MainEquivalence.bijective_comp_of_adjunction`: compositions, read by an adjunction.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Sections of products as maps, after a product with an invertible object. -/
theorem bijective_whiskerRight {Q Y W R J : C} [(tensorRight J).Full] [(tensorRight J).Faithful]
    {z : 𝟙_ C ⟶ Q ⊗ Y} (s : W ⊗ J ≅ R) (h : Function.Bijective fun g : Y ⟶ W => z ≫ Q ◁ g) :
    Function.Bijective fun f : Y ⊗ J ⟶ R => (λ_ J).inv ≫ z ▷ J ≫ (α_ Q Y J).hom ≫ Q ◁ f := by
  let e (A B : C) : (A ⟶ B) ≃ (A ⊗ J ⟶ B ⊗ J) :=
    (Functor.FullyFaithful.ofFullyFaithful (tensorRight J)).homEquiv
  refine (Function.Bijective.of_comp_iff _ ((e Y W).trans s.homToEquiv).bijective).1 ?_
  convert ((e _ _).trans ((λ_ J).homFromEquiv.trans
    (α_ Q W J ≪≫ whiskerLeftIso Q s).homToEquiv)).bijective.comp h using 1
  funext g
  simp [e, Functor.FullyFaithful.homEquiv]

/-- **Vectors in products**, carried along isomorphisms. -/
theorem exists_vectors_of_products {Q : ℕ → C} {V : C} {κ : ∀ n, Q n ⟶ Q (n + 1) ⊗ V} {A : ℕ → C}
    {p : ∀ n, V ⊗ A n ⟶ A (n + 1)} {W : C} {z : ∀ n, 𝟙_ C ⟶ Q n ⊗ A n ⊗ W}
    (hz : ∀ n, z n ≫ κ n ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ p n ▷ W) = z (n + 1))
    {I Y : C} (y : W ⊗ I ≅ Y) {B : ℕ → C} (β : ∀ n, A n ⊗ Y ≅ B n) {s : ∀ n, V ⊗ B n ⟶ B (n + 1)}
    (hs : ∀ n, _ ◁ (β n).hom ≫ s n = (α_ _ _ _).inv ≫ p n ▷ Y ≫ (β (n + 1)).hom) :
    ∃ q : ∀ n, I ⟶ Q n ⊗ B n,
      (∀ n, q n ≫ κ n ▷ _ ≫ (α_ _ _ _).hom ≫ Q (n + 1) ◁ s n = q (n + 1)) ∧
      ∀ (n : ℕ) {T : C}, (Function.Bijective fun f : (A n ⊗ W) ⊗ I ⟶ T =>
          (λ_ _).inv ≫ z n ▷ _ ≫ (α_ _ _ _).hom ≫ Q n ◁ f) →
        Function.Bijective fun f : B n ⟶ T => q n ≫ Q n ◁ f := by
  let b (n : ℕ) : (A n ⊗ W) ⊗ I ≅ B n := α_ _ _ _ ≪≫ whiskerLeftIso _ y ≪≫ β n
  refine ⟨fun n => (λ_ _).inv ≫ z n ▷ _ ≫ (α_ _ _ _).hom ≫ Q n ◁ (b n).hom, fun n => ?_,
    fun n T h => ?_⟩
  · have h : V ◁ (b n).hom ≫ s n = (α_ _ _ _).inv ≫ ((α_ _ _ _).inv ≫ p n ▷ W) ▷ I ≫
        (b (n + 1)).hom := by
      simp only [b, Iso.trans_hom, whiskerLeftIso_hom, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, hs]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      monoidal
    beta_reduce
    rw [← hz n]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, h]
    generalize (b (n + 1)).hom = b'
    monoidal
  · refine (Function.Bijective.of_comp_iff _ (b n).homFromEquiv.bijective).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_)) h
    simp

variable [HasShift C ℤ] [∀ M : C, (tensorLeft M).CommShift ℤ]

/-- Sections of products as maps, after a shift. -/
theorem bijective_shift_unit {Q Y W R : C} {z : 𝟙_ C ⟶ Q ⊗ Y} {a : ℤ} (s : W⟦a⟧ ≅ R)
    (h : Function.Bijective fun g : Y ⟶ W => z ≫ Q ◁ g) :
    Function.Bijective fun f : Y ⊗ (𝟙_ C)⟦a⟧ ⟶ R =>
      (λ_ _).inv ≫ z ▷ _ ≫ (α_ Q Y _).hom ≫ Q ◁ f := by
  have hJ {a b : ℤ} (h : a + b = 0) : (𝟙_ C)⟦a⟧ ⊗ (𝟙_ C)⟦b⟧ ≅ 𝟙_ C :=
    ((tensorLeft ((𝟙_ C)⟦a⟧)).commShiftIso b).app (𝟙_ C) ≪≫
      (shiftFunctor C b).mapIso (ρ_ ((𝟙_ C)⟦a⟧)) ≪≫ (shiftFunctorCompIsoId C a b h).app (𝟙_ C)
  have := tensorRight_isEquivalence_of_inverse (hJ (neg_add_cancel a)) (hJ (add_neg_cancel a))
  exact bijective_whiskerRight (((tensorLeft W).commShiftIso a).app (𝟙_ C) ≪≫
    (shiftFunctor C a).mapIso (ρ_ W) ≪≫ s) h

end Monoidal

/-- Compositions with the image of a map, read by an adjunction. -/
theorem bijective_comp_of_adjunction {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (a : F ⊣ G) {A B : C} {φ : A ⟶ B} {T : D}
    (h : Function.Bijective fun g : F.obj B ⟶ T => F.map φ ≫ g) :
    Function.Bijective fun g : B ⟶ G.obj T => φ ≫ g := by
  refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
    ((a.homEquiv A T).bijective.comp (h.comp (a.homEquiv B T).symm.bijective))
  simp [a.homEquiv_naturality_left]

end SatakeTheory.MainEquivalence
