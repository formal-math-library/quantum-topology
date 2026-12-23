/-
The laws of the inverse of a coherent family of lineator isomorphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Lineator isomorphisms and their inverses

Mathlib's `CategoryTheory.Functor.LeftLinear` asks for two families of morphisms
`μₗ : c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` and `δₗ : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m`, inverse to each other, each
with its naturality, associativity and unit laws. When the `δₗ` are the components of
isomorphisms `e c m : F (c ⊙ₗ m) ≅ c ⊙ₗ F m` that are natural, associative and unital, the
unit law also holds in the inverted form that Mathlib asks of `δₗ`, and the inverses satisfy
the four laws asked of `μₗ` (`TensorCat.leftLineator_inv_laws`). The same holds for right
actions (`TensorCat.rightLineator_inv_laws`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

/-- For isomorphisms `e c m : F (c ⊙ₗ m) ≅ c ⊙ₗ F m` that are natural in both variables,
associative and unital: the unit law in inverted form, and the naturality in both variables,
the associativity and the unit law of the inverse isomorphisms. -/
theorem leftLineator_inv_laws {C : Type*} [Category C] [MonoidalCategory C] {M N : Type*}
    [Category M] [Category N] [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    (e : ∀ (c : C) (m : M), F.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.obj m)
    (naturality_left : ∀ {c c' : C} (f : c ⟶ c') (m : M),
      F.map (f ⊵ₗ m) ≫ (e c' m).hom = (e c m).hom ≫ f ⊵ₗ F.obj m)
    (naturality_right : ∀ (c : C) {m m' : M} (f : m ⟶ m'),
      F.map (c ⊴ₗ f) ≫ (e c m').hom = (e c m).hom ≫ c ⊴ₗ F.map f)
    (associativity : ∀ (c c' : C) (m : M),
      (e (c ⊗ c') m).hom ≫ (αₗ c c' (F.obj m)).hom =
        F.map (αₗ c c' m).hom ≫ (e c (c' ⊙ₗ m)).hom ≫ c ⊴ₗ (e c' m).hom)
    (unitality : ∀ m : M, (e (𝟙_ C) m).hom ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom) :
    (∀ m : M, (λₗ (F.obj m)).inv = F.map (λₗ m).inv ≫ (e (𝟙_ C) m).hom) ∧
      (∀ {c c' : C} (f : c ⟶ c') (m : M),
        f ⊵ₗ F.obj m ≫ (e c' m).inv = (e c m).inv ≫ F.map (f ⊵ₗ m)) ∧
      (∀ (c : C) {m m' : M} (f : m ⟶ m'),
        c ⊴ₗ F.map f ≫ (e c m').inv = (e c m).inv ≫ F.map (c ⊴ₗ f)) ∧
      (∀ (c c' : C) (m : M), (e (c ⊗ c') m).inv ≫ F.map (αₗ c c' m).hom =
        (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (e c' m).inv ≫ (e c (c' ⊙ₗ m)).inv) ∧
      ∀ m : M, (λₗ (F.obj m)).hom = (e (𝟙_ C) m).inv ≫ F.map (λₗ m).hom := by
  refine ⟨fun m => ?_, fun f m => ?_, fun c _ _ f => ?_, fun c c' m => ?_, fun m => ?_⟩
  · rw [← cancel_mono (λₗ (F.obj m)).hom, Iso.inv_hom_id, Category.assoc, unitality,
      ← F.map_comp, Iso.inv_hom_id, F.map_id]
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  · rw [Iso.inv_comp_eq, reassoc_of% associativity c c' m]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
  · rw [← unitality m, Iso.inv_hom_id_assoc]

/-- For isomorphisms `e m c : F (m ⊙ᵣ c) ≅ F m ⊙ᵣ c` that are natural in both variables,
associative and unital: the unit law in inverted form, and the naturality in both variables,
the associativity and the unit law of the inverse isomorphisms. -/
theorem rightLineator_inv_laws {C : Type*} [Category C] [MonoidalCategory C] {M N : Type*}
    [Category M] [Category N] [MonoidalRightAction C M] [MonoidalRightAction C N] (F : M ⥤ N)
    (e : ∀ (m : M) (c : C), F.obj (m ⊙ᵣ c) ≅ F.obj m ⊙ᵣ c)
    (naturality_right : ∀ (m : M) {c c' : C} (f : c ⟶ c'),
      F.map (m ⊴ᵣ f) ≫ (e m c').hom = (e m c).hom ≫ F.obj m ⊴ᵣ f)
    (naturality_left : ∀ {m m' : M} (f : m ⟶ m') (c : C),
      F.map (f ⊵ᵣ c) ≫ (e m' c).hom = (e m c).hom ≫ F.map f ⊵ᵣ c)
    (associativity : ∀ (m : M) (c c' : C),
      (e m (c ⊗ c')).hom ≫ (αᵣ (F.obj m) c c').hom =
        F.map (αᵣ m c c').hom ≫ (e (m ⊙ᵣ c) c').hom ≫ (e m c).hom ⊵ᵣ c')
    (unitality : ∀ m : M, (e m (𝟙_ C)).hom ≫ (ρᵣ (F.obj m)).hom = F.map (ρᵣ m).hom) :
    (∀ m : M, (ρᵣ (F.obj m)).inv = F.map (ρᵣ m).inv ≫ (e m (𝟙_ C)).hom) ∧
      (∀ (m : M) {c c' : C} (f : c ⟶ c'),
        F.obj m ⊴ᵣ f ≫ (e m c').inv = (e m c).inv ≫ F.map (m ⊴ᵣ f)) ∧
      (∀ {m m' : M} (f : m ⟶ m') (c : C),
        F.map f ⊵ᵣ c ≫ (e m' c).inv = (e m c).inv ≫ F.map (f ⊵ᵣ c)) ∧
      (∀ (m : M) (c c' : C), (e m (c ⊗ c')).inv ≫ F.map (αᵣ m c c').hom =
        (αᵣ (F.obj m) c c').hom ≫ (e m c).inv ⊵ᵣ c' ≫ (e (m ⊙ᵣ c) c').inv) ∧
      ∀ m : M, (ρᵣ (F.obj m)).hom = (e m (𝟙_ C)).inv ≫ F.map (ρᵣ m).hom := by
  refine ⟨fun m => ?_, fun m _ _ f => ?_, fun f c => ?_, fun m c c' => ?_, fun m => ?_⟩
  · rw [← cancel_mono (ρᵣ (F.obj m)).hom, Iso.inv_hom_id, Category.assoc, unitality,
      ← F.map_comp, Iso.inv_hom_id, F.map_id]
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  · rw [Iso.inv_comp_eq, reassoc_of% associativity m c c']
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc]
  · rw [← unitality m, Iso.inv_hom_id_assoc]

end TensorCat
