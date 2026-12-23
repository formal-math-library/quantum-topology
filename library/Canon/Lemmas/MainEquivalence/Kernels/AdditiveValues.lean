import Canon.Lemmas.MainEquivalence.Kernels.ValueTensors
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Products of maps between values are additive

Let the maps between the values of an additive functor on a monoidal category with sums have
products.  As these are compatible with the values of maps, they are additive in both factors.

## Main result

* `CategoryTheory.ValueTensor.monoidalPreadditive_of_additive`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C] {D : Type u₂}
  [Category.{v₂} D] [Preadditive D]

/-- An operation on the maps between values of an additive functor is additive if it is compatible
with the values of maps and their images under another additive functor. -/
theorem map_add_of_comp (K : C ⥤ D) [K.Additive] (T : C ⥤ D) [T.Additive] {B : C} {Z : D}
    (t : ∀ {A : C}, (K.obj A ⟶ K.obj B) → (T.obj A ⟶ Z))
    (ht : ∀ {A A' : C} (a : A ⟶ A') (f : K.obj A' ⟶ K.obj B), t (K.map a ≫ f) = T.map a ≫ t f)
    {A : C} (f g : K.obj A ⟶ K.obj B) : t (f + g) = t f + t g := by
  let h : K.obj (A ⊞ A) ⟶ K.obj B := K.map biprod.fst ≫ f + K.map biprod.snd ≫ g
  have h₁ : K.map biprod.inl ≫ h = f := by
    simp only [h, Preadditive.comp_add, ← K.map_comp_assoc, biprod.inl_fst, biprod.inl_snd,
      K.map_id, K.map_zero, Category.id_comp, zero_comp, add_zero]
  have h₂ : K.map biprod.inr ≫ h = g := by
    simp only [h, Preadditive.comp_add, ← K.map_comp_assoc, biprod.inr_fst, biprod.inr_snd,
      K.map_id, K.map_zero, Category.id_comp, zero_comp, zero_add]
  have h₃ : K.map (biprod.lift (𝟙 A) (𝟙 A)) ≫ h = f + g := by
    simp only [h, Preadditive.comp_add, ← K.map_comp_assoc, biprod.lift_fst, biprod.lift_snd,
      K.map_id, Category.id_comp]
  have h₄ : t h = T.map biprod.fst ≫ t f + T.map biprod.snd ≫ t g := by
    rw [← h₁, ← h₂, ht, ht, ← T.map_comp_assoc, ← T.map_comp_assoc, ← Preadditive.add_comp,
      ← T.map_add, biprod.total, T.map_id, Category.id_comp]
  rw [← h₃, ht, h₄, Preadditive.comp_add, ← T.map_comp_assoc, ← T.map_comp_assoc, biprod.lift_fst,
    biprod.lift_snd, T.map_id, Category.id_comp, Category.id_comp]

/-- **Products of maps between values of an additive functor are additive.** -/
theorem ValueTensor.monoidalPreadditive_of_additive [MonoidalCategory C] [MonoidalPreadditive C]
    {K : C ⥤ D} [K.Additive] (m : ValueTensor K) : MonoidalPreadditive m.Values :=
  m.monoidalPreadditive
    (fun E f g => map_add_of_comp K (tensorLeft E ⋙ K) (fun f => m.tensor (𝟙 (K.obj E)) f)
      (fun a f => by
        change _ = K.map (E ◁ a) ≫ _
        rw [← id_tensorHom, ← m.tensor_map, m.tensor_comp, K.map_id, Category.id_comp]) f g)
    (fun E f g => map_add_of_comp K (tensorRight E ⋙ K) (fun f => m.tensor f (𝟙 (K.obj E)))
      (fun a f => by
        change _ = K.map (a ▷ E) ≫ _
        rw [← tensorHom_id, ← m.tensor_map, m.tensor_comp, K.map_id, Category.id_comp]) f g)

end CategoryTheory
