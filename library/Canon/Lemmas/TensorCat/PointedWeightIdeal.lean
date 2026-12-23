/-
The tensor ideal of a monoidal functor to a pointed category.
-/
import Canon.Lemmas.TensorCat.Pointed
import Canon.TensorCat.FreeLinear
import Canon.TensorCat.GeneratedIdeal

/-!
# The weight of a monoidal functor to a pointed category

A monoidal functor `L` from a monoidal category `C` to the pointed category of a bicharacter with
values in a field `k` gives every combination of morphisms of `C` the scalar sum of their images.

* `TensorCat.Pointed.weight`: this scalar.
* `TensorCat.Pointed.weightIdeal`: the combinations of weight zero, a tensor ideal.
-/

universe v u w g

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat.Pointed

variable {G : Type g} {k : Type w} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  {C : Type u} [Category.{v} C] (L : C ⥤ Pointed b)

/-- The sum of the scalars of the images, with the coefficients of the combination. -/
def weight (X Y : FreeLinear k C) : (X ⟶ Y) →ₗ[k] k :=
  Finsupp.linearCombination k fun f : X.obj ⟶ Y.obj => scalar (L.map f)

theorem weight_single {X Y : FreeLinear k C} (f : X.obj ⟶ Y.obj) :
    weight L X Y (FreeLinear.single f) = scalar (L.map f) :=
  (Finsupp.linearCombination_single k 1 f).trans (one_mul _)

theorem weight_id (X : FreeLinear k C) : weight L X X (𝟙 X) = 1 := by
  rw [← FreeLinear.single_id, weight_single, L.map_id, scalar_id]

theorem weight_comp {X Y Z : FreeLinear k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    weight L X Z (f ≫ g) = weight L X Y f * weight L Y Z g := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | hsingle g => simp [weight_single]
    | _ => simp_all [mul_add, mul_left_comm]
  | _ => simp_all [add_mul, mul_assoc]

variable [MonoidalCategory C] [L.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem weight_tensorHom {X Y Z T : FreeLinear k C} (f : X ⟶ Y) (g : Z ⟶ T) :
    weight L (X ⊗ Z) (Y ⊗ T) (f ⊗ₘ g) =
      scalar (δ L X.obj Z.obj) * (weight L X Y f * weight L Z T g) *
        scalar (μ L Y.obj T.obj) := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | hsingle g =>
      rw [FreeLinear.tensorHom_single, weight_single, weight_single, weight_single,
        Functor.Monoidal.map_tensor, scalar_comp, scalar_comp, scalar_tensorHom, ← mul_assoc]
    | _ => simp_all [MonoidalCategory.tensorHom_def, mul_add, add_mul, mul_left_comm, mul_assoc]
  | _ => simp_all [MonoidalCategory.tensorHom_def, add_mul, mul_add, mul_left_comm, mul_assoc]

/-- The combinations of weight zero form a tensor ideal. -/
def weightIdeal : TensorIdeal k (FreeLinear k C) where
  hom X Y := LinearMap.ker (weight L X Y)
  comp_mem {X Y Z α} hα β γ := by
    simp only [LinearMap.mem_ker] at hα ⊢
    simp [weight_comp, hα]
  tensor_mem {X Y Z T α} hα β := by
    simp only [LinearMap.mem_ker] at hα ⊢
    simp [weight_tensorHom, hα]

theorem mem_weightIdeal {X Y : FreeLinear k C} (f : X ⟶ Y) :
    f ∈ (weightIdeal L).hom X Y ↔ weight L X Y f = 0 :=
  Iff.rfl

end TensorCat.Pointed

end
