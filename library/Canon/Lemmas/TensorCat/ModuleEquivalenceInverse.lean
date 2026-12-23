/-
The module structure on the inverse of an equivalence whose functor is a module functor.
-/
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The inverse of an equivalence of module categories

Let a monoidal category `C` act on the categories `M` and `N`, and let `e : N ≌ M` be an
equivalence of categories whose functor `F` is a module functor.  Then the inverse `K` of `e` is
a module functor as well: its structure morphisms `K (c ⊙ₗ m) ≅ c ⊙ₗ K m` are the morphisms
whose images under `F` are the composites of the counit `ε`, the action of `c` on `ε` and the
structure morphisms of `F`.  With this structure the counit and the unit of `e` are morphisms of
module functors.

## Main definitions

* `TensorCat.inverseLeftLinear e`: the module structure on `e.inverse`.

## Main results

* `TensorCat.map_δₗ_inverse_comp_counit`: the counit of `e` is a morphism of module functors.
* `TensorCat.unit_comp_map_δₗ_comp_δₗ_inverse`: the unit of `e` is a morphism of module
  functors.
-/

universe u₂ v₂ u₃ v₁ u₁ v₃

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

section Inverse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

section Lineators

variable (e : N ≌ M) [e.functor.LeftLinear C]

/-- The lax structure morphism `c ⊙ₗ K m ⟶ K (c ⊙ₗ m)` of the inverse `K` of an equivalence
whose functor `F` is a module functor: the morphism whose image under `F` is
`δₗ F c (K m) ≫ c ⊴ₗ ε ≫ ε⁻¹`. -/
noncomputable def inverseμₗ (c : C) (m : M) :
    c ⊙ₗ e.inverse.obj m ⟶ e.inverse.obj (c ⊙ₗ m) :=
  e.functor.preimage (δₗ e.functor c (e.inverse.obj m) ≫ c ⊴ₗ e.counit.app m ≫
    e.counitInv.app (c ⊙ₗ m))

/-- The oplax structure morphism `K (c ⊙ₗ m) ⟶ c ⊙ₗ K m` of the inverse `K` of an equivalence
whose functor `F` is a module functor: the morphism whose image under `F` is
`ε ≫ c ⊴ₗ ε⁻¹ ≫ μₗ F c (K m)`. -/
noncomputable def inverseδₗ (c : C) (m : M) :
    e.inverse.obj (c ⊙ₗ m) ⟶ c ⊙ₗ e.inverse.obj m :=
  e.functor.preimage (e.counit.app (c ⊙ₗ m) ≫ c ⊴ₗ e.counitInv.app m ≫
    μₗ e.functor c (e.inverse.obj m))

/-- The image under the functor of the lax structure morphism of the inverse. -/
theorem map_inverseμₗ (c : C) (m : M) :
    e.functor.map (inverseμₗ e c m) = δₗ e.functor c (e.inverse.obj m) ≫
      c ⊴ₗ e.counit.app m ≫ e.counitInv.app (c ⊙ₗ m) :=
  e.functor.map_preimage _

/-- The image under the functor of the oplax structure morphism of the inverse. -/
theorem map_inverseδₗ (c : C) (m : M) :
    e.functor.map (inverseδₗ e c m) = e.counit.app (c ⊙ₗ m) ≫ c ⊴ₗ e.counitInv.app m ≫
      μₗ e.functor c (e.inverse.obj m) :=
  e.functor.map_preimage _

/-- The two structure morphisms of the inverse are inverse to each other. -/
@[reassoc]
theorem inverseμₗ_comp_inverseδₗ (c : C) (m : M) :
    inverseμₗ e c m ≫ inverseδₗ e c m = 𝟙 _ := by
  apply e.functor.map_injective
  rw [e.functor.map_comp, map_inverseμₗ, map_inverseδₗ, e.functor.map_id]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.id_obj]
  rw [← actionHomRight_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- The two structure morphisms of the inverse are inverse to each other, in the other
order. -/
@[reassoc]
theorem inverseδₗ_comp_inverseμₗ (c : C) (m : M) :
    inverseδₗ e c m ≫ inverseμₗ e c m = 𝟙 _ := by
  apply e.functor.map_injective
  rw [e.functor.map_comp, map_inverseμₗ, map_inverseδₗ, e.functor.map_id]
  simp only [Category.assoc, μₗ_comp_δₗ_assoc]
  rw [← actionHomRight_comp_assoc, Iso.inv_hom_id_app]
  simp

/-- The lax structure morphism of the inverse is natural in the acting object. -/
theorem inverseμₗ_naturality_left {c c' : C} (f : c ⟶ c') (m : M) :
    f ⊵ₗ e.inverse.obj m ≫ inverseμₗ e c' m = inverseμₗ e c m ≫ e.inverse.map (f ⊵ₗ m) := by
  apply e.functor.map_injective
  rw [e.functor.map_comp, e.functor.map_comp, map_inverseμₗ, map_inverseμₗ,
    δₗ_naturality_left_assoc, ← action_exchange_assoc]
  simp

/-- The lax structure morphism of the inverse is natural in the object acted on. -/
theorem inverseμₗ_naturality_right (c : C) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ e.inverse.map f ≫ inverseμₗ e c m' = inverseμₗ e c m ≫ e.inverse.map (c ⊴ₗ f) := by
  apply e.functor.map_injective
  rw [e.functor.map_comp, e.functor.map_comp, map_inverseμₗ, map_inverseμₗ,
    δₗ_naturality_right_assoc, ← actionHomRight_comp_assoc]
  simp

/-- The lax structure morphism of the inverse is compatible with the associativity
isomorphisms of the two actions. -/
theorem inverseμₗ_associativity (c c' : C) (m : M) :
    inverseμₗ e (c ⊗ c') m ≫ e.inverse.map (αₗ c c' m).hom =
      (αₗ c c' (e.inverse.obj m)).hom ≫ c ⊴ₗ inverseμₗ e c' m ≫ inverseμₗ e c (c' ⊙ₗ m) := by
  apply e.functor.map_injective
  simp only [e.functor.map_comp, map_inverseμₗ, Category.assoc, δₗ_naturality_right_assoc]
  rw [← actionHomRight_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
  simp

/-- The lax structure morphism of the inverse is compatible with the unit isomorphisms of the
two actions. -/
theorem inverseμₗ_unitality (m : M) :
    (λₗ (e.inverse.obj m)).hom = inverseμₗ e (𝟙_ C) m ≫ e.inverse.map (λₗ m).hom := by
  apply e.functor.map_injective
  simp only [e.functor.map_comp, map_inverseμₗ, Category.assoc]
  simp

/-- The oplax structure morphism of the inverse is natural in the acting object. -/
theorem inverseδₗ_naturality_left {c c' : C} (f : c ⟶ c') (m : M) :
    e.inverse.map (f ⊵ₗ m) ≫ inverseδₗ e c' m = inverseδₗ e c m ≫ f ⊵ₗ e.inverse.obj m := by
  calc e.inverse.map (f ⊵ₗ m) ≫ inverseδₗ e c' m
      = inverseδₗ e c m ≫ (inverseμₗ e c m ≫ e.inverse.map (f ⊵ₗ m)) ≫ inverseδₗ e c' m := by
        rw [Category.assoc, inverseδₗ_comp_inverseμₗ_assoc]
    _ = inverseδₗ e c m ≫ f ⊵ₗ e.inverse.obj m := by
        rw [← inverseμₗ_naturality_left, Category.assoc, inverseμₗ_comp_inverseδₗ,
          Category.comp_id]

/-- The oplax structure morphism of the inverse is natural in the object acted on. -/
theorem inverseδₗ_naturality_right (c : C) {m m' : M} (f : m ⟶ m') :
    e.inverse.map (c ⊴ₗ f) ≫ inverseδₗ e c m' = inverseδₗ e c m ≫ c ⊴ₗ e.inverse.map f := by
  calc e.inverse.map (c ⊴ₗ f) ≫ inverseδₗ e c m'
      = inverseδₗ e c m ≫ (inverseμₗ e c m ≫ e.inverse.map (c ⊴ₗ f)) ≫ inverseδₗ e c m' := by
        rw [Category.assoc, inverseδₗ_comp_inverseμₗ_assoc]
    _ = inverseδₗ e c m ≫ c ⊴ₗ e.inverse.map f := by
        rw [← inverseμₗ_naturality_right, Category.assoc, inverseμₗ_comp_inverseδₗ,
          Category.comp_id]

/-- The oplax structure morphism of the inverse is compatible with the associativity
isomorphisms of the two actions. -/
theorem inverseδₗ_associativity (c c' : C) (m : M) :
    inverseδₗ e (c ⊗ c') m ≫ (αₗ c c' (e.inverse.obj m)).hom =
      e.inverse.map (αₗ c c' m).hom ≫ inverseδₗ e c (c' ⊙ₗ m) ≫ c ⊴ₗ inverseδₗ e c' m := by
  calc inverseδₗ e (c ⊗ c') m ≫ (αₗ c c' (e.inverse.obj m)).hom
      = inverseδₗ e (c ⊗ c') m ≫ ((αₗ c c' (e.inverse.obj m)).hom ≫ c ⊴ₗ inverseμₗ e c' m ≫
          inverseμₗ e c (c' ⊙ₗ m)) ≫ inverseδₗ e c (c' ⊙ₗ m) ≫ c ⊴ₗ inverseδₗ e c' m := by
        simp only [Category.assoc, inverseμₗ_comp_inverseδₗ_assoc]
        rw [← actionHomRight_comp, inverseμₗ_comp_inverseδₗ, actionHomRight_id,
          Category.comp_id]
    _ = e.inverse.map (αₗ c c' m).hom ≫ inverseδₗ e c (c' ⊙ₗ m) ≫ c ⊴ₗ inverseδₗ e c' m := by
        rw [← inverseμₗ_associativity, Category.assoc, inverseδₗ_comp_inverseμₗ_assoc]

/-- The oplax structure morphism of the inverse is compatible with the unit isomorphisms of the
two actions. -/
theorem inverseδₗ_unitality_inv (m : M) :
    (λₗ (e.inverse.obj m)).inv = e.inverse.map (λₗ m).inv ≫ inverseδₗ e (𝟙_ C) m := by
  rw [← cancel_mono (λₗ (e.inverse.obj m)).hom, Iso.inv_hom_id, Category.assoc,
    inverseμₗ_unitality, inverseδₗ_comp_inverseμₗ_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id]

end Lineators

/-- The module structure on the inverse `K` of an equivalence of categories whose functor `F` is
a module functor: `δₗ K c m : K (c ⊙ₗ m) ⟶ c ⊙ₗ K m` is the morphism whose image under `F` is
`ε ≫ c ⊴ₗ ε⁻¹ ≫ μₗ F c (K m)`. -/
@[instance_reducible]
noncomputable def inverseLeftLinear (e : N ≌ M) [e.functor.LeftLinear C] :
    e.inverse.LeftLinear C where
  μₗ c m := inverseμₗ e c m
  δₗ c m := inverseδₗ e c m
  μₗ_naturality_left f m := inverseμₗ_naturality_left e f m
  μₗ_naturality_right c _ _ f := inverseμₗ_naturality_right e c f
  μₗ_associativity c c' m := inverseμₗ_associativity e c c' m
  μₗ_unitality m := inverseμₗ_unitality e m
  δₗ_naturality_left f m := inverseδₗ_naturality_left e f m
  δₗ_naturality_right c _ _ f := inverseδₗ_naturality_right e c f
  δₗ_associativity c c' m := inverseδₗ_associativity e c c' m
  δₗ_unitality_inv m := inverseδₗ_unitality_inv e m
  μₗ_comp_δₗ c m := inverseμₗ_comp_inverseδₗ e c m
  δₗ_comp_μₗ c m := inverseδₗ_comp_inverseμₗ e c m

/-- The counit of the equivalence is a morphism of module functors. -/
theorem map_δₗ_inverse_comp_counit (e : N ≌ M) [e.functor.LeftLinear C] (c : C) (m : M) :
    letI := inverseLeftLinear (C := C) e
    e.functor.map (δₗ e.inverse c m) ≫ δₗ e.functor c (e.inverse.obj m) ≫
      c ⊴ₗ e.counit.app m = e.counit.app (c ⊙ₗ m) := by
  change e.functor.map (inverseδₗ e c m) ≫ δₗ e.functor c (e.inverse.obj m) ≫
    c ⊴ₗ e.counit.app m = e.counit.app (c ⊙ₗ m)
  rw [map_inverseδₗ]
  simp only [Category.assoc, μₗ_comp_δₗ_assoc]
  rw [← actionHomRight_comp, Iso.inv_hom_id_app]
  simp

/-- The unit of the equivalence is a morphism of module functors. -/
theorem unit_comp_map_δₗ_comp_δₗ_inverse (e : N ≌ M) [e.functor.LeftLinear C] (c : C) (x : N) :
    letI := inverseLeftLinear (C := C) e
    e.unit.app (c ⊙ₗ x) ≫ e.inverse.map (δₗ e.functor c x) ≫
      δₗ e.inverse c (e.functor.obj x) = c ⊴ₗ e.unit.app x := by
  change e.unit.app (c ⊙ₗ x) ≫ e.inverse.map (δₗ e.functor c x) ≫
    inverseδₗ e c (e.functor.obj x) = c ⊴ₗ e.unit.app x
  apply e.functor.map_injective
  have h := μₗ_naturality_right e.functor c (e.unit.app x)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  rw [e.functor.map_comp, e.functor.map_comp, map_inverseδₗ, ← e.counitInv_app_functor,
    e.counit_naturality_assoc, Iso.inv_hom_id_app_assoc, e.counitInv_app_functor x, h,
    δₗ_comp_μₗ_assoc]

end Inverse

end TensorCat
