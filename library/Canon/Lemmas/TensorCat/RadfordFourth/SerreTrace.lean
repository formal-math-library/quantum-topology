/-
Serre traces and the maps that they induce.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Serre traces

A linear functional `t` on the morphisms `P ⟶ Z` of a linear category is a Serre trace when for
every object `Y` the map sending `g : Y ⟶ Z` to the functional `h ↦ t (h ≫ g)` on `P ⟶ Y` is
bijective, that is, when `(Z, t)` represents the functor `Y ↦ (P ⟶ Y)*`.

* `TensorCat.IsSerreTrace`: this predicate.
* `TensorCat.IsSerreTrace.hom_ext`, `TensorCat.IsSerreTrace.lift`: the universal property.
* `TensorCat.IsSerreTrace.map`: the morphism induced by a morphism of the represented objects;
  it is bijective on morphisms (`TensorCat.IsSerreTrace.map_bijective`).
* `TensorCat.IsSerreTrace.iso`: the iso induced by an iso of the represented objects.
-/

universe w v u

namespace TensorCat

open CategoryTheory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- `t` is a Serre trace when `g ↦ (h ↦ t (h ≫ g))` is a bijection from `Y ⟶ Z` to the dual of
`P ⟶ Y` for every object `Y`. -/
def IsSerreTrace {P Z : C} (t : (P ⟶ Z) →ₗ[k] k) : Prop :=
  ∀ Y : C, Function.Bijective fun g : Y ⟶ Z => t ∘ₗ Linear.rightComp k P g

namespace IsSerreTrace

variable {P Z : C} {t : (P ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)

include ht in
/-- Two morphisms into a Serre object agree when all their traces agree. -/
theorem hom_ext {Y : C} {g g' : Y ⟶ Z} (h : ∀ a : P ⟶ Y, t (a ≫ g) = t (a ≫ g')) : g = g' :=
  (ht Y).injective (LinearMap.ext h)

/-- The morphism into a Serre object with a prescribed functional. -/
noncomputable def lift {Y : C} (φ : (P ⟶ Y) →ₗ[k] k) : Y ⟶ Z :=
  (Equiv.ofBijective _ (ht Y)).symm φ

/-- The traces of `lift` are the prescribed functional. -/
@[simp] theorem lift_spec {Y : C} (φ : (P ⟶ Y) →ₗ[k] k) (a : P ⟶ Y) :
    t (a ≫ ht.lift φ) = φ a :=
  LinearMap.congr_fun (Equiv.ofBijective_apply_symm_apply _ (ht Y) φ) a

variable {P' Z' : C} {t' : (P' ⟶ Z') →ₗ[k] k} (ht' : IsSerreTrace t')
  {P'' Z'' : C} {t'' : (P'' ⟶ Z'') →ₗ[k] k} (ht'' : IsSerreTrace t'')

/-- The morphism of Serre objects induced by a morphism of the represented objects. -/
noncomputable def map (_ : IsSerreTrace t) (ht' : IsSerreTrace t') (f : P ⟶ P') : Z ⟶ Z' :=
  ht'.lift (t ∘ₗ Linear.leftComp k Z f)

/-- The defining equation of `map`. -/
theorem map_spec (f : P ⟶ P') (a : P' ⟶ Z) : t' (a ≫ ht.map ht' f) = t (f ≫ a) :=
  ht'.lift_spec _ a

/-- A morphism with the defining equation of `map` is the induced morphism. -/
theorem eq_map (f : P ⟶ P') {g : Z ⟶ Z'} (h : ∀ a : P' ⟶ Z, t' (a ≫ g) = t (f ≫ a)) :
    g = ht.map ht' f :=
  ht'.hom_ext fun a => by rw [h, ht.map_spec ht']

/-- The identity induces the identity. -/
@[simp] theorem map_id : ht.map ht (𝟙 P) = 𝟙 Z :=
  (ht.eq_map ht (𝟙 P) fun a => by rw [Category.comp_id, Category.id_comp]).symm

/-- The induced morphism of a composite. -/
theorem map_comp (f : P ⟶ P') (g : P' ⟶ P'') :
    ht.map ht'' (f ≫ g) = ht.map ht' f ≫ ht'.map ht'' g :=
  (ht.eq_map ht'' _ fun a => by
    rw [← Category.assoc, map_spec ht' ht'', ← Category.assoc g, map_spec ht ht',
      Category.assoc]).symm

/-- The induced morphism is additive. -/
theorem map_add (f g : P ⟶ P') : ht.map ht' (f + g) = ht.map ht' f + ht.map ht' g :=
  (ht.eq_map ht' _ fun a => by
    simp only [Preadditive.comp_add, Preadditive.add_comp, _root_.map_add, map_spec]).symm

/-- The induced morphism of zero is zero. -/
@[simp] theorem map_zero : ht.map ht' (0 : P ⟶ P') = 0 :=
  (ht.eq_map ht' _ fun a => by simp).symm

/-- The iso of Serre objects induced by an iso of the represented objects. -/
@[simps]
noncomputable def iso (e : P ≅ P') : Z ≅ Z' where
  hom := ht.map ht' e.hom
  inv := ht'.map ht e.inv
  hom_inv_id := by rw [← map_comp, Iso.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, Iso.inv_hom_id, map_id]

omit ht ht' in
/-- Serre objects of represented objects with finite-dimensional morphism spaces: the induced
map on morphisms is bijective. -/
theorem map_bijective (ht : IsSerreTrace t) (ht' : IsSerreTrace t')
    [FiniteDimensional k (P ⟶ P')] : Function.Bijective fun f : P ⟶ P' => ht.map ht' f := by
  refine ⟨fun f g h => ?_, fun m => ?_⟩
  · rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
    rw [_root_.map_sub, sub_eq_zero]
    have h' : t' (ht.lift φ ≫ ht.map ht' f) = t' (ht.lift φ ≫ ht.map ht' g) :=
      congrArg (fun x => t' (ht.lift φ ≫ x)) h
    rwa [map_spec, map_spec, ht.lift_spec, ht.lift_spec] at h'
  · let E : (P' ⟶ Z) →ₗ[k] Module.Dual k (P ⟶ P') :=
      { toFun := fun a => t ∘ₗ Linear.rightComp k P a
        map_add' := fun a b => LinearMap.ext fun x => by simp
        map_smul' := fun c a => LinearMap.ext fun x => by simp }
    let e := LinearEquiv.ofBijective E (ht P')
    obtain ⟨f, hf⟩ := (Module.evalEquiv k (P ⟶ P')).surjective
      ((t' ∘ₗ Linear.rightComp k P' m) ∘ₗ e.symm.toLinearMap)
    refine ⟨f, ht'.hom_ext fun a => ?_⟩
    have h' := LinearMap.congr_fun hf (e a)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at h'
    exact (map_spec ht ht' f a).trans h'

end IsSerreTrace

end TensorCat
