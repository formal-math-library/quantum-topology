/-
Averaging over the group: morphisms of equivariant objects are von Neumann regular.
-/
import Canon.Lemmas.TensorCat.Equivariantization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Averaging morphisms of equivariant objects

Let `T` be an action of a finite group `G` on a `k`-linear monoidal category `C` by `k`-linear
functors.

* `TensorCat.Equivariant.average φ`: the sum over `g` of the conjugates
  `(X.u g)⁻¹ ≫ T_g φ ≫ Y.u g` of a morphism `φ` of the underlying objects of two equivariant
  objects, a morphism of equivariant objects.
* `TensorCat.Equivariant.exists_comp_comp_eq`: if the order of `G` is invertible in `k` and
  every morphism `f` of `C` is von Neumann regular (`f ≫ g ≫ f = f` for some `g`), then so is
  every morphism of the equivariantization.
* `TensorCat.Equivariant.finite_hom`: the morphisms of equivariant objects form a finite
  dimensional space when those of the underlying objects do.
* `TensorCat.Equivariant.unit_end_bijective`: the endomorphisms of the unit object of the
  equivariantization are the scalars when those of the unit object of `C` are.
-/

universe w w' v u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C}

/-- The structure isomorphisms of an equivariant object and the composition isomorphisms of the
action, with the inner structure isomorphism inverted. -/
theorem map_u_inv_comp_γ (X : Equivariant T) (h g : G) :
    (T.F h).map (X.u g).inv ≫ (T.γ h g).hom.app X.obj =
      (X.u h).hom ≫ (X.u (h * g)).inv := by
  rw [← cancel_epi ((T.F h).map (X.u g).hom), ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← cancel_mono (X.u (h * g)).hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, X.comm]

section Average

variable [Preadditive C] [∀ g, (T.F g).Additive] [Fintype G]

/-- The sum of the translates of a morphism between the underlying objects of two equivariant
objects is a morphism of equivariant objects. -/
theorem isHom_average (X Y : Equivariant T) (φ : X.obj ⟶ Y.obj) :
    IsHom X Y (∑ g, (X.u g).inv ≫ (T.F g).map φ ≫ (Y.u g).hom) := fun h => by
  rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  have h1 : ∀ g, (T.F h).map ((X.u g).inv ≫ (T.F g).map φ ≫ (Y.u g).hom) ≫ (Y.u h).hom =
      (X.u h).hom ≫ (X.u (h * g)).inv ≫ (T.F (h * g)).map φ ≫ (Y.u (h * g)).hom := fun g => by
    have h2 := (T.γ h g).hom.naturality φ
    simp only [Functor.comp_map] at h2
    simp only [Functor.map_comp, Category.assoc]
    rw [Y.comm, reassoc_of% h2, reassoc_of% map_u_inv_comp_γ X h g]
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl

/-- The sum over the group of the conjugates of a morphism of the underlying objects of two
equivariant objects, as a morphism of equivariant objects. -/
def average {X Y : Equivariant T} (φ : X.obj ⟶ Y.obj) : X ⟶ Y :=
  ⟨∑ g, (X.u g).inv ≫ (T.F g).map φ ≫ (Y.u g).hom, isHom_average X Y φ⟩

/-- Averaging a quasi-inverse of the underlying morphism of a morphism `f` of equivariant
objects gives a quasi-inverse of `f` up to the order of the group. -/
theorem comp_average_comp {X Y : Equivariant T} (f : X ⟶ Y) (φ : Y.obj ⟶ X.obj)
    (hφ : f.1 ≫ φ ≫ f.1 = f.1) : f ≫ average φ ≫ f = Fintype.card G • f := by
  apply hom_ext
  change f.1 ≫ (∑ g, (Y.u g).inv ≫ (T.F g).map φ ≫ (X.u g).hom) ≫ f.1 = (Fintype.card G • f).1
  have h0 : (Fintype.card G • f).1 = Fintype.card G • f.1 :=
    map_nsmul (AddSubgroup.subtype (homAddSubgroup X Y)) _ f
  rw [h0, Preadditive.sum_comp, Preadditive.comp_sum]
  have h1 : ∀ g, f.1 ≫ ((Y.u g).inv ≫ (T.F g).map φ ≫ (X.u g).hom) ≫ f.1 = f.1 := fun g => by
    have h2 : f.1 ≫ (Y.u g).inv = (X.u g).inv ≫ (T.F g).map f.1 := by
      rw [← cancel_mono (Y.u g).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, f.2 g, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% h2, ← f.2 g, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, hφ, f.2 g, Iso.inv_hom_id_assoc]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ]

end Average

section Linear

variable (k : Type w') [Field k] [Preadditive C] [Linear k C] [∀ g, (T.F g).Additive]
  [∀ g, (T.F g).Linear k]

/-- If the order of the finite group `G` is invertible in `k` and every morphism of `C` is von
Neumann regular, then every morphism of the equivariantization is von Neumann regular. -/
theorem exists_comp_comp_eq [Finite G] (hG : (Nat.card G : k) ≠ 0)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) {X Y : Equivariant T}
    (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have := Fintype.ofFinite G
  obtain ⟨φ, hφ⟩ := hreg f.1
  refine ⟨(Nat.card G : k)⁻¹ • average φ, ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, comp_average_comp f φ hφ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hG, one_smul]

/-- The morphisms of equivariant objects form a finite dimensional space when the morphisms of
the underlying objects do. -/
theorem finite_hom (X Y : Equivariant T) [Module.Finite k (X.obj ⟶ Y.obj)] :
    Module.Finite k (X ⟶ Y) :=
  haveI : Module.Finite k ((forget T).obj X ⟶ (forget T).obj Y) :=
    ‹Module.Finite k (X.obj ⟶ Y.obj)›
  Module.Finite.of_injective ((forget T).mapLinearMap k (X := X) (Y := Y))
    (forget T).map_injective

/-- The endomorphisms of the unit object of the equivariantization are the scalars when the
endomorphisms of the unit object of `C` are. -/
theorem unit_end_bijective (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ (Equivariant T)))) := by
  refine ⟨fun a b hab => h.1 ?_, fun f => ?_⟩
  · exact congrArg Subtype.val hab
  · obtain ⟨a, ha⟩ := h.2 f.1
    exact ⟨a, hom_ext ha⟩

end Linear

end Equivariant

end TensorCat
