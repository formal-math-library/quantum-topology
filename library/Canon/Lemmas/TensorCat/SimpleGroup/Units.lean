/-
The group of simple objects as the group of classes of invertible objects.
-/
import Canon.Lemmas.TensorCat.SimpleGroup

/-!
# The group of simple objects inside the monoid of isomorphism classes

The isomorphism classes of the objects of a monoidal category form Mathlib's monoid `Skeleton C`,
whose units are the classes of the invertible objects.  In a pointed category whose unit object is
simple these are the classes of the simple objects.

## Main results

* `TensorCat.isGroupOfSimples_iff`: the groups of simple objects are the groups that are isomorphic
  to the units of `Skeleton C`.
-/

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

universe w v u

/-- **The group of simple objects.**  A family `x` of objects identifies a group `G` with the group
of isomorphism classes of simple objects exactly when the category is pointed, with a simple unit
object, `G` is finite, and `g ↦ x g` is an isomorphism from `G` to the units of the monoid of
isomorphism classes of objects under the tensor product. -/
theorem isGroupOfSimples_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
    {G : Type w} [Group G] {x : G → C} :
    IsGroupOfSimples x ↔ IsPointed C ∧ Simple (𝟙_ C) ∧ Finite G ∧
      ∃ e : G ≃* (Skeleton C)ˣ, ∀ g, (e g : Skeleton C) = toSkeleton (x g) := by
  refine ⟨fun hx => ⟨hx.isPointed, hx.simple_unit, hx.finite,
    MulEquiv.ofBijective _ (hx.toUnitsSkeleton_bijective hx.simple_unit), fun g => rfl⟩, ?_⟩
  rintro ⟨hC, h1, hG, e, he⟩
  refine ⟨fun g => ?_, fun X hX => ?_, fun g h => ?_, hC, hG⟩
  · obtain ⟨Y, ⟨a⟩, ⟨b⟩⟩ := (isUnit_toSkeleton_iff (x g)).1 (he g ▸ (e g).isUnit)
    exact simple_of_tensorIso_unit a b
  · obtain ⟨Y, _, _, _⟩ := hC X hX
    have hu : IsUnit (toSkeleton X) :=
      (isUnit_toSkeleton_iff X).2 ⟨Y, ⟨(asIso (η_ X Y)).symm⟩, ⟨asIso (ε_ X Y)⟩⟩
    have hg (g : G) : Nonempty (X ≅ x g) ↔ e g = hu.unit := by
      rw [← toSkeleton_eq_toSkeleton_iff, ← he, Units.ext_iff, IsUnit.unit_spec, eq_comm]
    exact ⟨e.symm hu.unit, (hg _).2 (e.apply_symm_apply _), fun g h =>
      e.injective (((hg g).1 h).trans (e.apply_symm_apply _).symm)⟩
  · rw [← toSkeleton_eq_toSkeleton_iff, Skeleton.toSkeleton_tensorObj, ← he, ← he, ← he, map_mul,
      Units.val_mul]

end TensorCat
