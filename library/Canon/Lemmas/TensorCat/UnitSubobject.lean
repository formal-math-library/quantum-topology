/-
Simple subobjects of the unit object of a monoidal category, in Mathlib's terms.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Simple subobjects of the unit object

Let `S` be a subobject of an object `X` whose underlying object is simple, with inclusion
`S.arrow`.  This file collects what is used of such subobjects, mostly for `X` the unit object
of a monoidal category, without reference to any notion built on them:

* the inclusion is not zero, so an endomorphism `f` of `X` acts on `S` by at most one scalar
  `a`, in the sense that `S.arrow ≫ f = a • S.arrow`
  (`TensorCat.subobject_arrow_ne_zero`, `TensorCat.subobject_smul_arrow_injective`,
  `TensorCat.subobject_dite_choose_eq`);
* when `X` is simple the inclusion is an isomorphism and `S` is the only such subobject
  (`TensorCat.subobject_isIso_arrow`, `TensorCat.subobject_eq_of_simple`);
* a subobject of the unit object whose inclusion is an isomorphism preserves every object,
  and an endomorphism `f` of the unit object acts on it by the scalar `a` exactly when
  `f = a • 𝟙` (`TensorCat.unitSubobject_nonempty_tensor_iso`,
  `TensorCat.unitSubobject_arrow_comp_eq_smul_iff`,
  `TensorCat.unitSubobject_dite_choose_eq_endScalar`).
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The inclusion of a subobject whose underlying object is simple is not zero. -/
theorem subobject_arrow_ne_zero {X : C} (S : Subobject X) [Simple (S : C)] : S.arrow ≠ 0 := by
  intro h
  have h1 : 𝟙 (S : C) ≫ S.arrow = 0 ≫ S.arrow := by rw [Category.id_comp, zero_comp, h]
  exact id_nonzero (S : C) ((cancel_mono S.arrow).1 h1)

/-- A subobject of a simple object whose underlying object is simple is the whole object:
its inclusion is an isomorphism. -/
theorem subobject_isIso_arrow {X : C} [Simple X] (S : Subobject X) [Simple (S : C)] :
    IsIso S.arrow :=
  isIso_of_mono_of_nonzero (subobject_arrow_ne_zero S)

/-- A simple object has only one subobject whose underlying object is simple. -/
theorem subobject_eq_of_simple {X : C} [Simple X] (S T : Subobject X) [Simple (S : C)]
    [Simple (T : C)] : S = T := by
  have := subobject_isIso_arrow S
  have := subobject_isIso_arrow T
  exact Subobject.eq_of_comm (asIso S.arrow ≪≫ (asIso T.arrow).symm) (by simp)

/-- The underlying object of the subobject of a monomorphism from a simple object is
simple. -/
theorem simple_subobject_mk {X Y : C} [Simple X] (f : X ⟶ Y) [Mono f] :
    Simple (Subobject.mk f : C) :=
  Simple.of_iso (Subobject.underlyingIso f)

/-- A zero object has no subobject whose underlying object is simple. -/
theorem not_simple_subobject_of_isZero {X : C} (hX : IsZero X) (S : Subobject X) :
    ¬ Simple (S : C) := fun _ =>
  subobject_arrow_ne_zero S (hX.eq_of_tgt _ _)

end ZeroMorphisms

/-- A subobject of the unit object whose inclusion is an isomorphism preserves every object:
`S ⊗ X ≅ X`. -/
theorem unitSubobject_nonempty_tensor_iso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (S : Subobject (𝟙_ C)) [IsIso S.arrow] (X : C) : Nonempty ((S : C) ⊗ X ≅ X) :=
  ⟨whiskerRightIso (asIso S.arrow) X ≪≫ λ_ X⟩

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An endomorphism acts by at most one scalar on a subobject whose underlying object is
simple: `a ↦ a • S.arrow` is injective. -/
theorem subobject_smul_arrow_injective {X : C} (S : Subobject X) [Simple (S : C)] :
    Function.Injective fun a : k => a • S.arrow := by
  intro a b h
  by_contra hne
  have h2 : (a - b) • S.arrow = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 h
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact hne (sub_eq_zero.1 h3)
  · exact subobject_arrow_ne_zero S h3

/-- If an endomorphism `f` acts by the scalar `a` on a subobject `S` whose underlying object
is simple, then `a` is the value of the choice of a scalar by which `f` acts on `S`. -/
theorem subobject_dite_choose_eq {X : C} (S : Subobject X) [Simple (S : C)] {f : X ⟶ X} {a : k}
    (h : S.arrow ≫ f = a • S.arrow) {d : Decidable (∃ a : k, S.arrow ≫ f = a • S.arrow)} :
    (if h : ∃ a : k, S.arrow ≫ f = a • S.arrow then h.choose else 0) = a := by
  have hex : ∃ a : k, S.arrow ≫ f = a • S.arrow := ⟨a, h⟩
  rw [dif_pos hex]
  exact subobject_smul_arrow_injective k S (hex.choose_spec.symm.trans h)

variable [MonoidalCategory C]

/-- On a subobject of the unit object whose inclusion is an isomorphism, an endomorphism `f`
of the unit object acts by the scalar `a` exactly when `f = a • 𝟙`. -/
theorem unitSubobject_arrow_comp_eq_smul_iff (S : Subobject (𝟙_ C)) [IsIso S.arrow]
    (f : 𝟙_ C ⟶ 𝟙_ C) (a : k) :
    S.arrow ≫ f = a • S.arrow ↔ a • 𝟙 (𝟙_ C) = f := by
  constructor
  · intro h
    have h' : S.arrow ≫ f = S.arrow ≫ (a • 𝟙 (𝟙_ C)) := by
      rw [h, Linear.comp_smul, Category.comp_id]
    exact ((cancel_epi S.arrow).1 h').symm
  · rintro rfl
    rw [Linear.comp_smul, Category.comp_id]

/-- With a simple unit object, the choice of a scalar by which an endomorphism `f` of the unit
object acts on a subobject with simple underlying object, `0` when there is none, is the
scalar `TensorCat.endScalar` of `f`. -/
theorem unitSubobject_dite_choose_eq_endScalar [Simple (𝟙_ C)] (S : Subobject (𝟙_ C))
    [Simple (S : C)] (f : 𝟙_ C ⟶ 𝟙_ C) {d : Decidable (∃ a : k, S.arrow ≫ f = a • S.arrow)} :
    (if h : ∃ a : k, S.arrow ≫ f = a • S.arrow then h.choose else 0) = endScalar k f := by
  have := subobject_isIso_arrow S
  by_cases h : ∃ a : k, a • 𝟙 (𝟙_ C) = f
  · obtain ⟨a, rfl⟩ := h
    rw [subobject_dite_choose_eq k S (by rw [Linear.comp_smul, Category.comp_id]),
      endScalar_smul_id k (id_nonzero (𝟙_ C)) a]
  · rw [dif_neg fun ⟨a, ha⟩ => h ⟨a, (unitSubobject_arrow_comp_eq_smul_iff k S f a).1 ha⟩]
    unfold endScalar
    rw [dif_neg fun hu => h hu.exists]

end Linear

end TensorCat
