/-
Lemmas on faithful module categories.
-/
import Canon.TensorCat.FaithfulModule
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Lemmas on faithful module categories

* `TensorCat.exists_iso_of_simple_summand`: a simple direct summand of a direct sum of simple
  objects is isomorphic to one of them.
* `TensorCat.isFaithfulModule_iff_of_iso_biproduct`: for a decomposition `𝟙 ≅ ⨁ᵢ 𝟙ᵢ` of the unit
  object into simple objects, a module category is faithful exactly when no `𝟙ᵢ` acts by zero.
* `TensorCat.isFaithfulModule_iff_of_simple_unit`: over a multitensor category with simple unit
  object, a module category is faithful exactly when it has a nonzero object.
* `TensorCat.isFaithfulModule_self`: the regular module category is faithful.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ u

/-! ### Simple direct summands -/

section Summand

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasKernels C]

/-- A simple direct summand of a finite direct sum of simple objects is isomorphic to one of
them. -/
theorem exists_iso_of_simple_summand {ι : Type*} [Fintype ι] (S : ι → C) [HasBiproduct S]
    (hS : ∀ j, Simple (S j)) {X T : C} (e : X ≅ ⨁ S) [Simple T] (i : T ⟶ X) (p : X ⟶ T)
    (h : i ≫ p = 𝟙 T) : ∃ j, Nonempty (T ≅ S j) := by
  by_contra hne
  have hzero : ∀ j, i ≫ e.hom ≫ biproduct.π S j = 0 := by
    intro j
    by_contra hj
    have := hS j
    have := isIso_of_hom_simple hj
    exact hne ⟨j, ⟨asIso (i ≫ e.hom ≫ biproduct.π S j)⟩⟩
  have htot : ∑ j, biproduct.π S j ≫ biproduct.ι S j = 𝟙 (⨁ S) :=
    IsBilimit.total (biproduct.isBilimit S)
  have h0 : 𝟙 T = 0 := by
    calc 𝟙 T = i ≫ e.hom ≫ 𝟙 (⨁ S) ≫ e.inv ≫ p := by simp [h]
      _ = i ≫ e.hom ≫ (∑ j, biproduct.π S j ≫ biproduct.ι S j) ≫ e.inv ≫ p := by
        rw [htot]
      _ = ∑ j, (i ≫ e.hom ≫ biproduct.π S j) ≫ biproduct.ι S j ≫ e.inv ≫ p := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 0 := by simp [hzero]
  exact id_nonzero T h0

end Summand

/-! ### Faithful module categories -/

section Faithful

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M]

omit [Preadditive C] [Linear k C] [Preadditive M] [Linear k M] in
/-- Isomorphic objects of the acting category act by functors with isomorphic values. -/
theorem isZero_actionObj_iff_of_iso {S T : C} (e : S ≅ T) (m : M) :
    IsZero (S ⊙ₗ m) ↔ IsZero (T ⊙ₗ m) :=
  ((actionRight C m).mapIso e).isZero_iff

/-- For a decomposition of the unit object into simple objects, a module category is faithful
exactly when none of the summands acts by the zero functor. -/
theorem isFaithfulModule_iff_of_iso_biproduct {ι : Type*} [Fintype ι] (S : ι → C)
    [HasBiproduct S] (hS : ∀ j, Simple (S j)) (e : 𝟙_ C ≅ ⨁ S) :
    IsFaithfulModule k C M ↔ ∀ j, ∃ m : M, ¬ IsZero (S j ⊙ₗ m) := by
  constructor
  · intro h j
    exact h (S j) (hS j) ⟨biproduct.ι S j ≫ e.inv, e.hom ≫ biproduct.π S j, by simp⟩
  · intro h T hT ⟨i, p, hip⟩
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    have hker : HasKernels C := inferInstance
    obtain ⟨j, ⟨f⟩⟩ := exists_iso_of_simple_summand S hS e i p hip
    obtain ⟨m, hm⟩ := h j
    exact ⟨m, fun hz => hm ((isZero_actionObj_iff_of_iso f m).mp hz)⟩

/-- Over a multitensor category whose unit object is simple, a module category is faithful
exactly when it has a nonzero object. -/
theorem isFaithfulModule_iff_of_simple_unit [Simple (𝟙_ C)] :
    IsFaithfulModule k C M ↔ ∃ m : M, ¬ IsZero m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (𝟙_ C) inferInstance ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
    exact ⟨m, fun hz => hm ((λₗ m).isZero_iff.mpr hz)⟩
  · rintro ⟨m, hm⟩ T hT ⟨i, p, hip⟩
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    have hker : HasKernels C := inferInstance
    have hi : i ≠ 0 := by
      rintro rfl
      rw [zero_comp] at hip
      exact id_nonzero T hip.symm
    have := isIso_of_hom_simple hi
    exact ⟨m, fun hz => hm ((λₗ m).isZero_iff.mp
      ((isZero_actionObj_iff_of_iso (asIso i) m).mp hz))⟩

variable (k C) in
/-- The regular module category of a multitensor category is faithful. -/
theorem isFaithfulModule_self : IsFaithfulModule k C C := by
  intro S hS _
  exact ⟨𝟙_ C, fun hz => Simple.not_isZero S ((ρ_ S).isZero_iff.mp hz)⟩

/-- If every nonzero object of the acting category acts by a nonzero functor, the module
category is faithful. -/
theorem isFaithfulModule_of_forall_not_isZero
    (h : ∀ X : C, ¬ IsZero X → ∃ m : M, ¬ IsZero (X ⊙ₗ m)) : IsFaithfulModule k C M :=
  fun S _ _ => h S (Simple.not_isZero S)

/-- A module category all of whose objects are zero is not faithful over a multitensor category
with simple unit object. -/
theorem not_isFaithfulModule_of_forall_isZero [Simple (𝟙_ C)] (h : ∀ m : M, IsZero m) :
    ¬ IsFaithfulModule k C M := fun hf => by
  obtain ⟨m, hm⟩ := isFaithfulModule_iff_of_simple_unit.mp hf
  exact hm (h m)

end Faithful

end TensorCat
