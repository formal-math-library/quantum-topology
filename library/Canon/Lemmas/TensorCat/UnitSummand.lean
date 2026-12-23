/-
The unit object as a summand.
-/
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# Morphisms from the unit object of a fusion category

The unit object of a fusion category over an algebraically closed field is simple, so every nonzero
morphism from it splits.

## Main results

* `TensorCat.exists_comp_eq_id_of_unit_hom_ne_zero`: the retraction.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- A nonzero morphism from the unit object of a fusion category over an algebraically closed
field has a retraction. -/
theorem exists_comp_eq_id_of_unit_hom_ne_zero {X : C} {η : 𝟙_ C ⟶ X} (hη : η ≠ 0) :
    ∃ ε : X ⟶ 𝟙_ C, η ≫ ε = 𝟙 (𝟙_ C) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : Simple (𝟙_ C) := simple_unit k
  exact IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k X) hη

end TensorCat
