import Canon.Lemmas.TensorCat.Unitary
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Retractions of the unit of an algebra object in a dagger category

In a monoidal dagger category over `ℂ`, let `a` be an algebra object such that the morphisms
`𝟙 ⟶ a` form a line. Then the morphisms `a ⟶ 𝟙` form a line as well, spanned by any retraction
of the unit of `a`: the dagger exchanges the two spaces.

## Main results

* `TensorCat.exists_eq_smul_of_one_comp_eq_id`: every morphism `a ⟶ 𝟙` is a multiple of a
  retraction of the unit of `a`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D]

/-- In a monoidal dagger category, if the morphisms from the unit object to an algebra object
`a` form a line, every morphism `a ⟶ 𝟙` is a multiple of a given retraction of the unit
of `a`. -/
theorem exists_eq_smul_of_one_comp_eq_id {a : D} [MonObj a]
    (ha : Module.finrank ℂ (𝟙_ D ⟶ a) = 1) {r : a ⟶ 𝟙_ D}
    (hr : (MonObj.one : 𝟙_ D ⟶ a) ≫ r = 𝟙 (𝟙_ D)) (g : a ⟶ 𝟙_ D) : ∃ z : ℂ, g = z • r := by
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, Limits.comp_zero] at hr
    have hsub : Subsingleton (𝟙_ D ⟶ a) :=
      ⟨fun f f' => by
        rw [← Category.id_comp f, ← Category.id_comp f', ← hr, Limits.zero_comp,
          Limits.zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at ha
    exact zero_ne_one ha
  have h0 : dagger r ≠ 0 := fun h => hr0 ((dagger_eq_zero_iff r).mp h)
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' (dagger r) h0).mp ha (dagger g)
  refine ⟨starRingEnd ℂ z, ?_⟩
  rw [← dagger_dagger g, ← hz, dagger_smul, dagger_dagger]

end TensorCat
