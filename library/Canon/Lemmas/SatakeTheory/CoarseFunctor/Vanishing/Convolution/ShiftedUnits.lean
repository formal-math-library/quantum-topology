import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Endomorphisms of the shifts of the unit

If tensor products with the objects of a monoidal category commute with its shifts, then the
endomorphisms of the unit act on the shifts of the unit as all their endomorphisms.

* `SatakeTheory.CoarseFunctor.exists_unitScalar_shift_eq`
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.CoarseFunctor

/-- **Endomorphisms of the shifts of the unit** are given by endomorphisms of the unit. -/
theorem exists_unitScalar_shift_eq {C : Type*} [Category* C] [MonoidalCategory C] [HasShift C ℤ]
    [∀ X : C, (tensorRight X).CommShift ℤ] {j : ℤ} (f : (𝟙_ C)⟦j⟧ ⟶ (𝟙_ C)⟦j⟧) :
    ∃ b : End (𝟙_ C), unitScalar b ((𝟙_ C)⟦j⟧) = f := by
  obtain ⟨a, rfl⟩ := (shiftFunctor C j).map_surjective f
  obtain ⟨b, hb⟩ := (shiftFunctor C (-j)).map_surjective (unitScalar a ((𝟙_ C)⟦-j⟧))
  have h (X : C) : (unitScalar b X)⟦-j⟧' = unitScalar a (X⟦-j⟧) := by
    let c : (𝟙_ C)⟦-j⟧ ⊗ X ≅ (𝟙_ C ⊗ X)⟦-j⟧ := ((tensorRight X).commShiftIso (-j)).app (𝟙_ C)
    have h₁ : b⟦-j⟧' ▷ X ≫ c.hom = c.hom ≫ (b ▷ X)⟦-j⟧' :=
      ((tensorRight X).commShiftIso (-j)).hom.naturality b
    rw [hb, unitScalar_whiskerRight, ← comp_unitScalar, cancel_epi] at h₁
    rw [unitScalar, Functor.map_comp, Functor.map_comp, ← h₁, ← comp_unitScalar,
      ← Functor.map_comp_assoc]
    simp
  let κ : (𝟙_ C)⟦j⟧⟦-j⟧ ≅ 𝟙_ C := shiftShiftNeg (𝟙_ C) j
  exact ⟨b, (shiftFunctor C (-j)).map_injective <|
    (h _).trans ((unitScalar_of_iso κ a).trans (shift_shift_neg' a j).symm)⟩

end SatakeTheory.CoarseFunctor
