import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients

/-!
# Powers of maps with coefficients

A map `φ : B ⟶ B ⊗ L` has powers `B ⟶ B ⊗ L ⊗ ⋯ ⊗ L`.  Monoidal functors keep nilpotent maps.

## Main definitions and results

* `SatakeTheory.MainEquivalence.coefficientPow`: the powers.
* `SatakeTheory.MainEquivalence.coefficientPow_withCoefficients`: monoidal functors.
-/

open CategoryTheory Category MonoidalCategory Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section

variable {C : Type*} [Category* C] [MonoidalCategory C] {B L : C}

/-- An object times a power of `L`. -/
def twisted (L B : C) : ℕ → C
  | 0 => B
  | n + 1 => twisted L B n ⊗ L

/-- The powers of a map with coefficients. -/
def coefficientPow (φ : B ⟶ B ⊗ L) : ∀ n, B ⟶ twisted L B n
  | 0 => 𝟙 B
  | n + 1 => φ ≫ coefficientPow φ n ▷ L

end

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {B L : C} {L' : D} (κ : F.obj L ⟶ L') {φ : B ⟶ B ⊗ L} {n : ℕ}

/-- Monoidal functors keep powers. -/
theorem exists_map_coefficientPow_comp (φ : B ⟶ B ⊗ L) (n : ℕ) : ∃ c,
    F.map (coefficientPow φ n) ≫ c = coefficientPow (withCoefficients F φ κ) n := by
  have h {Y : C} {Z : D} (f : B ⟶ Y) (c : F.obj Y ⟶ Z) : F.map (φ ≫ f ▷ L) ≫ δ F Y L ≫ (c ⊗ₘ κ) =
      withCoefficients F φ κ ≫ (F.map f ≫ c) ▷ L' := by
    rw [tensorHom_def', comp_whiskerRight, withCoefficients, F.map_comp]
    simp only [assoc]
    rw [← δ_natural_left_assoc, whisker_exchange_assoc]
  induction n with
  | zero => exact ⟨𝟙 _, (comp_id _).trans (F.map_id B)⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨_, (h _ c).trans (congrArg (withCoefficients F φ κ ≫ · ▷ L') hc)⟩

/-- **Monoidal functors keep nilpotent maps** with coefficients. -/
theorem coefficientPow_withCoefficients [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]
    [F.PreservesZeroMorphisms] (h : coefficientPow φ n = 0) :
    coefficientPow (withCoefficients F φ κ) n = 0 := by
  obtain ⟨c, hc⟩ := exists_map_coefficientPow_comp F κ φ n
  rw [← hc, h, F.map_zero, Limits.zero_comp]

end SatakeTheory.MainEquivalence
