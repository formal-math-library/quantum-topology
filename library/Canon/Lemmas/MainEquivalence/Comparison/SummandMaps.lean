import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Pi

/-!
# Maps to direct summands of a finite sum

Let `N` be a direct summand of a finite sum of objects `M j`, and let there be no maps from an
object `Y` to what the complement factors through.  Then the maps from `Y` to `N` are the families
of maps from `Y` to the objects `M j`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_linearEquiv_of_retraction`
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

variable {k C D : Type*} [Field k] [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  [Linear k D] (F : C ⥤ D) [F.Additive] {Y : D}

/-- Maps to a finite sum are families of maps. -/
theorem nonempty_hom_biproduct_equiv {n : ℕ} (M : Fin n → C) [HasBiproduct M] :
    Nonempty ((Y ⟶ F.obj (⨁ M)) ≃ₗ[k] ∀ j, Y ⟶ F.obj (M j)) := by
  refine ⟨LinearEquiv.ofBijective (LinearMap.pi fun j =>
    Linear.rightComp k _ (F.map (biproduct.π M j))) ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · have h₁ : ∑ j, F.map (biproduct.π M j) ≫ F.map (biproduct.ι M j) = 𝟙 (F.obj (⨁ M)) := by
      simp only [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
    have h₂ (j) : a ≫ F.map (biproduct.π M j) = b ≫ F.map (biproduct.π M j) := congrFun h j
    rw [← Category.comp_id a, ← Category.comp_id b, ← h₁, Preadditive.comp_sum,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% h₂ j]
  · refine ⟨∑ j, b j ≫ F.map (biproduct.ι M j), funext fun j => ?_⟩
    change (∑ j, b j ≫ F.map (biproduct.ι M j)) ≫ F.map (biproduct.π M j) = b j
    rw [Preadditive.sum_comp, Finset.sum_eq_single j]
    · rw [Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.comp_id]
    · intro l _ hl
      rw [Category.assoc, ← F.map_comp, biproduct.ι_π_ne _ hl, F.map_zero, comp_zero]
    · simp

/-- **Maps to a direct summand** of a finite sum, if there are none to what the complement factors
through. -/
theorem nonempty_linearEquiv_of_retraction {N : C} {n m : ℕ} {M : Fin n → C} [HasBiproduct M]
    {g : N ⟶ ⨁ M} {ρ : ⨁ M ⟶ N} {L : Fin m → C} {α : ∀ l, ⨁ M ⟶ L l} {β : ∀ l, L l ⟶ ⨁ M}
    (hρ : g ≫ ρ = 𝟙 N) (h : ρ ≫ g + ∑ l, α l ≫ β l = 𝟙 _)
    (hL : ∀ l, ∀ c : Y ⟶ F.obj (L l), c = 0) :
    Nonempty ((∀ j, Y ⟶ F.obj (M j)) ≃ₗ[k] (Y ⟶ F.obj N)) := by
  obtain ⟨e⟩ := nonempty_hom_biproduct_equiv (k := k) F (Y := Y) M
  refine ⟨e.symm ≪≫ₗ (LinearEquiv.ofBijective (Linear.rightComp k Y (F.map g))
    ⟨fun c d hcd => ?_, fun c => ⟨c ≫ F.map ρ, ?_⟩⟩).symm⟩
  · have h₁ (c : Y ⟶ F.obj N) : (c ≫ F.map g) ≫ F.map ρ = c := by
      rw [Category.assoc, ← F.map_comp, hρ, F.map_id, Category.comp_id]
    exact (h₁ c).symm.trans ((congrArg (· ≫ F.map ρ) hcd).trans (h₁ d))
  · have h₁ := congrArg (fun z => c ≫ F.map z) h
    simp only [F.map_add, F.map_sum, F.map_comp, F.map_id, Preadditive.comp_add,
      Preadditive.comp_sum, Category.comp_id] at h₁
    rw [Finset.sum_eq_zero fun l _ => by rw [← Category.assoc, hL l (c ≫ _), zero_comp],
      add_zero] at h₁
    exact (Category.assoc _ _ _).trans h₁

end SatakeTheory.MainEquivalence
