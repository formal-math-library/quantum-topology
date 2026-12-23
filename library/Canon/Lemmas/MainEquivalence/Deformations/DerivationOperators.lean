import Canon.Lemmas.MainEquivalence.Deformations.ContinuedOperators

/-!
# Operators from natural derivations of equivalences

Let a natural derivation of a full and faithful monoidal functor be given by the operators of a
class, and vanish on the objects of `𝒰`.  Then it gives operators on all objects that continue those
of the class.

## Main results

* `SatakeTheory.MainEquivalence.NaturalDerivation.exists_continuesOperators`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Preadditive D] {T : C} {𝒰 : Set C}
  {𝒩 : ∀ N : C, (N ⟶ N ⊗ T) → Prop} {W : C ⥤ D} [W.Braided] [W.Additive]

/-- **Operators that continue those of a class**, from a natural derivation. -/
theorem NaturalDerivation.exists_continuesOperators [W.Full] [W.Faithful] {L : D}
    (E : NaturalDerivation W L) (κ : W.obj T ⟶ L) [IsIso κ]
    (hE : ∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g → E.app N = withCoefficients W g κ)
    (hE' : ∀ U ∈ 𝒰, E.app U = 0) (M : C) : ∃ b : M ⟶ M ⊗ T, ContinuesOperators 𝒰 𝒩 b := by
  obtain ⟨b, hb⟩ := W.map_surjective (E.app M ≫ W.obj M ◁ inv κ ≫ μ W M T)
  have hb' : withCoefficients W b κ = E.app M := by
    rw [withCoefficients, hb]
    simp [← MonoidalCategory.whiskerLeft_comp]
  refine ⟨b, fun {N g} hg U hU x => W.map_injective ?_⟩
  have h : withCoefficients W (leibniz (𝟙 N) g (𝟙 M) b) κ = E.app (N ⊗ M) := by
    have h₁ : withCoefficients W (leibniz (𝟙 N) g (𝟙 M) b) κ = withCoefficients W
        (leibnizLeft g (𝟙 M)) κ + withCoefficients W (leibnizRight (𝟙 N) b) κ := by
      rw [withCoefficients, leibniz, W.map_add, Preadditive.add_comp]
      rfl
    rw [h₁, withCoefficients_leibnizLeft, withCoefficients_leibnizRight, hb', ← hE hg, W.map_id,
      W.map_id, ← cancel_epi (μ W N M), E.tensor, leibniz]
    simp
  have h₂ := map_comp_withCoefficients W x (leibniz (𝟙 N) g (𝟙 M) b) κ
  rw [h, E.naturality, hE' U hU, Limits.zero_comp] at h₂
  rw [W.map_zero, ← cancel_mono (δ W (N ⊗ M) T ≫ W.obj (N ⊗ M) ◁ κ), Limits.zero_comp]
  exact h₂.symm

end SatakeTheory.MainEquivalence
