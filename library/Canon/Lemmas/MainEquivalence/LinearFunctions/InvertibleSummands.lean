import Canon.Lemmas.CategoryTheory.TensorInverse

/-!
# Invertible summands of invertible objects

In a braided monoidal category an endomorphism of an invertible object is a multiple of the identity
by an endomorphism of the unit.  So an invertible summand of an invertible object is all of it.

## Main result

* `MainEquivalence.isIso_of_isSplitEpi_of_invertible`: split epimorphisms between invertible objects
  are isomorphisms.
-/

open CategoryTheory MonoidalCategory

namespace MainEquivalence

/-- **Split epimorphisms between invertible objects** are isomorphisms. -/
theorem isIso_of_isSplitEpi_of_invertible {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] {X X' Y Y' : C} (i : X ⊗ X' ≅ 𝟙_ C) (j : Y ⊗ Y' ≅ 𝟙_ C) (f : X ⟶ Y)
    [IsSplitEpi f] : IsIso f := by
  have := isEquivalence_tensorLeft_of_tensorIso i (β_ X' X ≪≫ i)
  have := isEquivalence_tensorLeft_of_tensorIso j (β_ Y' Y ≪≫ j)
  obtain ⟨c, hc⟩ := (tensorLeft X).map_surjective ((ρ_ X).hom ≫ (f ≫ section_ f) ≫ (ρ_ X).inv)
  change X ◁ c = _ at hc
  have h : Y ◁ c = 𝟙 _ := by
    rw [← cancel_mono (ρ_ Y).hom]
    have h₁ := congrArg (· ≫ (ρ_ X).hom ≫ f) (whisker_exchange (section_ f) c)
    simpa [hc] using h₁
  have h₁ : c = 𝟙 _ := (tensorLeft Y).map_injective (h.trans ((tensorLeft Y).map_id _).symm)
  refine ⟨section_ f, ?_, IsSplitEpi.id f⟩
  rw [h₁, whiskerLeft_id] at hc
  simpa using congrArg ((ρ_ X).inv ≫ · ≫ (ρ_ X).hom) hc.symm

end MainEquivalence
