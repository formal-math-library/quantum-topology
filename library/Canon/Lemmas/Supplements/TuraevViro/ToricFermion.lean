import Canon.Lemmas.TensorCat.VecG.ToricModular

/-!
# The fermion of the toric code

The Drinfeld centre of the complex vector spaces graded by the group with two elements has an
invertible object with the twist `-1`.

* `Supplements.ToricFermion.exists_tensor_iso_unit_twist_neg`: this object.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace Supplements.ToricFermion

/-- The centre of the vector spaces graded by the group with two elements has an object with an
inverse for the tensor product whose twist is `-1`. -/
theorem exists_tensor_iso_unit_twist_neg :
    ∃ (X Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
      (_ : X ⊗ Y ≅ 𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))),
      (pivotalTwist (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
        PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality).hom.app X =
          (-1 : ℂ) • 𝟙 X := by
  obtain ⟨X, -, -, hX, ⟨e⟩, hθ, -⟩ := VecG.exists_toric_modular_data ℂ two_ne_zero
  obtain ⟨i⟩ := hX (1, 1) (1, 1)
  refine ⟨X (1, 1), X (1, 1), i.symm ≪≫ e, (hθ (1, 1)).trans ?_⟩
  rw [show ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 from rfl, pow_one]

end Supplements.ToricFermion
