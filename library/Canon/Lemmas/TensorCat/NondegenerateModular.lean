/-
Non-degenerate braided fusion categories and modular categories.
-/
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided

/-!
# Non-degenerate braided fusion categories with a ribbon structure are modular

* `TensorCat.isNondegenerate_iff_isModular`: a pre-modular category is modular exactly when it is a
  non-degenerate braided fusion category, whatever its ribbon structure.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- **Non-degenerate means modular.**  Over an algebraically closed field of characteristic zero a
braided fusion category with a ribbon structure is non-degenerate if and only if it is a modular
category for this ribbon structure, and so for every other one. -/
theorem isNondegenerate_iff_isModular {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) :
    IsNondegenerate k C ↔ IsModular k θ := by
  have := hθ.1
  exact (isNondegenerate_iff_hasTrivialMugerCenter k).trans
    ⟨DefectTQFT.Walls.isModular_of_hasTrivialMugerCenter hθ.2,
      DefectTQFT.Walls.hasTrivialMugerCenter_of_isModular⟩

end TensorCat
