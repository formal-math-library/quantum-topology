/-
The constant homomorphism is not the Turaev–Viro theory of the graded vector spaces of `ℤ/2`.
-/
import Canon.Lemmas.Supplements.TuraevViro.ToricFermion
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.NonExample

/-!
# A concrete homomorphism that is not the extended Turaev–Viro theory

The centre of the vector spaces graded by the group with two elements has an invertible object with
the twist `-1`, so the constant homomorphism at the unit category is not their extended Turaev–Viro
theory.

* `ShortProofs.TuraevViroConstant.not_isExtendedTheory_constHom_toric`: this non-example.
-/

open CategoryTheory MonoidalCategory BordismB TensorCat groupCohomology

noncomputable section

namespace ShortProofs.TuraevViroConstant

/-- The vector spaces over `ℂ` graded by the group with two elements, without a twist. -/
abbrev ToricInput := VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)

/-- For every choice of square roots the constant homomorphism at the unit category is not the
extended Turaev–Viro theory of the vector spaces graded by the group with two elements. -/
theorem not_isExtendedTheory_constHom_toric
    (r : {r : SimpleClass ToricInput → ℂ //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ ToricInput) = PivotalCategoryB.dim i.out) ∧
        (∀ i, r (SimpleClass.dual ℂ i) = r i) ∧ r (SimpleClass.unit ℂ ToricInput) = 1})
    (D : {D : ℂ // TensorCat.IsGlobalDimension ℂ ToricInput D}) :
    ¬ TuraevViro.IsExtendedTheory (constHom ℂ (BordismBicat 1)) ToricInput r D := by
  obtain ⟨X, Y, i, hX⟩ := Supplements.ToricFermion.exists_tensor_iso_unit_twist_neg
  exact not_isExtendedTheory_constHom ToricInput r D i (by norm_num) hX

end ShortProofs.TuraevViroConstant
