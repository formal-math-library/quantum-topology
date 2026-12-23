/-
Property F and finite braid group images under braided equivalences.
-/
import Canon.Lemmas.PropertyF.Basic
import Canon.Lemmas.TensorCat.Equivalence.Integral
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Property F is invariant under braided equivalences

Finite braid group images pass along braided equivalences, and so does property F between
fusion categories, where the two properties agree.  Together with the invariance of weak
integrality this transfers the equivalences between these properties, as in the property F
conjecture, from a fusion category to every braided equivalent category.

## Main results

* `PropertyF.hasFiniteBraidGroupImages_iff_of_isBraidedEquivalent`,
  `PropertyF.hasPropertyF_iff_of_isBraidedEquivalent`: invariance under braided equivalences.
* `PropertyF.tfae_of_isBraidedEquivalent`: an equivalence between finite braid group images,
  property F, a fixed proposition and weak integrality passes from a fusion category to every
  braided equivalent category.
-/

namespace PropertyF

open CategoryTheory MonoidalCategory TensorCat

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- Finite braid group images is invariant under braided equivalences. -/
theorem hasFiniteBraidGroupImages_iff_of_isBraidedEquivalent (h : IsBraidedEquivalent k C D) :
    HasFiniteBraidGroupImages C ↔ HasFiniteBraidGroupImages D := by
  obtain ⟨F, _, -, _⟩ := h
  exact hasFiniteBraidGroupImages_iff_of_equivalence F

/-- Property F passes to every category braided equivalent to a fusion category, and back. -/
theorem hasPropertyF_iff_of_isBraidedEquivalent [IsFusion k D]
    (h : IsBraidedEquivalent k C D) : HasPropertyF k C ↔ HasPropertyF k D := by
  have := h.isTensorEquivalent.symm.isFusion
  rw [hasPropertyF_iff_hasFiniteBraidGroupImages k, hasPropertyF_iff_hasFiniteBraidGroupImages k,
    hasFiniteBraidGroupImages_iff_of_isBraidedEquivalent h]

/-- An equivalence between finite braid group images, property F, a proposition `P` and weak
integrality passes from a fusion category to every braided equivalent category. -/
theorem tfae_of_isBraidedEquivalent [IsAlgClosed k] [IsFusion k D]
    {P : Prop}
    (h : IsBraidedEquivalent k C D)
    (hD : List.TFAE [HasFiniteBraidGroupImages D, HasPropertyF k D, P,
      IsWeaklyIntegral k D]) :
    List.TFAE [HasFiniteBraidGroupImages C, HasPropertyF k C, P, IsWeaklyIntegral k C] := by
  have e1 := hasFiniteBraidGroupImages_iff_of_isBraidedEquivalent h
  have e2 := hasPropertyF_iff_of_isBraidedEquivalent h
  have e4 := h.isTensorEquivalent.isWeaklyIntegral_iff
  tfae_have 1 ↔ 2 := by rw [e1, e2]; exact hD.out 0 1
  tfae_have 2 ↔ 3 := by rw [e2]; exact hD.out 1 2
  tfae_have 3 ↔ 4 := by rw [e4]; exact hD.out 2 3
  tfae_finish

end PropertyF
