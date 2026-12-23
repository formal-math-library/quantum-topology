import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
import Canon.Lemmas.ModularExtension.Sixteen.ProductGlue
import Canon.Lemmas.ModularExtension.Sixteen.ProductMuger
import Canon.Lemmas.ModularExtension.Sixteen.ProductTransport

/-!
# Two modular extensions of super vector spaces have a product over `sVec`

Let `E₁` and `E₂` be modular extensions of the category `sVec` of super vector spaces, and
`T : E₁ × E₂ ⥤ P` a Deligne product of their carriers, braided for the product braiding.  The
diagonal fermion `T (ι₁ f, ι₂ f)` is a boson of `P` and carries a condensable algebra `A`
(`TensorCat.Sixteen.exists_isCondensable_diagonal`).  The free module functor
`c ↦ T (ι₁ c, 𝟙) ⊗ A` is a minimal extension of `sVec` by the local `A`-modules
(`TensorCat.Sixteen.isMinimalExtension_freeFunctor_diagonal`), and a diagonal condensation of
`E₁` and `E₂` (`TensorCat.IsDiagonalCondensation.of_localMod`).  Every minimal extension of
`sVec` is equivalent to a modular extension
(`TensorCat.IsMinimalExtension.exists_modularExtension_isEquivalentExtension`), to which the
diagonal condensation is carried
(`TensorCat.IsDiagonalCondensation.of_isEquivalentExtension`): it is a product of `E₁` and `E₂`
over `sVec`.

The Deligne product exists because the carriers are of a standard type
(`TensorCat.Sixteen.HasType.exists_deligneProduct`).

## Main results

* `TensorCat.Sixteen.exists_isProductOverSVec_of_isDeligneProduct`: the product over `sVec`
  from a Deligne product of the carriers.
* `TensorCat.Sixteen.exists_isProductOverSVec`: any two modular extensions of `sVec` have a
  product over `sVec`.
-/

namespace TensorCat

namespace Sixteen

open CategoryTheory MonoidalCategory Limits

/-- **Two modular extensions of `sVec` with a Deligne product have a product over `sVec`.**
Let `T : E₁ × E₂ ⥤ P` be a Deligne product of the carriers of two modular extensions of
`sVec`, braided for the product braiding, where `P` has coequalizers preserved by its tensor
product.  Then some modular extension of `sVec` is a product of `E₁` and `E₂` over `sVec`: it
is equivalent to the local modules over the condensable algebra `𝟙 ⊕ T (ι₁ f, ι₂ f)` of
`P`. -/
theorem exists_isProductOverSVec_of_isDeligneProduct (E₁ E₂ : ModularExtension SVec.1)
    {P : Type 1} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hT' : IsProdBraided T) : ∃ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ := by
  obtain ⟨A, _, _, hA, ⟨b, e, ⟨hb⟩, hη, φ, hφ⟩, h⟩ :=
    exists_isCondensable_diagonal E₁.isMinimalExtension E₂.isMinimalExtension hT hT'
  let _ := Functor.constUnitMonoidalB SVec.1 (D := E₂.carrier)
  let _ := prodConstCompBraided E₁.ι T hT'
  have hj := isMinimalExtension_freeFunctor_diagonal E₁.isMinimalExtension E₂.isMinimalExtension
    hT hT' A h hA b hb e hη φ hφ
  obtain ⟨E₃, hE₃⟩ := hj.exists_modularExtension_isEquivalentExtension
  have hd := IsDiagonalCondensation.of_localMod E₂.ι T hT hT' A hA b hb e φ h
  exact ⟨E₃, isProductOverSVec_iff_isDiagonalCondensation_fermion.2
    (hd.of_isEquivalentExtension hE₃)⟩

/-- **Any two modular extensions of the category of super vector spaces have a product over
`sVec`.** -/
theorem exists_isProductOverSVec (E₁ E₂ : ModularExtension SVec.1) :
    ∃ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ := by
  obtain ⟨ξ₁, h₁⟩ := E₁.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₂, h₂⟩ := E₂.isMinimalExtension.exists_isInvariant
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', -⟩ :=
    (E₁.isMinimalExtension.hasType h₁).exists_deligneProduct (E₂.isMinimalExtension.hasType h₂)
  exact exists_isProductOverSVec_of_isDeligneProduct E₁ E₂ T hT hT'

end Sixteen

end TensorCat
