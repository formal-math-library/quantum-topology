import Canon.Lemmas.ModularExtension.Minimal.DiagonalProduct
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
import Canon.Lemmas.ModularExtension.Sixteen.ProductGlue
import Canon.Lemmas.ModularExtension.Sixteen.ProductMuger
import Canon.Lemmas.ModularExtension.Sixteen.ProductTransport
import Canon.ModularExtension.MinimalClasses
import Canon.ModularExtension.RelativeProduct

/-!
# Relative products over `sVec` of minimal extensions of super vector spaces

Over `sVec` itself a relative product (`TensorCat.IsRelativeProductOverSVec`) is a diagonal
condensation along the fermion.  Any diagonal condensation of two minimal extensions of `sVec` is
equivalent, functor and category, to the free module functor to the local modules over the
diagonal algebra, which is a minimal extension; and some minimal extension is such a
condensation, as the Deligne product of two categories of standard type exists.
-/

universe u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits MonObj

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {j : SVec.1 ⥤ Z} [j.Braided]

/-- Over `sVec` itself a relative product is a diagonal condensation along the fermion. -/
theorem isRelativeProductOverSVec_iff_isDiagonalCondensation_fermion [ι.Additive] [ι.Linear ℂ]
    [ι.Full] [ι.Faithful] [ι'.Additive] [ι'.Linear ℂ] [ι'.Full] [ι'.Faithful] :
    IsRelativeProductOverSVec ι ι' j ↔ IsDiagonalCondensation ι ι' j SVec.fermion := by
  have hη : mugerCenter SVec.1 = (𝟭 SVec.1).essImage := by
    rw [SVec.mugerCenter_eq_top]
    exact funext fun X => propext ⟨fun _ => ⟨X, ⟨Iso.refl _⟩⟩, fun _ => trivial⟩
  constructor
  · rintro ⟨η', _, _, _, _, _, hess, h⟩
    obtain ⟨t⟩ := SVec.nonempty_obj_fermion_iso_of_essImage_eq_essImage η' (𝟭 SVec.1)
      (hess.symm.trans hη)
    exact h.of_obj_iso t
  · intro h
    exact ⟨𝟭 SVec.1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hη, h⟩

/-- **A diagonal condensation of minimal extensions of `sVec` is a minimal extension.** -/
theorem IsDiagonalCondensation.isMinimalExtension (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hd : IsDiagonalCondensation ι ι' j SVec.fermion) :
    IsMinimalExtension j := by
  have := hι.additive
  obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  exact hd.isMinimalExtension_of_transparent hι hι' (by rw [SVec.mugerCenter_eq_top]; trivial) t
    fun c hc _ => by
      have := hc
      exact SVec.nonempty_iso_unit_or_fermion_of_simple c

/-- **Two minimal extensions of `sVec` have a relative product over `sVec`.** -/
theorem MinimalExtension.exists_isRelativeProductOverSVec (E₁ E₂ : MinimalExtension SVec.1) :
    ∃ E₃ : MinimalExtension SVec.1, IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι := by
  obtain ⟨ξ₁, h₁⟩ := E₁.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₂, h₂⟩ := E₂.isMinimalExtension.exists_isInvariant
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', -⟩ :=
    (E₁.isMinimalExtension.hasType h₁).exists_deligneProduct (E₂.isMinimalExtension.hasType h₂)
  obtain ⟨A, _, _, hA, ⟨b, e, ⟨hb⟩, hη, φ, hφ⟩, h⟩ :=
    Sixteen.exists_isCondensable_diagonal E₁.isMinimalExtension E₂.isMinimalExtension hT hT'
  let _ := Functor.constUnitMonoidalB SVec.1 (D := E₂.carrier)
  let _ := prodConstCompBraided E₁.ι T hT'
  have hj := Sixteen.isMinimalExtension_freeFunctor_diagonal E₁.isMinimalExtension
    E₂.isMinimalExtension hT hT' A h hA b hb e hη φ hφ
  obtain ⟨E, hE⟩ := hj.exists_modularExtension_isEquivalentExtension
  exact ⟨⟨E.carrier, E.ι, E.isMinimalExtension⟩,
    isRelativeProductOverSVec_iff_isDiagonalCondensation_fermion.2
      ((IsDiagonalCondensation.of_localMod E₂.ι T hT hT' A hA b hb e φ h).of_isEquivalentExtension
        hE)⟩

end TensorCat
