import Canon.Lemmas.FurtherTheorems.RelativeProduct.Involution
import Canon.Lemmas.ModularExtension.Minimal.DiagonalAlgebra
import Canon.ModularExtension.MinimalClasses
import Canon.StandardForms.GaloisSignature

/-!
# The gluing algebra of super vector spaces on a given direct sum

Let `C` be a braided fusion category with Müger centre `sVec`. Every direct sum of `𝟙` and
`T (ι f, κ f)` in a Deligne product of minimal extensions of `C` and of `sVec` carries a structure
of gluing algebra (`TensorCat.MinimalExtension.exists_isGluingAlgebra`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheorems.RelativeProduct Published3 StandardForms.GaloisSignature

universe u u₁

namespace TensorCat.MinimalExtension

/-- **The gluing algebra of super vector spaces** on a given direct sum of `𝟙` and
`T (ι f, κ f)`. -/
theorem exists_isGluingAlgebra {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] {η : SVec.1 ⥤ C} [η.Braided]
    (hη : IsBraidedFusionOver ℂ η) (E₁ : MinimalExtension C) (E₂ : MinimalExtension SVec.1)
    {P : Type u₁} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T)
    {b : BinaryBicone (𝟙_ P) (T.obj (E₁.ι.obj (η.obj SVec.fermion), E₂.ι.obj SVec.fermion))}
    (h : b.IsBilimit) :
    ∃ _ : MonObj b.pt, IsCondensable ℂ b.pt ∧
      IsGluingAlgebra ((η ⋙ E₁.ι).prod E₂.ι ⋙ T) b.pt := by
  obtain ⟨_, _, _, _, _, _, -⟩ := hη
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := SVec.1)
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have := hT.isFusion
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  have := SVec.simple_fermion
  obtain ⟨b', ⟨h'⟩, ⟨i⟩⟩ := exists_bicone_glue (η ⋙ E₁.ι) E₂.ι T
    ⟨fun i => SVec.not_nonempty_fermion_iso_unit ⟨i⟩⟩
    fun X _ => SVec.nonempty_iso_unit_or_fermion_of_simple X
  let e : glue (η ⋙ E₁.ι) E₂.ι T ≅ b.pt := i ≪≫ h'.isLimit.conePointUniqueUpToIso h.isLimit
  let _ := MonObj.ofIso e
  exact ⟨inferInstance, (isCondensable_glue (η ⋙ E₁.ι) E₂.ι T hb).monObjOfIso ℂ e,
    (isGluingAlgebra_glue _ _ _).of_iso e⟩

end TensorCat.MinimalExtension
