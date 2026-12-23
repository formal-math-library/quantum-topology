import Canon.Lemmas.ModularExtension.Relative.Product
import Canon.Lemmas.ModularExtension.Relative.ProductExists

/-!
# The relative product as a category of local modules

Let `C` be a braided fusion category with Müger centre `E`, let `M` be a minimal extension of `C`
and `N` one of `E`. In any Deligne product of `M` and `N` the local modules over the gluing algebra
of `E` are the relative product `M ⊠_E N`: an extension of `C` is a relative product exactly when it
is equivalent to them.

* `FurtherTheorems.isRelativeProduct_iff_isEquivalentExtension_glue`: the theorem.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat TensorCat.LocalMod FurtherTheorems.RelativeProduct StandardForms.GaloisSignature

universe v u₀ u u₁ u₂ u₃

namespace FurtherTheorems

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {η : E ⥤ C} [η.Braided] [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful]
  {ι : C ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  {κ : E ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  {j : C ⥤ Z} [j.Braided]

/-- **The relative product is the category of local modules over the gluing algebra** in any Deligne
product `P` of the two extensions: an extension `j` of `C` is a relative product exactly when it is
equivalent to the extension by free local modules. -/
theorem isRelativeProduct_iff_isEquivalentExtension_glue (hη : IsBraidedFusionOver ℂ η)
    (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ) {P : Type (max 1 u₁ u₂)}
    [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P]
    [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (T : M × N ⥤ P) [T.Monoidal]
    [Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)]
    (hd : ∀ c, Centralize ((ι ⋙ fstFunctor T).obj c) (glue (η ⋙ ι) κ T)) :
    IsRelativeProduct η (𝟭 E) ι κ j (η ⋙ j) ↔
      IsEquivalentExtension (freeFunctor (ι ⋙ fstFunctor T) hd) j := by
  refine ⟨fun h => ?_, isRelativeProduct_of_isEquivalentExtension_glue hη hι hκ T hd⟩
  obtain ⟨_, _, _, _, _, _, -⟩ := id hη
  obtain ⟨E₁, e₁⟩ := hι.exists_minimalExtension_isEquivalentExtension
  obtain ⟨E₂, e₂⟩ := hκ.exists_minimalExtension_isEquivalentExtension
  obtain ⟨E₃, h₃⟩ := exists_isRelativeProduct hη E₁ E₂
  have h₀ := isRelativeProduct_of_isEquivalentExtension_glue hη hι hκ T hd (.refl _)
  exact (h₀.isEquivalentExtension E₃.isMinimalExtension h₃ e₁.symm e₂.symm).trans
    (h.isEquivalentExtension E₃.isMinimalExtension h₃ e₁.symm e₂.symm).symm

end FurtherTheorems
