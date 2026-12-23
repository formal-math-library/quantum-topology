import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Unitary
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingAssembly

/-!
# Stacking unitary extensions

Deligne products and boson condensations of unitary categories are unitary, so stacking a unitary
minimal modular extension with a unitary one of super vector spaces gives a unitary extension.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon.MinimalModularExtension

universe v v' u u'

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

/-- Unitary minimal modular extensions can be stacked with those of super vector spaces to unitary
ones. -/
theorem exists_isUnitaryExtension_isStacking (hB : HasSuperVectorMuegerCentre B)
    (hE : IsSuperVectorCategory E)
    (M : {M : MinimalModularExtension B // M.IsUnitaryExtension})
    (N : {M : MinimalModularExtension E // M.IsUnitaryExtension}) :
    ∃ P : {M : MinimalModularExtension B // M.IsUnitaryExtension}, M.1.IsStacking N.1 P.1 := by
  let := M.1.ribbon
  let := N.1.ribbon
  obtain ⟨Q, _, _, _, _, _, _, _, _, _, _, G, _, hG, hQ⟩ :=
    exists_isRibbonDeligneProduct_isUnitary.{u, v} M.2.1 N.2.1
  obtain ⟨P, hs, hp, hu⟩ := exists_isStacking_of_deligneProduct hB hE M.1 N.1 M.2.2 N.2.2 hG
  exact ⟨⟨P, hu hQ, hp⟩, hs⟩

end Canon.MinimalModularExtension
