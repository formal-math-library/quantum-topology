import Canon.Lemmas.Links3.Proofs.ModuleCategory.BimoduleFunctorAlong
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Linear

/-!
# Composites of bimodule functors along monoidal functors

The proofs compose the comparisons that make a functor linear along monoidal functors. Between
bimodule categories this is the official composition.
-/

open CategoryTheory MonoidalCategory TensorCat.BimoduleCategory

namespace Published3.Links.BimoduleMapAlong

universe v u w

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M] {C' D' N : Type u} [Category.{v} C'] [MonoidalCategory C']
  [Category.{v} D'] [MonoidalCategory D'] [Category.{v} N] [MonoidalLeftAction C' N]
  [MonoidalRightAction D' N] [TensorCat.BimoduleCategory C' D' N]
  {C'' D'' P : Type w} [Category.{v} C''] [MonoidalCategory C''] [Category.{v} D'']
  [MonoidalCategory D''] [Category.{v} P] [MonoidalLeftAction C'' P] [MonoidalRightAction D'' P]
  [TensorCat.BimoduleCategory C'' D'' P] {Φ : C ⥤ C'} [Φ.Monoidal] {Ψ : D ⥤ D'} [Ψ.Monoidal]
  {Φ' : C' ⥤ C''} [Φ'.Monoidal] {Ψ' : D' ⥤ D''} [Ψ'.Monoidal] {F : M ⥤ N} {G : N ⥤ P}

/-- The composite of two families of comparisons is the official composite of the bimodule functors
that they define. -/
theorem toOfficial_comp (I : Canon.BimoduleMapAlong Φ Ψ F middleAssocIso middleAssocIso)
    (J : Canon.BimoduleMapAlong Φ' Ψ' G middleAssocIso middleAssocIso) :
    toOfficial (Canon.BimoduleMapAlong.comp I J) =
      BimoduleFunctorAlong.comp (toOfficial I) (toOfficial J) :=
  rfl

end Published3.Links.BimoduleMapAlong
