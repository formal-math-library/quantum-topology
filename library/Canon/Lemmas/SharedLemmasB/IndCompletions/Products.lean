/-
The Deligne–Kelly product of finitely cocomplete categories becomes that of presentable categories
under ind-completion.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Bilinear
import Canon.Lemmas.SharedLemmasB.IndCompletions.DeligneTargets

/-!
# Products and ind-completions

Let `M`, `N` and `P` be the ind-completions of linear categories `M₀`, `N₀` and `P₀`, and let
`U : M × N → P` extend `T : M₀ × N₀ → P₀`.

* `isDeligneKellyProduct_of_restriction`: when `T` is a product of finitely cocomplete categories,
  `U` is a product of presentable categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits PrTensor TensorCat

namespace SharedLemmasB.IndCompletions

variable {k : Type u} [Field k]
variable {M₀ : Type (u + 1)} [Category.{u} M₀] [Preadditive M₀] [Linear k M₀]
variable {N₀ : Type (u + 1)} [Category.{u} N₀] [Preadditive N₀] [Linear k N₀]
variable {P₀ : Type (u + 1)} [Category.{u} P₀] [Preadditive P₀] [Linear k P₀]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N] [IsLocallyPresentable.{u} P]
variable {I : M₀ ⥤ M} {J : N₀ ⥤ N} {K : P₀ ⥤ P}

/-- A cocontinuous bilinear functor on ind-completions that extends a product of finitely cocomplete
categories is a product of presentable categories. -/
theorem isDeligneKellyProduct_of_restriction [HasFiniteColimits M₀] [HasFiniteColimits N₀]
    (hI : IsIndCompletion I) (hI' : IsRightExactLinear k I) (hJ : IsIndCompletion J)
    (hJ' : IsRightExactLinear k J) (hK : IsIndCompletion K) (hK' : IsRightExactLinear k K)
    {T : M₀ ⥤ N₀ ⥤ P₀} (hT : TensorCat.IsDeligneKellyProduct k T) {U : M ⥤ N ⥤ P}
    (hU : IsCocontinuousBilinear k U)
    (e : I ⋙ U ⋙ (Functor.whiskeringLeft N₀ N P).obj J ≅
      T ⋙ (Functor.whiskeringRight N₀ P₀ P).obj K) : PrTensor.IsDeligneKellyProduct k U where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hU
  isEquivalence L _ _ _ _ := by
    have := hT.hasFiniteColimits
    have := hasColimitsOfSize_of_isLocallyPresentable L
    have := isEquivalence_of_isDeligneKellyProduct hT L
    have := isEquivalence_restrictCocontinuous (L := L) hK hK'
    have := isEquivalence_restrictCocontinuousBilinear (L := L) hI hI' hJ hJ'
    have := Functor.isEquivalence_of_iso
      (postcompRestrictIso L hT.rexBifunctor hU hI' hJ' hK' e).symm
    exact Functor.isEquivalence_of_comp_right _ (restrictCocontinuousBilinear L hI' hJ')

end SharedLemmasB.IndCompletions
