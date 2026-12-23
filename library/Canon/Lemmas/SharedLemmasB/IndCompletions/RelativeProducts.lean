/-
The relative Deligne–Kelly product of finitely cocomplete categories becomes that of presentable
categories under ind-completion.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.BalancedRestriction
import Canon.Lemmas.PrTensor.Bimodule
import Canon.TensorCat.RelativeDeligneKelly

/-!
# Relative products and ind-completions

Let a monoidal category `C` act on `M` from the right and on `N` from the left, all three locally
finitely presentable, and let `K : Q₀ ⥤ Q` exhibit an ind-completion. Let the cocontinuous balanced
functor `B : M × N → Q` extend `B₀`, which is defined on compact objects and has values in `Q₀`.

* `postcompRestrictBalancedIso`: restriction takes composition with `B` to composition with `B₀`.
* `isRelativeDeligneKellyProduct_of_restriction`: when `B₀` is a relative product of finitely
  cocomplete categories, `B` is a relative product of presentable categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat
open HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace SharedLemmasB.IndCompletions

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [(ObjectProperty.isFinitelyPresentable.{u} C).IsMonoidal] [IsLocallyFinitelyPresentable.{u} C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [IsCompactRightAction C M] [IsLocallyFinitelyPresentable.{u} M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [IsCompactLeftAction C N] [IsLocallyFinitelyPresentable.{u} N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {Q₀ : Type (u + 1)} [Category.{u} Q₀] [Preadditive Q₀] [Linear k Q₀] {K : Q₀ ⥤ Q}

attribute [local instance] rightActionOnCompact leftActionOnCompact

variable (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] in
/-- Composition with a balanced functor becomes composition with its restriction. -/
def postcompRestrictBalancedIso {B : BalancedFunctor k C M N Q}
    (hB : IsCocontinuousBilinear k B.functor) (hK : IsRightExactLinear k K)
    {B₀ : BalancedFunctor k (Compact C) (Compact M) (Compact N) Q₀}
    (e : (restrictBalanced C M N Q).obj ⟨B, hB⟩ ≅ B₀.postcomp K hK) :
    postcompBalanced k L B hB ⋙ restrictBalanced C M N L ≅
      restrictCocontinuous L hK ⋙ B₀.postcompFunctor L :=
  NatIso.ofComponents (fun G => BalancedFunctor.postcompIso e G.obj G.property.isRightExactLinear)
    fun {G G'} γ => by
      apply BalancedFunctor.Hom.ext
      ext m n
      exact (γ.hom.naturality ((e.hom.natTrans.app m).app n)).symm

/-- **Relative products and ind-completion.** A cocontinuous balanced functor whose restriction to
compact objects is a relative product of finitely cocomplete categories is a relative product of
presentable categories. -/
theorem isRelativeDeligneKellyProduct_of_restriction [IsLocallyPresentable.{u} Q]
    [HasFiniteColimits Q₀]
    [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
    [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
    {B : BalancedFunctor k C M N Q} (hB : IsCocontinuousBilinear k B.functor)
    (hK : IsIndCompletion K) (hK' : IsRightExactLinear k K)
    {B₀ : BalancedFunctor k (Compact C) (Compact M) (Compact N) Q₀}
    (e : (restrictBalanced C M N Q).obj ⟨B, hB⟩ ≅ B₀.postcomp K hK')
    (h : TensorCat.IsRelativeDeligneKellyProduct k B₀) :
    PrTensor.IsRelativeDeligneKellyProduct k B where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hB
  isEquivalence L _ _ _ _ := by
    have := hasFiniteColimits_of_hasColimitsOfSize L
    have := h.isEquivalence L
    have := isEquivalence_restrictCocontinuous (L := L) hK hK'
    have := Functor.isEquivalence_of_iso (postcompRestrictBalancedIso L hB hK' e).symm
    have := faithful_restrictBalanced (k := k) (C := C) (M := M) (N := N) (L := L)
    have := full_restrictBalanced (k := k) (C := C) (M := M) (N := N) (L := L)
    exact
      { faithful := Functor.Faithful.of_comp _ (restrictBalanced C M N L)
        full := Functor.Full.of_comp_faithful _ (restrictBalanced C M N L)
        essSurj := Functor.essSurj_of_comp_fully_faithful _ (restrictBalanced C M N L) }

end SharedLemmasB.IndCompletions
