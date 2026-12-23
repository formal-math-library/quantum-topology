/-
The universal property of a relative product and that of its restriction to compact objects.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.BalancedRestriction
import Canon.Lemmas.SharedLemmasB.IndCompletions.RelativeProducts

/-!
# Relative products and restriction to compact objects

Let a monoidal category `C` act on `M` from the right and on `N` from the left, all three locally
finitely presentable, and let `K : Q₀ ⥤ Q` exhibit an ind-completion. Let the cocontinuous balanced
functor `B : M × N → Q` extend `B₀`, which is defined on compact objects and has values in `Q₀`.

* `isEquivalence_postcompBalanced_iff`: for a cocomplete target the universal properties of `B` and
  `B₀` agree.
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

variable [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft N c)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight C n)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorLeft c)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorRight c)]

variable [IsLocallyPresentable.{u} Q] [HasFiniteColimits Q₀]

/-- For a cocomplete target the universal property of a balanced functor is that of its restriction
to compact objects. -/
theorem isEquivalence_postcompBalanced_iff {B : BalancedFunctor k C M N Q}
    (hB : IsCocontinuousBilinear k B.functor) (hK : IsIndCompletion K)
    (hK' : IsRightExactLinear k K) {B₀ : BalancedFunctor k (Compact C) (Compact M) (Compact N) Q₀}
    (e : (restrictBalanced C M N Q).obj ⟨B, hB⟩ ≅ B₀.postcomp K hK')
    (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] [HasColimitsOfSize.{u, u} L] :
    (postcompBalanced k L B hB).IsEquivalence ↔ (B₀.postcompFunctor L).IsEquivalence := by
  have : (restrictBalanced (k := k) C M N L).IsEquivalence :=
    { faithful := faithful_restrictBalanced
      full := full_restrictBalanced
      essSurj := essSurj_restrictBalanced }
  have := isEquivalence_restrictCocontinuous (L := L) hK hK'
  let i := postcompRestrictBalancedIso L hB hK' e
  constructor
  · intro h
    have := Functor.isEquivalence_of_iso i
    exact Functor.isEquivalence_of_comp_left (restrictCocontinuous L hK') _
  · intro h
    have := Functor.isEquivalence_of_iso i.symm
    exact Functor.isEquivalence_of_comp_right _ (restrictBalanced C M N L)

end SharedLemmasB.IndCompletions
