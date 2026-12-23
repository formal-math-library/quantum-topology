import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits

/-!
# The restriction of sheaves to an open substack

## Main definitions

* `WebsterWilliamson.QuotientStack.OpenPart.restrict V U`: the intersection of two open parts, as an
  open part of the first one.
* `WebsterWilliamson.QuotientStack.SemiInvariant.restrict c V`: the restriction of a semi-invariant
  function.
* `WebsterWilliamson.QuotientStack.openRestriction F R V`: the restriction of sheaves on the charts
  to an open substack, as a stack of its own.
-/

open CategoryTheory Functor Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

section

variable {k : Type} [CommRing k] {S : QuotientStack k} (V U : OpenPart S)

/-- The intersection of two open parts, as an open part of the first one. -/
def OpenPart.restrict : OpenPart (Weil.openSubstack V) :=
  ⟨fun A _ _ ↦ ⟨{x | x.1 ∈ U.1 A}, fun g _ h ↦ (U.1 A).smul_mem g h⟩, fun A _ _ x ↦ U.2 A x.1⟩

/-- The restriction of a semi-invariant function to an open part. -/
def SemiInvariant.restrict (c : SemiInvariant S) : SemiInvariant (Weil.openSubstack V) :=
  ⟨fun A _ _ x ↦ c.1 A x.1, fun A B _ _ _ _ f x ↦ c.2.1 A B f x.1, fun A _ _ g x ↦ c.2.2 A g x.1⟩

end

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (V : OpenPart S)

/-- The restriction of sheaves on the charts to an open substack, as a stack of its own. -/
def openRestriction : Charts.WeilSheaf S F R ⥤ Charts.WeilSheaf (Weil.openSubstack V) F R :=
  Charts.restriction F R V ⋙ openSheaves F R V

instance : (openRestriction F R V).Additive where

instance : (openRestriction F R V).IsLeftAdjoint :=
  have : (Charts.restriction F R V).IsLeftAdjoint := (restrictionAdjunction F R V).isLeftAdjoint
  inferInstanceAs (_ ⋙ _).IsLeftAdjoint

instance : (openRestriction F R V).IsRightAdjoint :=
  have : (Charts.restriction F R V).IsRightAdjoint :=
    (extensionByZeroAdjunction F R V).isRightAdjoint
  inferInstanceAs (_ ⋙ _).IsRightAdjoint

instance : PreservesFiniteLimits (openRestriction F R V) :=
  have := (Adjunction.ofIsRightAdjoint (openRestriction F R V)).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits (openRestriction F R V) :=
  have := (Adjunction.ofIsLeftAdjoint (openRestriction F R V)).leftAdjoint_preservesColimits
  inferInstance

end WebsterWilliamson.QuotientStack
