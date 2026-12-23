import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint
import Canon.Other.Proofs.Lemmas.Category.Monad.Presentable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Algebras
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Presentable linear categories from monadic functors

A conservative linear right adjoint from a cocomplete category to a presentable linear category
which preserves colimits is monadic, and its monad is linear and cocontinuous. So the category is
equivalent to a presentable linear category of algebras, whose objects lie in the universe of those
of the target, and which is abelian when the target is.

## Main definitions

* `Canon.algebraPresentable`: the algebras over a cocontinuous linear monad.
* `Canon.algebraAbelian`: they form an abelian category over an abelian one.
* `Canon.monadicEquivalence`: the equivalence with the algebras.

## Main results

* `Canon.isLocallyPresentable_of_monadic`: the category is locally presentable.
-/

open CategoryTheory Limits

noncomputable section

namespace Canon

universe w v u u'

variable {A : Type u} [Category.{v} A]

/-- Local presentability is invariant under equivalences. -/
theorem isLocallyPresentable_of_equivalence {C : Type u'} [Category.{v} C] (e : A ≌ C)
    [IsLocallyPresentable.{v} A] : IsLocallyPresentable.{v} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} A
  have : HasColimitsOfSize.{v, v} A := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have : HasColimitsOfSize.{v, v} C :=
    Adjunction.has_colimits_of_equivalence e.inverse
  have : e.inverse.IsCardinalAccessible κ := ⟨fun J _ _ => inferInstance⟩
  exact ⟨⟨κ, inferInstance, e.toAdjunction.isCardinalLocallyPresentable κ⟩⟩

attribute [local instance] InternalEnd.algebraLinear

section Algebras

variable [Preadditive A] (T : Monad A) [(T : A ⥤ A).Additive]

section Presentable

variable [IsLocallyPresentable.{v} A] [PreservesColimitsOfSize.{v, v} (T : A ⥤ A)]

/-- The algebras over a cocontinuous linear monad, as a presentable linear category. -/
def algebraPresentable (k : Type w) [CommRing k] [Linear k A] [(T : A ⥤ A).Linear k] :
    PresentableLinearCategory.{w, v, max u v} k :=
  letI := isLocallyPresentable_algebra T
  { carrier := T.Algebra }

end Presentable

/-- Forgetting the structure of algebras is linear. -/
theorem forget_linear (k : Type w) [CommRing k] [Linear k A] [(T : A ⥤ A).Linear k] :
    T.forget.Linear k where
  map_smul _ _ := rfl

end Algebras

/-- The algebras over a monad which is additive and preserves finite colimits on an abelian
category form an abelian category. -/
@[instance_reducible]
def algebraAbelian [Abelian A] (T : Monad A) [(T : A ⥤ A).Additive]
    [PreservesFiniteColimits (T : A ⥤ A)] : Abelian T.Algebra :=
  have : HasFiniteLimits T.Algebra :=
    ⟨fun _ _ _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape T.forget⟩
  have : HasFiniteColimits T.Algebra :=
    ⟨fun _ _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape T.forget⟩
  have : PreservesFiniteLimits T.forget := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteColimits T.forget := ⟨fun _ _ _ => inferInstance⟩
  have : ∀ {X Y : T.Algebra} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := fun f =>
    have : IsIso (T.forget.map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso
        (Abelian.PreservesCoimageImageComparison.iso T.forget f).hom).2 inferInstance
    isIso_of_reflects_iso _ T.forget
  Abelian.ofCoimageImageComparisonIsIso

section Monadic

variable {C : Type u'} [Category.{v} C] {F : A ⥤ C} {U : C ⥤ A} (adj : F ⊣ U)
  [HasColimitsOfSize.{v, v} C] [PreservesColimitsOfSize.{v, v} U]

omit [HasColimitsOfSize.{v, v} C] in
/-- The monad of a cocontinuous right adjoint is cocontinuous. -/
theorem preservesColimits_toMonad :
    PreservesColimitsOfSize.{v, v} (adj.toMonad : A ⥤ A) := by
  have := adj.leftAdjoint_preservesColimits
  exact inferInstanceAs (PreservesColimitsOfSize.{v, v} (F ⋙ U))

omit [HasColimitsOfSize.{v, v} C] [PreservesColimitsOfSize.{v, v} U] in
/-- The monad of an additive right adjoint is additive. -/
theorem additive_toMonad [Preadditive A] [Preadditive C] [U.Additive] :
    (adj.toMonad : A ⥤ A).Additive := by
  have := adj.left_adjoint_additive
  exact inferInstanceAs (F ⋙ U).Additive

omit [HasColimitsOfSize.{v, v} C] [PreservesColimitsOfSize.{v, v} U] in
/-- The monad of a linear right adjoint is linear. -/
theorem linear_toMonad {k : Type w} [CommRing k] [Preadditive A] [Linear k A] [Preadditive C]
    [Linear k C] [U.Additive] [U.Linear k] :
    haveI := additive_toMonad adj
    (adj.toMonad : A ⥤ A).Linear k := by
  have := adj.left_adjoint_additive
  have := linear_leftAdjoint (k := k) adj
  exact inferInstanceAs ((F ⋙ U).Linear k)

variable [U.ReflectsIsomorphisms]

/-- A conservative cocontinuous right adjoint on a cocomplete category is monadic. -/
@[instance_reducible]
def monadicOfCocontinuous : MonadicRightAdjoint U :=
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0} C
  have : PreservesColimitsOfSize.{0, 0} U := preservesSmallestColimits_of_preservesColimits U
  have : Monad.HasCoequalizerOfIsSplitPair U := ⟨fun _ _ => inferInstance⟩
  have : Monad.PreservesColimitOfIsSplitPair U := ⟨fun _ _ => inferInstance⟩
  Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms adj

/-- The category is that of the algebras, by comparison. -/
def monadicEquivalence : C ≌ adj.toMonad.Algebra :=
  haveI : (Monad.comparison adj).IsEquivalence := (monadicOfCocontinuous adj).eqv
  (Monad.comparison adj).asEquivalence

/-- The equivalence followed by forgetting is the given functor. -/
def monadicEquivalenceForget : (monadicEquivalence adj).functor ⋙ adj.toMonad.forget ≅ U :=
  Monad.comparisonForget adj

include adj in
/-- A cocomplete category with a conservative cocontinuous right adjoint to a locally presentable
category is locally presentable. -/
theorem isLocallyPresentable_of_monadic [IsLocallyPresentable.{v} A] :
    IsLocallyPresentable.{v} C := by
  have := preservesColimits_toMonad adj
  have := isLocallyPresentable_algebra adj.toMonad
  exact isLocallyPresentable_of_equivalence (monadicEquivalence adj).symm

end Monadic

end Canon

end
