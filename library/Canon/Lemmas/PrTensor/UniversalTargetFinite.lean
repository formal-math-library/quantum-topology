/-
Relative tensor products of finite categories are universal for functors to finite categories.
-/
import Canon.Lemmas.PrTensor.UniversalTarget
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor

/-!
# Universal balanced functors of finite categories

A right exact linear functor between finite linear categories has a right adjoint, so that it
preserves all colimits. The universal property of the relative Deligne tensor product of finite
categories, which speaks of right exact functors, is therefore the property
`PrTensor.IsUniversalFor` for every finite category.

* `TensorCat.IsRightExactLinear.isCocontinuousLinear`: right exact linear functors between finite
  categories are cocontinuous.
* `TensorCat.IsRelativeDeligneProduct.isUniversalFor`: relative Deligne tensor products of finite
  categories are universal for every finite category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

section Cocontinuous

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]

/-- A right exact linear functor between finite linear categories preserves all colimits. -/
theorem IsRightExactLinear.isCocontinuousLinear {F : M ⥤ N} (hF : IsRightExactLinear k F) :
    IsCocontinuousLinear k F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  have : HasFiniteColimits N := Abelian.hasFiniteColimits
  have := hF.isLeftAdjoint IsLocallyFinite.finite_hom
  exact ⟨hF.1, hF.2.1, (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits⟩

end Cocontinuous

variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {U : BalancedFunctor k B M N Q}

/-- A relative Deligne tensor product of finite categories is universal for functors to every finite
category. -/
theorem IsRelativeDeligneProduct.isUniversalFor [IsFiniteAbelian k M] [IsFiniteAbelian k N]
    [IsFiniteAbelian k Q] [IsFiniteAbelian k L] (hU : IsRelativeDeligneProduct k U) :
    IsUniversalFor U L := by
  have hb : IsCocontinuousBilinear k U.functor :=
    ⟨fun m => (U.isRightExactBilinear.1 m).isCocontinuousLinear,
      fun n => (U.isRightExactBilinear.2 n).isCocontinuousLinear⟩
  refine ⟨hb, ?_⟩
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := L)
  subst ha
  have := hU.isEquivalence L
  let Φ := postcompBalanced k L U hb
  have e : Φ ⋙ (cocontinuousBalanced k B M N L).ι ≅
      ObjectProperty.ιOfLE
          (show cocontinuousLinear k Q L ≤ TensorCat.rightExactLinear k Q L from
            fun _ hG => IsCocontinuousLinear.isRightExactLinear k hG) ⋙ U.postcompFunctor L :=
    Iso.refl _
  have hfaith : Φ.Faithful := Functor.Faithful.of_comp_iso e
  have hfull : Φ.Full := Functor.Full.of_comp_faithful_iso e
  refine { faithful := hfaith, full := hfull, essSurj := ⟨fun G => ?_⟩ }
  let G' := (U.postcompFunctor L).objPreimage G.obj
  exact ⟨⟨G'.obj, G'.property.isCocontinuousLinear⟩,
    ⟨ObjectProperty.isoMk _ ((U.postcompFunctor L).objObjPreimageIso G.obj)⟩⟩

end TensorCat
