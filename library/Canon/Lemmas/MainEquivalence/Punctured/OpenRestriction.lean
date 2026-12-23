import Canon.Lemmas.MainEquivalence.PrincipalSteps.PrincipalBound

/-!
# Restriction of complexes of modules over the operators to open sets

Let `r` be a function on a smooth affine scheme. Restriction of complexes of modules over the
differential operators to the open set where `r` is invertible has a fully faithful right adjoint,
extension from the open set. Both are exact, so they can be read on cohomology.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictAway`: restriction.
* `SatakeTheory.MainEquivalence.extendAway`: extension.
* `SatakeTheory.MainEquivalence.awayAdjunction`: the adjunction.
* `SatakeTheory.MainEquivalence.isZero_restrictAway_extendAway`: extension from another open set.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits
open DerivedGeometry.SmoothCrystals (inverseImage preservesFiniteLimits_colimits_inverseImage)

namespace SatakeTheory.MainEquivalence

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- Inverse image along a flat map is left exact. -/
theorem preservesFiniteLimits_inverseImage [Module.Flat A B] :
    PreservesFiniteLimits (inverseImage k A B) :=
  preservesFiniteLimits_colimits_inverseImage.1

/-- Inverse image along a flat map is right exact. -/
theorem preservesFiniteColimits_inverseImage [Module.Flat A B] :
    PreservesFiniteColimits (inverseImage k A B) :=
  preservesFiniteLimits_colimits_inverseImage.2

/-- Direct image along an étale map is left exact. -/
theorem preservesFiniteLimits_etaleImage [Algebra.FormallyEtale A B] :
    PreservesFiniteLimits (etaleImage k A B) :=
  have : PreservesLimitsOfSize.{0, 0} (etaleImage k A B) :=
    (inverseImageAdjunction k A B).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

omit [Algebra.Smooth k A] in
/-- Open sets are étale. -/
theorem formallyEtale_away (r : A) : Algebra.FormallyEtale A (Localization.Away r) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)

attribute [local instance] preservesFiniteLimits_inverseImage preservesFiniteColimits_inverseImage
  preservesFiniteLimits_etaleImage formallyEtale_away

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (r : A)

/-- **Restriction** to the open set where a function is invertible. -/
abbrev restrictAway : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k (Localization.Away r))) :=
  (inverseImage k A (Localization.Away r)).mapDerivedCategory

/-- **Extension** from the open set where a function is invertible. -/
abbrev extendAway :
    DerivedCategory (ModuleCat.{u} (differentialOperators k (Localization.Away r))) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k A)) :=
  (etaleImage k A (Localization.Away r)).mapDerivedCategory

/-- Extension from an open set is right adjoint to restriction. -/
def awayAdjunction : restrictAway (k := k) r ⊣ extendAway r :=
  (inverseImageAdjunction k A (Localization.Away r)).mapDerived

/-- Extension from an open set is fully faithful. -/
theorem nonempty_fullyFaithful_extendAway : Nonempty (extendAway (k := k) r).FullyFaithful :=
  have : (etaleImage k A (Localization.Away r)).Full := full_etaleImage (Submonoid.powers r)
  have : IsIso (awayAdjunction (k := k) r).counit :=
    isIso_mapDerived_counit (inverseImageAdjunction k A (Localization.Away r))
  ⟨(awayAdjunction r).fullyFaithfulROfIsIsoCounit⟩

instance full_extendAway : (extendAway (k := k) r).Full :=
  (nonempty_fullyFaithful_extendAway r).some.full

instance faithful_extendAway : (extendAway (k := k) r).Faithful :=
  (nonempty_fullyFaithful_extendAway r).some.faithful

/-- Restrictions are zero if the restrictions of the cohomology are. -/
theorem isZero_restrictAway_iff
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) :
    IsZero ((restrictAway r).obj K) ↔ ∀ n, IsZero ((inverseImage k A (Localization.Away r)).obj
      ((DerivedCategory.homologyFunctor _ n).obj K)) :=
  let e (n : ℤ) := ((inverseImage k A (Localization.Away r)).mapDerivedHomologyIso n).app K
  ⟨fun h n => ((DerivedCategory.homologyFunctor _ n).map_isZero h).of_iso (e n).symm,
    fun h => DerivedCategory.isZero_of_homology fun n => (h n).of_iso (e n)⟩

/-- **A complex that vanishes on an open set** does so after extension from another one. -/
theorem isZero_restrictAway_extendAway (s : A)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (h : IsZero ((restrictAway s).obj K)) :
    IsZero ((restrictAway s).obj ((extendAway r).obj ((restrictAway r).obj K))) := by
  let F := inverseImage k A (Localization.Away r)
  let G := etaleImage k A (Localization.Away r)
  refine (isZero_restrictAway_iff s _).2 fun n => ?_
  exact (isZero_inverseImage_etaleImage (A := Localization.Away r)
    ((isZero_restrictAway_iff s K).1 h n)).of_iso ((inverseImage k A (Localization.Away s)).mapIso
      ((G.mapDerivedHomologyIso n).app _ ≪≫ G.mapIso ((F.mapDerivedHomologyIso n).app K)))

end SatakeTheory.MainEquivalence

end
