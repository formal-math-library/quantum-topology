import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.MicrolocalSheaf.Manifold.OpenEmbedding

/-!
# Objects supported in a closed subspace

An object of the derived category of sheaves whose stalks vanish outside a closed subspace is the
direct image of its restriction to the subspace.

## Main results

* `TopCat.Sheaf.Microlocal.isIso_derivedClosedUnit`.
-/

universe w w' u

open CategoryTheory Limits Topology
open MicrolocalSheaf (derivedClosedPushforward)

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {i : X ⟶ Y} (hi : IsClosedEmbedding i)

variable (R) in
/-- Inverse image is left adjoint to direct image along a closed embedding on derived
categories. -/
def derivedClosedAdjunction : derivedPullback R i ⊣ derivedClosedPushforward R hi :=
  haveI := pushforward_preservesFiniteColimits (R := R) hi
  haveI : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) i) :=
    haveI := (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).isRightAdjoint
    inferInstance
  haveI : (pushforward (ModuleCat.{u} R) i).Additive :=
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).right_adjoint_additive
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).mapDerived

/-- The counit of inverse and direct image along a closed embedding is invertible. -/
theorem isIso_derivedClosedCounit : IsIso (derivedClosedAdjunction R hi).counit := by
  have := pushforward_preservesFiniteColimits (R := R) hi
  have : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) i) :=
    haveI := (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).isRightAdjoint
    inferInstance
  have : (pushforward (ModuleCat.{u} R) i).Additive :=
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).right_adjoint_additive
  have := isIso_inducingCounit (R := R) hi.isInducing
  exact (derivedClosedAdjunction R hi).isIso_counit_of_iso
    ((Functor.mapDerivedComp (pushforward (ModuleCat.{u} R) i)
      (pullback (ModuleCat.{u} R) i)).symm ≪≫
      NatIso.mapDerived (asIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).counit) ≪≫
        Functor.mapDerivedId)

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- A direct image along a closed embedding has stalks in the closed subspace. -/
theorem hasStalksIn_derivedClosedPushforward (F : SheafDerived R X) :
    HasStalksIn (Set.range i) ((derivedClosedPushforward R hi).obj F) := by
  have := pushforward_preservesFiniteColimits (R := R) hi
  have : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) i) :=
    haveI := (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).isRightAdjoint
    inferInstance
  have : (pushforward (ModuleCat.{u} R) i).Additive :=
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).right_adjoint_additive
  exact fun y hy ↦ isZero_mapDerived_obj (moduleStalk R y)
    (fun G ↦ isZero_pushforward_stalk hi hy G) F

/-- An object with stalks in a closed subspace is the direct image of its restriction. -/
theorem isIso_derivedClosedUnit {F : SheafDerived R Y} (h : HasStalksIn (Set.range i) F) :
    IsIso ((derivedClosedAdjunction R hi).unit.app F) := by
  rw [isIso_iff_derivedStalk]
  intro y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    refine (isIso_derivedPullback_map_iff _).1 ?_ x
    have := isIso_derivedClosedCounit (R := R) hi
    have : IsIso ((derivedPullback R i).map ((derivedClosedAdjunction R hi).unit.app F) ≫
        (derivedClosedAdjunction R hi).counit.app ((derivedPullback R i).obj F)) := by
      erw [(derivedClosedAdjunction R hi).left_triangle_components]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ ((derivedClosedAdjunction R hi).counit.app _)
  · exact ⟨0, (h y hy).eq_of_src _ _,
      (hasStalksIn_derivedClosedPushforward hi _ y hy).eq_of_src _ _⟩

end TopCat.Sheaf.Microlocal
