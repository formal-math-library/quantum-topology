import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedTransport

/-!
# The restriction to a closed subset as a unit

The derived direct image along the inclusion of a closed subset is fully faithful.  The map from
an object to the direct image of its restriction to the closed subset is the map to the closed cut.
-/

universe w w' u

open CategoryTheory TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
open Limits hiding pullback

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The derived direct image along a closed embedding is fully faithful. -/
theorem isIso_counit_of_isClosedEmbedding {i : X ⟶ Y} (hi : IsClosedEmbedding i) :
    IsIso (directImageAdjunction R i).counit := by
  have : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) i) :=
    have := (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  have := pushforward_preservesFiniteColimits (R := R) hi
  have : PreservesFiniteLimits
      (pushforward (ModuleCat.{u} R) i ⋙ pullback (ModuleCat.{u} R) i) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits
      (pushforward (ModuleCat.{u} R) i ⋙ pullback (ModuleCat.{u} R) i) :=
    comp_preservesFiniteColimits _ _
  have := isIso_inducingCounit (R := R) hi.isInducing
  exact (directImageAdjunction R i).isIso_counit_of_iso
    (Functor.isoWhiskerRight (Functor.rightDerivedPlusIsoOfExact _) _ ≪≫
      (Functor.mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus
        (asIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).counit) ≪≫
          Functor.mapDerivedPlusId _)

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)] (C : Closeds X)

/-- On the closed subset, the unit of its inclusion is invertible on stalks. -/
theorem isIso_stalkPlus_closedUnit {x : X} (hx : x ∈ C) (E : DPlus R X) :
    IsIso ((stalkPlus R x).map ((directImageAdjunction R (closedIncl C)).unit.app E)) := by
  have := isIso_counit_of_isClosedEmbedding (R := R) (isClosedEmbedding_closedIncl C)
  have : (directImagePlus R (closedIncl C)).Full :=
    (directImageAdjunction R (closedIncl C)).full_R_of_isSplitMono_counit_app
  have : (directImagePlus R (closedIncl C)).Faithful :=
    (directImageAdjunction R (closedIncl C)).faithful_R_of_epi_counit_app
  have h (z : TopCat.of (C : Set X)) : IsIso ((stalkPlus R (closedIncl C z)).map
      ((directImageAdjunction R (closedIncl C)).unit.app E)) := by
    refine (NatIso.isIso_map_iff (inverseImageStalkPlusIso (R := R) (closedIncl C) z) _).1 ?_
    rw [Functor.comp_map]
    infer_instance
  exact h ⟨x, hx⟩

theorem hasStalksIn_closedUnit (E : DPlus R X) : HasStalksInPlus (C : Set X)
    ((inverseImagePlus R (closedIncl C) ⋙ directImagePlus R (closedIncl C)).obj E) := by
  intro x hx
  have h : IsZero ((stalkPlus R x).obj ((cutClosedPlus R C).obj E)) :=
    hasStalksIn_cutClosedPlus C E x hx
  exact h.of_iso ((stalkPlus R x).mapIso ((cutClosedPlusIso R C).symm.app E))

/-- The restriction to a closed subset, followed by the direct image, is the closed cut. -/
def closedUnitIso : inverseImagePlus R (closedIncl C) ⋙ directImagePlus R (closedIncl C) ≅
    cutClosedPlus R C :=
  ((Functor.leftUnitor _).symm ≪≫ cutClosedPlusIsoOfStalk C (T := 𝟭 _)
    (directImageAdjunction R (closedIncl C)).unit
    (hasStalksIn_closedUnit C) fun E _ hx => isIso_stalkPlus_closedUnit C hx E).symm

/-- The unit of the inclusion of a closed subset is the map to the closed cut. -/
theorem unit_closedUnitIso : (directImageAdjunction R (closedIncl C)).unit ≫
    (closedUnitIso C).hom = cutClosedPlusMap R C := by
  rw [closedUnitIso, Iso.symm_hom, Iso.comp_inv_eq]
  refine NatTrans.ext (funext fun E => ?_)
  refine (cutClosedPlusMap_isoOfStalk C (T := 𝟭 _) _ (hasStalksIn_closedUnit C)
    (fun E _ hx => isIso_stalkPlus_closedUnit C hx E) E).symm.trans ?_
  simp

end StatementNotions.WebsterWilliamson
