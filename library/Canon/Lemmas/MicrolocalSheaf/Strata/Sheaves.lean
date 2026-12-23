/-
Sheaves that are locally constant on a stratum and zero outside of it.
-/
import Canon.Lemmas.CategoryTheory.RestrictedEquivalence
import Canon.Lemmas.MicrolocalSheaf.Derived.Cut
import Canon.Topology.Sheaves.LocalSystem.Monodromy

/-!
# Sheaves on a stratum

A stratum is an open or closed subset of a space. The sheaves that are locally constant along the
stratum and zero outside of it are the locally constant sheaves on the stratum.

## Main definitions

* `MicrolocalSheaf.IsLocallyConstantOn S F`: the sheaf `F` is locally constant along `S`.
* `MicrolocalSheaf.stratumSheaves k S`: the sheaves that are locally constant along `S` and zero
  outside of it.
* `MicrolocalSheaf.stratumRestriction k S`: their restriction to `S`.

## Main results

* `MicrolocalSheaf.isEquivalence_stratumRestriction_of_isOpen`
* `MicrolocalSheaf.isEquivalence_stratumRestriction_of_isClosed`
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

instance TopCat.Sheaf.isClosedUnderIsomorphisms_locallyConstant {k : Type u} [Field k]
    {X : TopCat.{u}} : (locallyConstant X k).IsClosedUnderIsomorphisms where
  of_iso e hF x := by
    obtain ⟨U, hx, hU⟩ := hF x
    exact ⟨U, hx, Sheaf.isConstant_congr _ (U.sheafRestrict.mapIso e)⟩

namespace MicrolocalSheaf

variable {k : Type u} [Field k] {X : TopCat.{u}}

/-- The inclusion of a subspace. -/
abbrev subspaceInclusion (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- A sheaf is locally constant along a subset if its restriction to it is locally constant. -/
def IsLocallyConstantOn (S : Set X) (F : TopCat.Sheaf (ModuleCat.{u} k) X) : Prop :=
  ((pullback (ModuleCat.{u} k) (subspaceInclusion S)).obj F).IsLocallyConstant

variable (k)

/-- The sheaves that are locally constant along `S` and zero outside of it. -/
def stratumSheaves (S : Set X) : ObjectProperty (TopCat.Sheaf (ModuleCat.{u} k) X) := fun F ↦
  IsSupportedIn S F ∧ IsLocallyConstantOn S F

/-- The restriction of the sheaves on a stratum. -/
def stratumRestriction (S : Set X) :
    (stratumSheaves k S).FullSubcategory ⥤ TopCat.LocallyConstantSheaves k (TopCat.of S) :=
  ObjectProperty.lift _ ((stratumSheaves k S).ι ⋙ pullback (ModuleCat.{u} k) (subspaceInclusion S))
    fun F ↦ F.property.2

variable {S : Set X}

/-- The sheaves on an open stratum are the locally constant sheaves on it. -/
theorem isEquivalence_stratumRestriction_of_isOpen (hS : IsOpen S) :
    (stratumRestriction k S).IsEquivalence := by
  have hj : IsOpenEmbedding (subspaceInclusion S) := hS.isOpenEmbedding_subtypeVal
  let adj := extendByZeroAdjunction (R := k) hj
  refine ObjectProperty.isEquivalence_lift _ (fun F G hF _ ↦ ?_) fun G hG ↦ ?_
  · have : IsIso (adj.counit.app F) := isIso_cutOpenMap ⟨S, hS⟩ hF.1
    exact adj.map_bijective_of_isIso_counit F G
  · have := isIso_extendByZeroUnit (R := k) hj
    let e : G ≅ (pullback (ModuleCat.{u} k) (subspaceInclusion S)).obj ((extendByZero hj).obj G) :=
      (asIso adj.unit).app G
    exact ⟨_, ⟨fun x hx ↦ isZero_extendByZero_stalk hj (by simpa using hx) G,
      (locallyConstant _ k).prop_of_iso e hG⟩, ⟨e.symm⟩⟩

/-- The sheaves on a closed stratum are the locally constant sheaves on it. -/
theorem isEquivalence_stratumRestriction_of_isClosed (hS : IsClosed S) :
    (stratumRestriction k S).IsEquivalence := by
  have hi : IsClosedEmbedding (subspaceInclusion S) := hS.isClosedEmbedding_subtypeVal
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} k) (subspaceInclusion S)
  refine ObjectProperty.isEquivalence_lift _ (fun F G _ hG ↦ ?_) fun G hG ↦ ?_
  · have : IsIso (adj.unit.app G) := isIso_of_moduleStalk _ fun x ↦ by
      by_cases hx : x ∈ S
      · exact isIso_stalk_cutClosedMap ⟨S, hS⟩ hx G
      · exact (hG.1 x hx).isIso (isZero_pushforward_stalk hi (by simpa using hx) _) _
    exact adj.map_bijective_of_isIso_unit F G
  · have := isIso_inducingCounit (R := k) hi.isInducing
    let e : (pullback (ModuleCat.{u} k) (subspaceInclusion S)).obj
        ((pushforward (ModuleCat.{u} k) (subspaceInclusion S)).obj G) ≅ G :=
      (asIso adj.counit).app G
    exact ⟨_, ⟨fun x hx ↦ isZero_pushforward_stalk hi (by simpa using hx) G,
      (locallyConstant _ k).prop_of_iso e.symm hG⟩, ⟨e⟩⟩

end MicrolocalSheaf
