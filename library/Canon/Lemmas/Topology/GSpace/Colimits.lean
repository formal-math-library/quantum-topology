/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.GSpace.FreeCellComplex
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.CompactOpen

/-!
# Colimits of `G`-spaces

For a locally compact group `G` the colimit of a diagram of spaces with a continuous action of `G`
is again one: the action map is continuous because `G × X` is the colimit of the products.  So the
category of `G`-spaces has small colimits, and the functor that forgets the action preserves them.

## Main definitions

* `Supplements.toSpace`: the functor from `G`-spaces to spaces that forgets the action.
-/

universe u

open CategoryTheory Limits

namespace Supplements

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The functor from `G`-spaces to spaces that forgets the action. -/
abbrev toSpace : TopGSpace G ⥤ TopCat.{u} :=
  (Action.actionMapContinuous G).ι ⋙ Action.forget TopCat.{u} G

variable {G} [LocallyCompactSpace G]

/-- For a locally compact group a colimit of spaces on which it acts continuously is one. -/
instance isClosedUnderColimits (J : Type u) [SmallCategory J] :
    (Action.actionMapContinuous G).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have hc := isColimitOfPreserves (Action.forget TopCat.{u} G) p.isColimit
    have hj : ∀ j, Continuous fun q : G × (p.diag.obj j).V => ((p.diag.obj j).ρ q.1).hom q.2 :=
      p.prop_diag_obj
    have hs : ∀ j (g : G) (x : (p.diag.obj j).V),
        (X.ρ g).hom ((p.ι.app j).hom x) = (p.ι.app j).hom (((p.diag.obj j).ρ g).hom x) :=
      fun j g x => (ConcreteCategory.congr_hom ((p.ι.app j).comm g) x).symm
    have hx : ∀ x : X.V, Continuous fun g : G => (X.ρ g).hom x := fun x => by
      obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (forget TopCat.{u}) hc) x
      exact ((p.ι.app j).hom.hom.continuous.comp ((hj j).comp (continuous_id.prodMk
        continuous_const))).congr fun g => (hs j g y).symm
    let κ : X.V → C(G, X.V) := fun x => ⟨fun g => (X.ρ g).hom x, hx x⟩
    have hκ : Continuous κ := by
      refine (TopCat.continuous_iff_of_isColimit _ hc κ).2 fun j => ?_
      let a : C((p.diag.obj j).V × G, X.V) :=
        ⟨fun q => (p.ι.app j).hom (((p.diag.obj j).ρ q.2).hom q.1),
          (p.ι.app j).hom.hom.continuous.comp ((hj j).comp continuous_swap)⟩
      exact a.curry.continuous.congr fun y => ContinuousMap.ext fun g => (hs j g y).symm
    exact (hκ.comp continuous_snd).eval continuous_fst

/-- The category of spaces with a continuous action of a locally compact group has small
colimits. -/
instance : HasColimitsOfSize.{u, u} (TopGSpace G) :=
  ⟨fun _ _ => inferInstance⟩

/-- The space of a colimit of spaces with a continuous action of a locally compact group is the
colimit of the spaces. -/
instance : PreservesColimitsOfSize.{u, u} (toSpace G) where
  preservesColimitsOfShape {J} _ := by
    have : PreservesColimitsOfShape J (Action.actionMapContinuous G).ι := inferInstance
    infer_instance

end Supplements
