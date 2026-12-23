import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FullyDualizable
import Canon.CobordismLurie.AnyUniverse.Proofs.Lift
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Reduction
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Group
import Canon.Lemmas.HigherCat.Proofs.MetComponents
import Canon.Lemmas.HigherCat.Proofs.TwoMorphismMaps
import Canon.Lemmas.Supplements.CobordismAction.FramedTheories
import Canon.Lemmas.Supplements.CobordismAction.Proofs.RigidBraidedObjects

/-!
# Framed theories with values in small targets

Let `E` be a symmetric monoidal (∞,3)-category and `g` a symmetric monoidal functor to `E` from the
lift of a small one, `Z`.  Composition with `g` takes the framed theories with values in `Z` to
those with values in `E`, and the rotations act on both in the same way.

## Main definition

* `Supplements.theoriesMap`

## Main result

* `Supplements.theoriesMap_evalPoint`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion CobordismLurie CobordismLurie.AnyUniverse

noncomputable section

namespace Supplements

variable {E : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (g : liftGamma.{1} Z ⟶ E)

/-- Framed theories with values in a small target as theories with values in a large one. -/
def theoriesMap : (⟨liftSSet.{1} (framedTheories Z)⟩ : Mod SSet.{1} rotations) ⟶
    (Mod.comap rotationsToOrthogonal).obj (framedTheoriesMod 3 E) where
  hom := (framedTheoriesLiftIso 3 Z).hom ≫
    (funPostcomp (liftGamma.{1} (PBordFrGamma 3 3)) g).app (op (zeroIndex 3))
  isModHom := (isModHom_iff_smulApp rotations _ _ _).2 fun c x y =>
    (isModHom_iff_smulApp _ _ _ _).1 (isModHom_funPostcomp
      (A := liftGamma.{1} (PBordFrGamma 3 3)) g) c (rotationsToOrthogonal.app c x)
        ((framedTheoriesLiftIso 3 Z).hom.app c y)

/-- The value at the point of the composite theory is the image of the value at the point. -/
theorem theoriesMap_evalPoint : (theoriesMap g).hom ≫ liftedEvalPoint 3 E =
    liftSSet.map.{1} (PBordFrGamma.evalPoint 3 Z) ≫ coreMap g :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (funPostcomp_evalObj g _)).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ coreMap g) (framedTheoriesLiftIso_evalPoint 3 Z))))

/-- The rotations are connected. -/
theorem exists_edge_from_one_rotations (g : rotations _⦋0⦌) :
    ∃ e : rotations _⦋1⦌, rotations.δ 1 e = oneApp rotations _ ∧ rotations.δ 0 e = g := by
  obtain ⟨e, h₁, h₀⟩ := FusionFieldTheory.exists_edge_from_one_rotationGroup 3 g.down
  exact ⟨ULift.up e, congrArg ULift.up h₁, congrArg ULift.up h₀⟩

/-- The lift of an equivalence onto path components is one. -/
theorem isWeakEquivalence_toMetComponents_lift {X Y : SSet.{0}} {f : X ⟶ Y}
    (h : IsWeakEquivalence (toMetComponents f)) :
    IsWeakEquivalence (toMetComponents (liftSSet.map.{1} f)) := by
  have e : liftSSet.map.{1} (toMetComponents f) ≫ liftSSet.map.{1} (componentsSubcomplex Y _).ι =
      liftSSet.map.{1} f :=
    ((SSet.uliftFunctor.{1, 0}).map_comp _ _).symm.trans
      (congrArg (SSet.uliftFunctor.{1, 0}).map (toMetComponents_ι f))
  rw [← e]
  exact isWeakEquivalence_toMetComponents
    (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map h)
    (IsComponentwiseMono.uliftFunctor_map (isComponentwiseMono_componentsSubcomplex _))

end Supplements

end
