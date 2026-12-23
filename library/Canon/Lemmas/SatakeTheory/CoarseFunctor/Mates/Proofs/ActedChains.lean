import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepOperations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepTransport

/-!
# Chains of a colour that acts on the module without labels, with further labels

Let one Hecke colour act on the module without labels, and let the module get further labels.  The
chains with roots over this operation are those over the action of the colour at some labels of the
module.  They are also the chains over the Hecke map with a tuple of points at all labels.

## Main definitions

* `SatakeTheory.CoarseFunctor.actedPair`: the chain over the Hecke map and the tuple.

## Main results

* `SatakeTheory.CoarseFunctor.isPointEquivalence_toColourAction`
* `SatakeTheory.CoarseFunctor.isPointEquivalence_actedPair`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel LanglandsTheory.BunPicard
open LanglandsStatement.HeckeActionOperad (heckeMap)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H)))

/-- Chains by which one colour acts are modifications with roots and a tuple of points. -/
theorem isPointEquivalence_chainRoots {ρ : ModuleOperation.{u + 1}} {ι : Type u} [Fintype ι]
    {l : ι → Fin ρ.tgt.size} (h : IsStep l) : IsPointEquivalence (chainRoots L h) :=
  have := full_chainRoots L h
  have := faithful_chainRoots L h
  .of_full_faithful (reachesPoints_chainRoots L h)

variable (n : ℕ) {s : ℕ} (e : Fin (n + 1) → Fin s)

/-- **A chain over the Hecke map is a modification with roots.** -/
theorem isPointEquivalence_chainEnds : IsPointEquivalence (chainEnds L (isStep_heckeMap.{u} n)) :=
  (isPointEquivalence_chainRoots L (isStep_heckeMap.{u} n)).comp
    (IsPointEquivalence.fiberProductFst (rootedModificationPoints L) (F := stepTuple X
      (ρ := mapOperation.{u + 1} (heckeMap n)) fun i : ULift.{u} (Fin (n + 1)) => i.down)
        ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩)

/-- The ends of a chain are those of its transport to the action of the colour. -/
abbrev colourEnds : chainEnds L (isStep_actedModule n e) ⟶
    (rootedCurveTransport L (toColourAction n e)).comp (chainEnds L (isStep_colourAction e)) :=
  chainEndsTransport L (isStep_colourAction e) (isStep_actedModule n e)
    (start_eq_lift (toColourAction n e) fun _ => rfl)
    (finish_eq_lift (toColourAction n e) fun _ => rfl) fun _ => rfl

/-- The ends of a chain are those of its transport to the Hecke map. -/
abbrev heckeEnds : chainEnds L (isStep_actedModule n e) ⟶
    (rootedCurveTransport L (toHeckeMap n e)).comp (chainEnds L (isStep_heckeMap n)) :=
  chainEndsTransport L (isStep_heckeMap n) (isStep_actedModule n e)
    (start_eq_lift (toHeckeMap n e) fun _ => rfl)
    (finish_eq_lift (toHeckeMap n e) fun _ => rfl) fun _ => rfl

/-- A chain and its transport to the action of the colour have the same ends and tuple. -/
def colourRoots : chainRoots L (isStep_actedModule n e) ⟶
    (rootedCurveTransport L (toColourAction n e)).comp (chainRoots L (isStep_colourAction e)) :=
  pairLiftMap (θ' := chainEndsPoints L (isStep_actedModule n e))
    (rootedCurveTransport L (toColourAction n e)) (colourEnds L n e)
    (tupleTransport L (toColourAction n e)) fun _ =>
      (Category.comp_id _).trans (Eq.trans (CategoryOfElements.ext _ _ _ rfl)
        (Category.id_comp _).symm)

/-- **The chains are those over the action of the colour.** -/
theorem isPointEquivalence_toColourAction :
    IsPointEquivalence (rootedCurveTransport L (toColourAction n e)) :=
  .of_comp_hom (isPointEquivalence_chainRoots L (isStep_colourAction e))
    (isPointEquivalence_chainRoots L (isStep_actedModule n e))
    (invTransformation (colourRoots L n e))

/-- The points of the Hecke map at the labels of the colour are those of the tuple there. -/
def actedPoints : (rootedCurveTransport L (toHeckeMap n e)).comp
      ((chainEnds L (isStep_heckeMap n)).comp (rootedModificationPoints L)) ⟶
    ((forgetCurveRoots L (actedModule n e)).comp (tupleFunctor X (hopfGroup k H) _)).comp
      (stepTuple X (actionLabels.{u} e)) :=
  BasedCategory.whiskerRight (invTransformation (heckeEnds L n e)) (rootedModificationPoints L) ≫
    chainEndsPoints L (isStep_actedModule n e)

/-- **The chain over the Hecke map and the tuple of points** of a chain. -/
def actedPair : (rootedCurveFibre L (actedModule n e)).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.fiberProduct
      ((chainEnds L (isStep_heckeMap n)).comp (rootedModificationPoints L))
      (stepTuple X (actionLabels.{u} e))).toBasedCategory :=
  pairLift (rootedCurveTransport L (toHeckeMap n e))
    ((forgetCurveRoots L (actedModule n e)).comp (tupleFunctor X (hopfGroup k H) _))
    (actedPoints L n e)

/-- The modification with roots of a chain is that over the Hecke map. -/
def actedRoots : chainRoots L (isStep_actedModule n e) ⟶ (actedPair L n e).comp
    (fiberProductMapFst (chainEnds L (isStep_heckeMap n)) (rootedModificationPoints L)
      (stepTuple X (actionLabels.{u} e))) :=
  pairLiftMapFst (heckeEnds L n e) (chainEndsPoints L (isStep_actedModule n e))

/-- **A chain is one over the Hecke map with a tuple of points.** -/
theorem isPointEquivalence_actedPair : IsPointEquivalence (actedPair L n e) :=
  .of_comp_hom ((isPointEquivalence_chainEnds L n).fiberProductMapFst
    (rootedModificationPoints L) (stepTuple X (actionLabels e)))
    (isPointEquivalence_chainRoots L (isStep_actedModule n e))
    (invTransformation (actedRoots L n e))

end SatakeTheory.CoarseFunctor

end
