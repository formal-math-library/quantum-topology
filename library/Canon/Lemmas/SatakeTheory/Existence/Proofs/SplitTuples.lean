import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.PositionFibres
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.Lifts
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SplitPositions

/-!
# Sheaves over tuples of colours

When the points of a left fibration lift backwards to single colours, the sheaves over a tuple of
colours are the families of sheaves over its colours.  Representations are such sheaves.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main definitions and results

* `SatakeTheory.HasSheafTuples`: the points lift backwards to single colours.
* `SatakeTheory.HasSheafTuples.splitsFibre`: the sheaves over a tuple.
* `SatakeTheory.hasSheafTuples_representations`: representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}

/-- The points of a left fibration lift backwards along operators to single colours of tuples, and
their sheaves are a coCartesian fibration: so these are families of sheaves over single colours. -/
structure HasSheafTuples (ω : V ⟶ nerve FactorisationOperation.{u + 1})
    (a : V ⟶ animatedAlgebras k) : Prop where
  leftFibrations : SSet.leftFibrations (lift ω a)
  liftsAlongParts : ∀ (S : FactorisationOperad.{u + 1}) b,
    LiftsAlongParts (π := FactorisationOperad.toFinPtd) (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (ComposableArrows.mk₁ (positionMap S b))
  isCoCartesianFibration : IsCoCartesianFibration (sheafFamily.proj ω a)

/-- **The sheaves over a tuple of colours** are by transport the families of those over its
colours. -/
theorem HasSheafTuples.splitsFibre {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
    {a : V ⟶ animatedAlgebras k} (h : HasSheafTuples ω a) (S : FactorisationOperad.{u + 1}) :
    SplitsFibre (sheafFamily.proj ω a) (positionMap S) :=
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  splitsFibre_family (π := FactorisationOperad.toFinPtd) Function.bijective_id
    (selectsPosition_positionMap S) (leftFibrations_dgLift h.leftFibrations) (h.liftsAlongParts S)
    hm.1 (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm)
    h.isCoCartesianFibration

/-- **Representations over a tuple of colours** are families of representations over its
colours. -/
theorem hasSheafTuples_representations (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    HasSheafTuples (representationPoints.toOperation X W)
      (representationPoints.toAlgebras X W) where
  leftFibrations := LanglandsSpectral.leftFibrations_representationPoints X W
  liftsAlongParts S b := liftsAlongParts_representationPoints X W _ fun a c h => by
    obtain rfl := eq_of_positionIndex h
    exact ⟨Function.bijective_id, fun _ _ h => h, fun h => h⟩
  isCoCartesianFibration := LanglandsSpectral.isCoCartesianFibration_representationFamily X W

end SatakeTheory

end
