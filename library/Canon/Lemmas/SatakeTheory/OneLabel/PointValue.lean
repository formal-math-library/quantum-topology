import Canon.Lemmas.LanglandsSpectral.HK.Family.TupleArrows
import Canon.Lemmas.SatakeTheory.OneLabel.Incidence
import Canon.Lemmas.SatakeTheory.OneLabel.MarkedTriple

/-!
# Maps from the neighbourhood of one point are their values

A point over a tuple with one point of the spaces on which representations live, a map to `W` out
of the de Rham neighbourhood of the point, is determined up to contractible choice by its value
at the point: evaluation is a weak equivalence on fibres.

## Main results

* `SatakeTheory.OneLabel.isWeakEquivalence_evalFibre_incidence`: evaluation at the point, for any
  left fibration over the tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement ClassicalLanglands

noncomputable section

namespace SatakeTheory.OneLabel

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- An arrow of tuples gives a morphism of their chains. -/
theorem nonempty_tupleHom {a b : (operationTuples X).left _⦋0⦌} (e : SSet.Edge a b) :
    Nonempty (tupleAt X a ⟶ tupleAt X b) :=
  ⟨nerve.homEquiv (e.map (LanglandsSpectral.tupleChains X))⟩

/-- The output of the tuple of an incidence is of Hecke kind. -/
theorem isHecke_tupleAt_incidence (y : (operationIncidence X).left _⦋0⦌) :
    (FactorisationOperation.colour
      (tupleAt X ((operationIncidence X).hom.app _ y)).1.1).isHecke = true := by
  have e := congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
    (LanglandsSpectral.incidencePairs_tuple X) (op ⦋0⦌)) y)
  exact (congrArg (fun c : (operationTupleFunctor X).Elements =>
    (FactorisationOperation.colour c.1.1).isHecke) e).symm.trans (nerveEquiv ((pullback.snd (reducedChains (k := k)) (nerveMap
    ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app _ y)).2.1

/-- **Evaluation at the point is a weak equivalence** from the maps to `W` out of the neighbourhood
of a tuple with one point. -/
theorem isWeakEquivalence_evalFibre_incidence [IsSeparated X.hom]
    {W : Over (operationTuples X).left} (hW : SSet.leftFibrations W.hom)
    {s : (operationTuples X).left _⦋0⦌} (hs : HasOnePoint X (tupleAt X s))
    {z : (operationIncidence X).left _⦋0⦌} (hz : (operationIncidence X).hom.app _ z = s) :
    HigherCat.IsWeakEquivalence (evalFibre (W := W) hz) := by
  refine isWeakEquivalence_evalFibre hz hW
    (leftAnodyne_markedTriple hz {m | HasOnePoint X (tupleAt X m)} hs ?_
      (fun t ht => exists_incidence t ht) (fun f g h ht => incidence_ext h ht))
  rintro a b e ha ⟨y, rfl⟩
  exact HasOnePoint.of_hom ha (nonempty_tupleHom e).some (isHecke_tupleAt_incidence y)

end SatakeTheory.OneLabel

end
