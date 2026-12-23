import Canon.Lemmas.SatakeTheory.Existence.Representations.OneLabelChains
import Canon.Lemmas.SatakeTheory.Existence.Representations.ValueFunctor

/-!
# Representations as sheaves over one label

A symmetric monoidal functor from complexes of representations to the sheaves on `W` gives a
commutative monoidal functor from representations to the sheaves over one label on the spaces of
tuples with a point of `W` for each class of labels.

## Main definitions and results

* `SatakeTheory.spectralFunctor`: the monoidal functor.
* `SatakeTheory.isExchanged_spectralFunctor`: it is commutative.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Bialgebra k H]
  (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hpart : HasPartitionExtensions (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (Prestack.qcohProj W))
  {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)
  (hW : leftFibrations (lift (pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W)
    (pullback.snd (spectralSpace.toAlgebras X W) _)))
  (hO : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W)
    (pullback.snd (spectralSpace.toAlgebras X W) _))

/-- The sheaves over chains of steps with one label that a tuple of sheaves on `W` gives. -/
@[reducible] def spectralValues : chainObjects
      (pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W)
      (dgPart (spectralSpace.toAlgebras X W) (oneClassPoints X W)) (Prestack.qcohProj W) ⟶
    sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) :=
  valueSheaves (oneClassValue_proj X W) hp hq

variable [Quasicategory
    (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))]
  (ht : HasTuples (indexFunctor
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))))

/-- **The monoidal functor from representations** to the sheaves over one label. -/
def spectralFunctor : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))) :=
  valueFunctor (oneClassValue_proj X W) hp hpart hq (fun h => mem_chainsInto_of_oneLabel h) hg hW hO
    ht

/-- **The functor is commutative.** -/
theorem isExchanged_spectralFunctor :
    (spectralFunctor X hp hpart hq hg hW hO ht).IsExchanged :=
  isExchanged_valueFunctor (oneClassValue_proj X W) hp hpart hq
    (fun h => mem_chainsInto_of_oneLabel h) hg hW hO ht (reverseSpectral_toOperation X W)
    (reverseSpectral_toAlgebras X W) (reverseSpectral_comp_self X W)
    (fun {m} _ h => reverseSpectral_app_eq (n := m.unop.len) h) (range_reverseSpectral_le X W)
    (reverseSpectral_oneClassValue X W)

end SatakeTheory
