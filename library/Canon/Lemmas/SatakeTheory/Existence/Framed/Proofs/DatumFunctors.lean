import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.DatumSheaves
import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap

/-!
# Functors of one label to sheaves with a datum on the chains

Pullback of sheaves from the local Hecke spaces to a space of chains with an extra datum keeps
universal arrows.  A functor of one label to the sheaves on the local Hecke spaces therefore gives
one to the sheaves on the chains with the datum.

## Main definitions and results

* `SatakeTheory.IsChainDatum.keepsAt_fromChains`: universal arrows are kept.
* `SatakeTheory.IsChainDatum.functor`: the functor.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.IsChainDatum

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {M : SSet.{u + 1}}
  {g : M ⟶ (automorphicPoints k H X).left} (hg : IsChainDatum g)
  (hH : HopfAlgebra.IsReductive k H)

include hg hH

/-- **Pullback from the local Hecke spaces keeps universal arrows.** -/
theorem keepsAt_fromChains {R T : FactorisationOperad.{u + 1}} (f : R ⟶ T)
    (x : HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X))) :
    KeepsAt (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) (indexFunctor (datumSheaves.proj g))
        (mapHomotopyCategory ((truncation 2).map (datumSheaves.fromChains g))) f x :=
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := (hg.isCoCartesianFibration hH).1
  have := quasicategory_of_innerFibration (datumSheaves.proj g)
  KeepsTransports.keepsAt (isCoCartesianFibration_localHeckeSheaves hH)
    (datumSheaves.fromChains_proj g) (fun _ _ he => hg.isCoCartesianEdge_fromChains hH he) x

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))

/-- **The pullback of a functor of one label** to the chains with a datum. -/
def functor : OneLabelFunctor C (indexFunctor (datumSheaves.proj g)) :=
  F.map (T := mapHomotopyCategory ((truncation 2).map (datumSheaves.fromChains g)))
    ((mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg _ (datumSheaves.fromChains_proj g)))
    (fun _ _ => hg.keepsAt_fromChains hH) (hasTuples_localHeckeSheaves hH) (hg.hasTuples hH)

end SatakeTheory.IsChainDatum

end
