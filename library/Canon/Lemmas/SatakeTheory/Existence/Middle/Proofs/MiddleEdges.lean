import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.SatakeTheory.DisjointAction.TriangleCriterion
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalEdges

/-!
# CoCartesian edges on the middle spaces of kernels

For a connected reductive group on a smooth projective curve pullback of half-twisted crystals from
the local Hecke spaces to the middle spaces carries coCartesian edges to coCartesian edges.

## Main results

* `SatakeTheory.isCoCartesianEdge_fromChains`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k)

include hH in
/-- **Pullback of half-twisted crystals to the middle spaces keeps coCartesian edges.** -/
theorem isCoCartesianEdge_fromChains
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    {e : (automorphicFamily k H X : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (automorphicFamily.proj k H X) e) :
    IsCoCartesianEdge (middleSheaves.proj k H (spectralSpace X W))
      (((automorphicFamily k H X).ι ≫
        middleSheaves.fromChains k H (spectralSpace X W)).app _ e) := by
  have hM := leftFibrations_dgLift
    (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1)
  have : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    innerFibration_correspondenceFamily hM
  refine DisjointAction.isCoCartesianEdge_app hA ?_ (fun e he => ?_) he
  · rw [Category.assoc, middleSheaves.fromChains_proj]
  · exact fillsHornsOverEdge_of_isUniversalEdge hM (isUniversalEdge_fromChains hH W
      (isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive hH
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA e).1 he)))

end SatakeTheory

end
