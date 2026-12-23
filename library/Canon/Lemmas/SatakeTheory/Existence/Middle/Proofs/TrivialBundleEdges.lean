import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantBundles
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleEdges
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleFamily
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.SectionEdges

/-!
# Trivial bundles and coCartesian edges

For a connected reductive group on a smooth projective curve pullback of sheaves from the middle
spaces of kernels to the local Hecke spaces, along the bundles given by one point, carries
coCartesian edges to coCartesian edges over every operator.

## Main results

* `SatakeTheory.isCoCartesianEdge_toChains`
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
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} (π : Prestack.point k ⟶ W)

include hH in
/-- **Pullback along the bundles given by one point keeps coCartesian edges**, over all
operators. -/
theorem isCoCartesianEdge_toChains {e : (middleSheaves k H (spectralSpace X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (middleSheaves.proj k H (spectralSpace X W)) e) :
    IsCoCartesianEdge
      (sheafFamily.proj (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      ((middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)).app _ e) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hW := leftFibrations_localPoints hL
  have hM := leftFibrations_middleSpace W hL
  have : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) :=
    innerFibration_correspondenceFamily (leftFibrations_dgLift hW)
  refine DisjointAction.isCoCartesianEdge_app (isCoCartesianFibration_middleSheaves hH W)
    (middleSheaves.toChains_proj k H _) (fun e he => ?_) he
  exact fillsHornsOverEdge_of_isUniversalEdge (leftFibrations_dgLift hW)
    (isUniversalEdge_section rfl rfl hW hM (leftFibrations_toChains k H X W)
      (middleSpace.ofSection_toChains k H _) (middleSpace.ofSection_toChains_assoc k H _ _)
      (middleSpace.ofSection_toChains_assoc k H _ _) (pullback.lift_fst _ _ _) _
      (pullback.lift_snd _ _ _)
      (hasAdjointablePush_of_reductive hH e.1)
      (fun c => isConstantSectionOver_middleSpace π (keepsOutput_pushHom e.1 c) H)
      (isUniversalEdge_of_isCoCartesianEdge (leftFibrations_dgLift hM)
        (hasUniversalPushes_middleSheaves hH W e.1) he))

end SatakeTheory

end
