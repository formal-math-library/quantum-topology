import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ChainSquares
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ConstantSquares

/-!
# Sheaves on the middle spaces of kernels are a coCartesian fibration

For a connected reductive group on a smooth projective curve the sheaves on the middle spaces are
a coCartesian fibration over the operators on tuples of colours.

## Main results

* `SatakeTheory.isCoCartesianFibration_middleSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on the middle spaces of kernels are a coCartesian fibration** over the operators, for
a connected reductive group. -/
theorem isCoCartesianFibration_middleSheaves (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) :
    IsCoCartesianFibration (middleSheaves.proj k H (spectralSpace X W)) :=
  isCoCartesianFibration_of_isConstantOver rfl rfl _
    (leftFibrations_middleSpace W (leftFibrations_chains hH).1) (leftFibrations_toChains k H X W)
    _ _ (isPullback_localChains k H X)
    (fun f hf => isConstantOver_middleSpace W (keepsOutput_of_post_eq_id f hf))
    (hasAdjointablePush_of_reductive hH) colourSteps
    (fun _ _ f => multiplicativeClosure_colourSteps f)
    fun _ hσ d => hasChangedPosition_of_colourSteps hH hσ d

end SatakeTheory

end
