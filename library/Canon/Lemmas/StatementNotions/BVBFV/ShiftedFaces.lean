/-
Hidden faces of shifted propagators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.ShiftedSpace
import Canon.Lemmas.StatementNotions.BVBFV.LocalFaces
import Canon.Lemmas.StatementNotions.BVBFV.OffDiagonalFaces

/-!
# Hidden faces of shifted propagators

Let the hidden faces of all localised changes `η + d (f θ)` of a propagator contribute zero.  Then
so do those of the propagators `η + t d θ`.

## Main results

* `StatementNotions.BVBFV.hiddenFacesVanish_of_boundaryData`
* `StatementNotions.BVBFV.hiddenFacesVanish_primitiveShift`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section BoundaryData

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]

/-- Hidden faces from those of boundary data with the same propagator off the diagonal. -/
theorem hiddenFacesVanish_of_boundaryData [DecidableEq ι] {V : Interaction n P.M ι}
    {G : GaugeData n P.M P.N} {η : P.PairForm n} (hη : ∀ x : P.M × P.M, x.1 ≠ x.2 → G.eta x = η x)
    (h : HiddenFacesVanish V (G.boundaryData η)) : HiddenFacesVanish V G :=
  (hiddenFacesVanish_boundaryData_iff _).1 (hiddenFacesVanish_congr_offDiagonal
    (G := G.boundaryData η) hη (fun r => r.elim) (fun r => r.elim) h)

end BoundaryData

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  (R : ResidualSpace P) {θ : P.PairForm m}

open Classical in
/-- The propagators along the segment `η + t dθ` have no hidden faces. -/
theorem hiddenFacesVanish_primitiveShift (hθ : IsSmoothOnTwoPoints P θ)
    (hparts : VanishesOnParts P univ θ) (hlocal : LocalFacesVanish (V P) R.gaugeData θ) (t : ℝ) :
    HiddenFacesVanish (V P) (primitiveShift R hθ hparts t).gaugeData := by
  obtain ⟨η, hη, hV⟩ := hlocal (fun _ => t) contMDiff_const
  refine hiddenFacesVanish_of_boundaryData (η := η) (fun x hx => ?_) hV
  exact (congrFun (congrArg (R.propagator + ·) (Manifold.extDeriv_smul t θ).symm) x).trans
    (hη x hx).symm

end StatementNotions.BVBFV

end
