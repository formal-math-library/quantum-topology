/-
BF theory of a unimodular Lie algebra solves the modified master equation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Assembly
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Regular
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.BoundaryFaceSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.InteriorFaceSum
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular

/-!
# BF theory solves the modified master equation

For every gauge fixing of a polarised manifold and every coordinates on the residual fields, the
boundary faces of BF theory of a unimodular Lie algebra are smooth and its state solves the
modified quantum master equation.  This is an example for the notions of that equation.

## Main results

* `QuantisationTheory.BVBFV.boundaryFacesAreSmooth_and_satisfiesModifiedQME_bf`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The state of BF theory of a unimodular Lie algebra solves the modified master equation, with
smooth boundary faces. -/
theorem boundaryFacesAreSmooth_and_satisfiesModifiedQME_bf (c : ResidualBases gf)
    (b : Module.Basis ι ℝ 𝔤) (htr : ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) :
    BoundaryFacesAreSmooth (Interaction.bf n P.M b) c.gaugeData P.boundaryOrientation ∧
      SatisfiesModifiedQME (Interaction.bf n P.M b) c.gaugeData P.boundaryOrientation
        (feynmanState (Interaction.bf n P.M b) c.gaugeData P.orientation P.boundaryOrientation) :=
  have hG := isStokesGaugeData_gaugeData c
  ⟨boundaryFacesAreSmooth_gaugeData P _ gf c,
    satisfiesModifiedQME_of_faceSums hG (isUnimodular_bf b htr)
      (fun _ a => extDeriv_residualFieldForm_gaugeData a)
      (fun _ _ _ _ hΓ hdeg =>
        configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg)
      (fun K l => boundaryFaceSum_eq hG (isBoundaryAdapted_gaugeData c) K l)
      fun K l => interiorFaceSum_eq_zero hG (satisfiesCME_bf b)
        (hiddenFacesVanish_bf_gaugeData c b) K l⟩

end QuantisationTheory.BVBFV
