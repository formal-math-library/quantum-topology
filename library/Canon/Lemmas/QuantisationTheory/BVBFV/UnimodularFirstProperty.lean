/-
The master equation part of the main theorem for BF theory of a unimodular Lie algebra.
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
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundarySquareZero
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# BF theory of a unimodular Lie algebra: square zero and master equation

For every gauge fixing of BF theory the hidden faces vanish, so that the first property of the
main theorem holds without a hypothesis: the integrals converge, the boundary operator squares to
zero and the state, times any invertible constant, solves the modified quantum master equation.
These are instances for tests of the notions of that theorem, which may not import proofs.

## Main results

* `QuantisationTheory.BVBFV.UnimodularFirstProperty.hiddenFacesVanish`: no hidden faces.
* `QuantisationTheory.BVBFV.UnimodularFirstProperty.boundaryOperator_sq`: `Ω ∘ Ω = 0`.
* `QuantisationTheory.BVBFV.UnimodularFirstProperty.satisfiesModifiedQME_smul`: the master equation
  of the state with a constant factor.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.UnimodularFirstProperty

variable {n : ℕ} {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf) (b : Module.Basis ι ℝ 𝔤)

/-- **The hidden faces of BF theory vanish** for every gauge fixing, so admissibility is no
restriction. -/
theorem hiddenFacesVanish [DecidableEq ι] :
    HiddenFacesVanish (Interaction.bf n P.M b) c.gaugeData :=
  hiddenFacesVanish_bf_gaugeData c b

/-- The integrals of the state and of the boundary faces of BF theory exist. -/
theorem converges :
    FeynmanStateConverges (Interaction.bf n P.M b) c.gaugeData P.orientation
        P.boundaryOrientation ∧
      BoundaryFacesAreSmooth (Interaction.bf n P.M b) c.gaugeData P.boundaryOrientation :=
  ⟨feynmanStateConverges_gaugeData P _ gf c, boundaryFacesAreSmooth_gaugeData P _ gf c⟩

variable [DecidableEq ι] (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0)
include htr

/-- **The boundary operator squares to zero** on functionals symmetric in their letters. -/
theorem boundaryOperator_sq (hn : n ≠ 0)
    {F : List ((c.gaugeData.boundaryData gf.propagator).variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((c.gaugeData.boundaryData gf.propagator).variables ι) StateRing)
    (hw : IsWordSymmetric (c.gaugeData.boundaryData gf.propagator) F) :
    boundaryOperator (Interaction.bf n P.M b) (c.gaugeData.boundaryData gf.propagator)
        P.boundaryOrientation
      (boundaryOperator (Interaction.bf n P.M b) (c.gaugeData.boundaryData gf.propagator)
        P.boundaryOrientation F) = 0 :=
  FieldTheoryResults.BVBFV.boundaryOperator_boundaryOperator_eq_zero c hn (satisfiesCME_bf b)
    (isUnimodular_bf b htr) (hiddenFacesVanish c b) hF hw

/-- **The master equation holds for the state with any invertible constant factor**, such as its
torsion. -/
theorem satisfiesModifiedQME_smul {κ : StateRing} (hκ : IsUnit κ) :
    SatisfiesModifiedQME (Interaction.bf n P.M b) c.gaugeData P.boundaryOrientation
      (κ • feynmanState (Interaction.bf n P.M b) c.gaugeData P.orientation
        P.boundaryOrientation) := by
  have hG := isStokesGaugeData_gaugeData c
  exact (StateScaling.satisfiesModifiedQME_smul_iff hκ _).2
    (satisfiesModifiedQME_of_faceSums hG (isUnimodular_bf b htr)
      (fun l a => extDeriv_residualFieldForm_gaugeData a)
      (fun K l τ Γ hΓ hdeg =>
        configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg)
      (fun K l => boundaryFaceSum_eq hG (isBoundaryAdapted_gaugeData c) K l)
      fun K l => interiorFaceSum_eq_zero hG (satisfiesCME_bf b) (hiddenFacesVanish c b) K l)

end QuantisationTheory.BVBFV.UnimodularFirstProperty
