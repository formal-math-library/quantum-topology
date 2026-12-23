/-
The complex of a reduced space, and the values of the states of the two models.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SymmetricPropagator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Primitives
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Equivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Proofs.ModelClauses
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Models
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricSum
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates

/-!
# Reduced spaces in the two models

A reduced space has the complex and the classes of the smaller space.  Symmetry up to smooth forms
is kept by adding a smooth form, and the values at one of the states of the two models are states.

## Main results

* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_add`
* `QuantisationTheory.BVBFV.isSameComplex_reducedSpace`
* `QuantisationTheory.BVBFV.mem_stateSpace_of_isValueAtOne`
-/

open scoped Manifold ContDiff Classical
open Manifold BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **The boundary operator does not see the representatives.** -/
theorem boundaryOperator_withForms_eq {ι : Type} [Fintype ι] {V : Interaction n P.M ι}
    {G : GaugeData n P.M P.N} (η : P.PairForm n) (χ χ') (oN : Manifold.Orientation (𝓡 n) P.N)
    (F : List (G.variables ι).Point → StateRing) :
    boundaryOperator V (G.withForms η χ χ') oN F = boundaryOperator V { G with eta := η } oN F :=
  funext fun l => add_left_cancel (congrFun (masterOperator_withForms_eq η χ χ' oN F) l)

variable {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}
  (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)

/-- **The reduced space has the complex and the classes of the smaller space.** -/
theorem isSameComplex_reducedSpace :
    IsSameComplex (reducedSpace hM hK) W' (Equiv.refl _) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun q a β' β ha hval =>
    hM.2.2.2.2.1 q a β' β ha fun x w =>
      ⟨(hval x w).1, (hval x w).2.trans (sum_wedgeValue_formA hM a x w)⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

/-- The value at one of the state is a state. -/
theorem mem_stateSpace_of_isValueAtOne (h : IsBFOrSplitChernSimons V S Z)
    (hW : HiddenFacesVanish (V P) W.gaugeData)
    {f : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hf : IsValueAtOne (W.state (V P)) f) :
    f ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation := by
  obtain ⟨ψ, κ, g, hκ, -, -⟩ := exists_isNormalisedState_model W h (P := P)
  have hne : κ ≠ 0 := by
    obtain ⟨gf, c, M', Ψ₀, κ₀, -, -, k, b, t, -, ht, e⟩ := id hκ
    refine left_ne_zero_of_mul (b := κ₀) ?_
    rw [e]
    refine HahnSeries.single_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ?_ ?_)
      (Complex.ofReal_ne_zero.2 ht.pos.ne')))
    · exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity)))
    · exact Complex.cpow_ne_zero_iff.2 (Or.inl (by simp))
  have hmem := Submodule.smul_mem _ κ⁻¹
    (isClosedState_of_isNormalisedState W h hW ⟨κ, f, hκ, hf, rfl⟩).1
  rwa [inv_smul_smul₀ hne] at hmem

end QuantisationTheory.BVBFV
