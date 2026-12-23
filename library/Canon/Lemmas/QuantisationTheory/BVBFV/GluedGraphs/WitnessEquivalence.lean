/-
A witness of the glued average and the state of a gauge fixing.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.UpToConstant
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.ComplexMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.SmoothChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CombinedKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CombinedLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CombinedPrimitives
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.MasterOperator

/-!
# From forms with a width to the state of a gauge fixing

Let constant series make the states of forms on the complex of a space of residual fields tend, and
let the forms of cycles have the classes of those of the space.  Along a reduction to the
cohomological fields the combinations of these forms are forms on the complex of the reduced space,
with representatives that differ from its own by primitives.  So the state of the limiting
combinations differs from a constant series times the state of the reduced space, which is that of a
gauge fixing, by a value of the operator of the master equation.  The constant depends on the given
constant series only.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_sub_reducedSpace`
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical
open Manifold FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

section Witness

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {gf : GaugeFixing P} {c : ResidualBases gf}
  {ι : Type} [Fintype ι]
  {V : Interaction (m + 1) P.M ι}

/-- **The state of limiting combinations is, up to a constant series and an exact term, the state
of the reduced space.** -/
theorem exists_primitive_sub_reducedSpace {U : ResidualSpace P}
    {M : Bool → (ResidualSpace.ofBases c).Res → U.Res → ℝ} {K : U.Res → U.Res → ℝ}
    (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
    (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ (ν : P.PairForm (m + 1)) χ₁ χ₂,
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν →
        HiddenFacesVanish V ((reducedSpace hM hK).gaugeData.withForms
          ((reducedSpace hM hK).propagator + ν) χ₁ χ₂))
    {α : Type*} {f : Filter α} [f.NeBot]
    (chiA : α → ∀ r, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ)
    (chiB : α → ∀ r, (x : P.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - U.deg r)]→L[ℝ] ℝ)
    (etaA : α → P.PairForm (m + 1))
    (hforms : ∀ a, IsComplexForms U (etaA a) (chiA a) (chiB a))
    (hcls : ∀ a, HasClassesOf U (chiA a) (chiB a))
    {Λ : (α → ℂ) →ₗ[ℂ] ℂ} (hΛ : IsLimitFunctional f Λ) (w₀ : ℕ → Finset ℤ) {d : α → StateRing}
    (hd : ∀ a k e, e ∉ w₀ k → seriesCoefficient k e (d a) = 0) {z : StateRing}
    (hz : IsFunctionalValue Λ d z) {d₀ C₀ : StateRing} (hd₀ : C₀ * d₀ = 1)
    {chi0 : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
    {chiDual0 : ∀ r, (x : P.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - U.deg r)]→L[ℝ] ℝ}
    {η μ : P.PairForm (m + 1)}
    {χ : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin ((ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ}
    {χ' : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ}
    (hμ : ∀ (p : P.M × P.M)
        (w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))),
      μ p w = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
        _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) w)
    (hχ : ∀ t x (v : Fin ((ResidualSpace.ofBases c).deg t) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ t x (v : Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t) →
        EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ' t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0)
    (hconv₀ : FeynmanStateConverges V (U.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation)
    (hlim : ∀ l k e, Tendsto (fun a => seriesCoefficient k e (d a *
        feynmanState V (U.gaugeData.withForms (etaA a) (chiA a) (chiB a)) P.orientation
          P.boundaryOrientation l)) f
      (𝓝 (seriesCoefficient k e (d₀ * feynmanState V (U.gaugeData.withForms η chi0 chiDual0)
        P.orientation P.boundaryOrientation l)))) :
    ∃ ξ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing,
      IsWordSymmetric (ResidualSpace.ofBases c).gaugeData ξ ∧ HasDegree (-1) ξ ∧
      ∀ l : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point,
        masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
            P.boundaryOrientation ξ l =
          feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (η + μ) χ χ') P.orientation
              P.boundaryOrientation l -
            C₀ * z * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
              P.boundaryOrientation l := by
  have hn : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hzero : ∀ r s, (ResidualSpace.ofBases c).differential r s = 0 := fun _ _ => rfl
  choose μA chiC chiD hμA hC' hD' hcomb using fun a => (hforms a).exists_combined hM hK
  choose pa pb hpa hpb using fun a =>
    (hcls a).exists_primitives_reduced hM hK hzero (hcomb a) (hC' a) (hD' a)
  choose ζ hζ using fun a =>
    (hcomb a).exists_primitive_sub_state (V := V) (hpa a) (hpb a) hcme hV hhidden
  have hR : ∀ (ξ : List ((reducedSpace hM hK).gaugeData.variables ι).Point → StateRing),
      ξ ∈ formalFunctionals ((reducedSpace hM hK).gaugeData.variables ι) StateRing → ∀ l,
        derivation (residualDifferential (reducedSpace hM hK) ι) ξ l = 0 := fun ξ hξ l =>
    congrFun (MasterEquationFree.derivation_eq_zero_of_apply _
      (apply_residualDifferential_eq_zero (reducedSpace hM hK) hzero) hξ) l
  have hRfin : ∀ l, IsFiniteLinear fun F : List
      ((reducedSpace hM hK).gaugeData.variables ι).Point → StateRing =>
      constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
        derivation (residualDifferential (reducedSpace hM hK) ι) F l := fun l =>
    (isFiniteLinear_derivation _ l).constMul _
  have hT := tendsto_combined hV hM hK chiA chiB etaA μA d d₀ chiC chiD hμA hC' hD'
    (fun a => (hforms a).isStokesGaugeData.feynmanStateConverges V) hμ hχ hχ' hconv₀ hlim
  obtain ⟨ξ, h₁, h₂, h₃, h₅⟩ := exists_primitive_sub_smul_of_tendsto V
    (reducedSpace hM hK).gaugeData P.boundaryOrientation hn hRfin
    (fun b F l => by rw [derivation_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (changeWindow (reducedSpace hM hK) V) w₀ hΛ
    (fun a => ⟨(hζ a).1, (hζ a).2.1, (hζ a).2.2.1, (hζ a).2.2.2.1⟩) hd hz
    (fun a l => (hζ a).2.2.2.2 l) hT
  obtain ⟨g₁, g₂, g₃⟩ := primitive_const_smul (reducedSpace hM hK).gaugeData h₁ h₂ h₃ C₀
  refine ⟨C₀ • ξ, g₁, g₂, g₃, fun l => ?_⟩
  have hfin : ∀ l, masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
      P.boundaryOrientation ξ l =
        masterOperator V (reducedSpace hM hK).gaugeData P.boundaryOrientation ξ l +
          constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
            derivation (residualDifferential (reducedSpace hM hK) ι) ξ l := fun l => by
    rw [hR ξ h₁ l, mul_zero, add_zero, masterOperator_reducedSpace hM hK ξ,
      masterOperator_reducedCoordinates hM hK ξ]
  rw [StateScaling.masterOperator_smul, Pi.smul_apply, smul_eq_mul, hfin, h₅, mul_sub, ← mul_assoc,
    hd₀, one_mul, mul_assoc]

end Witness

end QuantisationTheory.BVBFV

end
