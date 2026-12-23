/-
A shift of the propagator by a form approximated by exact products is exact.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeExact

/-!
# Shifts by limits of differentials of products

If a closed smooth form `μ` meeting the boundary conditions of a propagator is, up to combinations
of fixed smooth forms with small coefficients, the differential of sums of products of forms
vanishing on the parts of the boundary, then the states of `η + μ` and `η` differ by
`(ħ² Δ + Ω) ζ + (-1)^d i ħ D ζ`, with `D` the derivation of the residual differential and `ζ` a
formal functional of degree `-1`, symmetric in the letters, with powers of `ħ` in one window.

## Main definitions

* `QuantisationTheory.BVBFV.lineShift`: the spaces along the segment.
* `QuantisationTheory.BVBFV.IsProductLimit`: the forms approximated in this way.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_lineShift`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A form that is, up to combinations of fixed smooth forms with arbitrarily small continuous
coefficients, the differential of a sum of products of smooth forms, the first factors vanishing
on `∂₁M` and the second on `∂₂M`. -/
def IsProductLimit (μ : P.PairForm n) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (θ : J → P.PairForm n), (∀ j, IsSmoothOnTwoPoints P (θ j)) ∧
    ∀ ε > (0 : ℝ), ∃ (S : Type) (_ : Fintype S) (pa pb : S → ℕ)
      (hpq : ∀ s, pa s + pb s + 1 = n)
      (a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ)
      (b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ)
      (c : J → P.M × P.M → ℝ),
      (∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (a s)) ∧
      (∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (b s)) ∧
      (∀ s, ∀ y ∈ P.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a s) y = 0) ∧
      (∀ s, ∀ y ∈ P.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b s) y = 0) ∧
      (∀ j, Continuous (c j)) ∧ (∀ j p, |c j p| ≤ ε) ∧
      ∀ p, pairDifferential hpq a b p = μ p + ∑ j, c j p • θ j p

variable (W : ResidualSpace P) {μ : P.PairForm n}
  (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
  (hclosed : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ = 0)
  (hA : ∀ z ∈ P.aPart, ∀ y : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
    μ (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
  (hB : ∀ z ∈ P.bPart, ∀ x : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
    μ (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0)

/-- The space with `t · μ` added to the propagator. -/
@[reducible]
def lineShift (t : ℝ) : ResidualSpace P :=
  shiftPropagator W (t • μ) (hμ.const_smul t)
    (by rw [Manifold.extDeriv_smul, hclosed, smul_zero])
    (fun z hz y u w => (congrArg (t • ·) (hA z hz y u w)).trans (smul_zero t))
    (fun z hz x u w => (congrArg (t • ·) (hB z hz x u w)).trans (smul_zero t))

variable {ι : Type} [Fintype ι] {V : Interaction n P.M ι}

/-- The spaces of the segment have one master operator. -/
theorem masterOperator_lineShift (t : ℝ) (F : List (W.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (lineShift W hμ hclosed hA hB t).gaugeData P.boundaryOrientation F =
      masterOperator V W.gaugeData P.boundaryOrientation F := by
  have hsub : (lineShift W hμ hclosed hA hB t).propagator - W.propagator = t • μ :=
    add_sub_cancel_left _ _
  refine masterOperator_withEta_of_negligible (G := W.gaugeData) rfl W.smooth_propagator
    (lineShift W hμ hclosed hA hB t).smooth_propagator (fun y => ?_) P.boundaryOrientation F
  rw [hsub]
  exact isNegligibleAt_of_boundaryConditions (hμ.const_smul t)
    (fun z hz y u w => (congrArg (t • ·) (hA z hz y u w)).trans (smul_zero t))
    (fun z hz x u w => (congrArg (t • ·) (hB z hz x u w)).trans (smul_zero t)) y

omit [Fintype ι] in
/-- The spaces of the segment have one residual differential. -/
theorem residualDifferential_lineShift (t : ℝ) :
    residualDifferential (lineShift W hμ hclosed hA hB t) ι = residualDifferential W ι := by
  unfold residualDifferential
  congr 1
  funext i
  rcases i with ⟨_ | _, j, s⟩ | c <;> rfl

variable [DecidableEq ι] (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hlimit : IsProductLimit μ)
  (hhidden : ∀ t, HiddenFacesVanish V (lineShift W hμ hclosed hA hB t).gaugeData)

include hn hcme hV hlimit hhidden

/-- **A shift by a limit of differentials of products is exact.** -/
theorem exists_primitive_lineShift :
    ∃ ζ : List (W.gaugeData.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        HasWindow (edgeWindow V W.gaugeData) ζ ∧
        ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ζ l =
          feynmanState V (lineShift W hμ hclosed hA hB 1).gaugeData P.orientation
              P.boundaryOrientation l -
            feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  obtain ⟨J, _, θ, hθ, happ⟩ := hlimit
  choose S hS pa pb hpq a b c ha hb ha0 hb0 hc hcb heq using fun N : ℕ =>
    happ ((N : ℝ) + 1)⁻¹ (by positivity)
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hvel : ∀ t, ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ l K e, seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ξ l) =
          (edgeVariation V (lineShift W hμ hclosed hA hB t).gaugeData μ K l).coeff e := fun t => by
    obtain ⟨ξ, h₁, h₂, h₃, h₄, h₅⟩ := exists_primitive_edgeVariation_of_tendsto (V := V)
      (lineShift W hμ hclosed hA hB t) hn (isSmoothOnTwoPoints_of_isSmoothForm hμ) hθ heq hc hcb
      hlim fun N => exists_primitive_edgeVariation_pair (lineShift W hμ hclosed hA hB t) (hpq N) hn
        hcme hV (hhidden t) (ha N) (hb N) (ha0 N) (hb0 N)
    rw [residualDifferential_lineShift] at h₅
    exact ⟨ξ, h₁, h₂, h₃, h₄, fun l K e => by
      rw [← masterOperator_lineShift W hμ hclosed hA hB t]; exact h₅ l K e⟩
  choose ξ h₁ h₂ h₃ h₄ h₅ using hvel
  obtain ⟨ζ, g₁, g₂, g₃, g₄, g₅⟩ := exists_primitive_of_hasDerivAt V W.gaugeData
    P.boundaryOrientation hn
    (R := fun l F => constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      derivation (residualDifferential W ι) F l)
    (fun l => (isFiniteLinear_derivation _ l).constMul _) (edgeWindow V W.gaugeData) (ξ := ξ)
    (y := fun t => feynmanState V (W.gaugeData.withForms (W.propagator + t • μ) W.gaugeData.chi
      W.gaugeData.chiDual) P.orientation P.boundaryOrientation)
    (fun t => ⟨h₁ t, h₂ t, h₃ t, h₄ t⟩) fun t l K e => by
      have hG : IsStokesGaugeData P (lineShift W hμ hclosed hA hB t).gaugeData :=
        isStokesGaugeData _
      have h := hasDerivAt_edgeVariation (V := V) rfl hG.smooth_eta hG.smooth_chi
        hG.smooth_chiDual (isSmoothOnTwoPoints_of_isSmoothForm hμ) K e l
      rw [← sub_self t] at h
      refine (h.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_) |>.congr_deriv
        (h₅ t l K e).symm
      refine congrArg (fun η : P.PairForm n => seriesCoefficient K e (feynmanState V
        (W.gaugeData.withForms η W.gaugeData.chi W.gaugeData.chiDual) P.orientation
        P.boundaryOrientation l)) ?_
      rw [add_assoc, ← add_smul, add_sub_cancel]
  refine ⟨ζ, g₁, g₂, g₃, g₄, fun l => (g₅ l).trans (congrArg₂ (· - ·) rfl ?_)⟩
  exact congrArg (fun η : P.PairForm n => feynmanState V (W.gaugeData.withForms η W.gaugeData.chi
    W.gaugeData.chiDual) P.orientation P.boundaryOrientation l) (by rw [zero_smul, add_zero])

end QuantisationTheory.BVBFV
