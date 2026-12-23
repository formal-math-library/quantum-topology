/-
The states of the two models along an exact change of the propagator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Proofs.SpaceTransport
import Canon.Lemmas.StatementNotions.BVBFV.ClosedManifolds
import Canon.Lemmas.StatementNotions.BVBFV.ExactPrimitive
import Canon.Lemmas.StatementNotions.BVBFV.TimeConstant

/-!
# The series of the states along an exact change

Adding `dλ` to the propagator moves the state along a change of data, up to a series of constants
that starts with one and an exact term, if there are no hidden faces on the way and the faces with a
mark inside are multiples of the states.  On closed manifolds the constant is known by the clusters
without fields with `λ` on one edge.

## Main results

* `StatementNotions.BVBFV.exists_series_shift`: **the series of the two states.**
-/

open scoped Manifold ContDiff Classical Polynomial
open Manifold BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [hι : Fintype ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

/-- **The series of the two states**: up to a series of constants and an exact term, the state after
an exact change is a series whose value at one the state before changes into, and the constants
start with one.  On closed manifolds they are given by the closed clusters. -/
theorem exists_series_shift (h : IsBFOrSplitChernSimons V S C) (R : ResidualSpace P)
    {lam : P.PairForm m} (hlam : IsSmoothOnTwoPoints P lam) (hparts : VanishesOnParts P .univ lam)
    (hhidden : ∀ t : ℝ, HiddenFacesVanish (V P) (primitiveShift R hlam hparts t).gaugeData)
    (hinterior : ∀ (t : ℝ) (G : GaugeData (m + 1) P.M P.N), IsStokesGaugeData P G →
      G.aPart = P.aPart → G.eta = (primitiveShift R hlam hparts t).propagator → ∀ K l,
        markedInteriorSum (V P) G lam K l = PowerSeries.coeff K (closedClusterSeries (V P) G lam *
          feynmanState (V P) G P.orientation P.boundaryOrientation l)) :
    ∃ (Φ ζ : List (R.gaugeData.variables ι).Point → StateRing) (z : StateRing)
      (w z₀ : LaurentSeries ℂ),
      HasOrderBound 0 z ∧ Union.SumsTo z w ∧ z₀ ≠ 0 ∧
      w * z₀⁻¹ ∈ C ∩ {z | z.coeff 0 = 1} ∩ framingConstants ∧
      (IsEmpty P.N → IsTimeConstant (fun t => closedClusterSeries (V P)
        (primitiveShift R hlam hparts t).gaugeData lam) (w * z₀⁻¹)) ∧
      ζ ∈ formalFunctionals (R.gaugeData.variables ι) StateRing ∧ IsWordSymmetric R.gaugeData ζ ∧
      HasDegree (-1) ζ ∧ HasWeightBound variableWeight 1 Φ ∧
      (show List (R.gaugeData.variables ι).Point → StateRing from
        z • (primitiveShift R hlam hparts 1).state (V P)) - Φ =
          masterOperator (V P) (primitiveShift R hlam hparts 1).gaugeData P.boundaryOrientation ζ ∧
      ∀ f ∈ boundedOrderStates ι R.Res P.aPart R.deg P.boundaryOrientation,
        IsValueAtOne (R.state (V P)) f →
          ∃ f' ∈ boundedOrderStates ι R.Res P.aPart R.deg P.boundaryOrientation,
            (IsFormalImage (masterOperator (V P) R.gaugeData P.boundaryOrientation) f 0 →
              IsStateChange (V P) R R.propagator (primitiveShift R hlam hparts 1).propagator f f') ∧
            IsValueAtOne Φ (z₀ • f') := by
  obtain ⟨R', e, D, rfl⟩ := exists_exactPrimitive_eq R hlam hparts
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hU := isUnimodular_of_isBFOrSplitChernSimons h P
  obtain ⟨Z, M', z₀, hlow, hmem, hdeg, hval, hMc, hMr, hneg, hone, hvac, hbound, hflow⟩ :=
    exists_shiftTransport (V := V P) R h3 hlam hparts hcme hU
      (hasBoundedWords_of_isBFOrSplitChernSimons h P) hhidden
      (fun t T _ d inA hd β hβ _ =>
        ⟨closedClusterSeries (V P) (withTests (D.exactSpace t) inA hd β) D.exactPrimitive,
          hinterior t _ (isStokesGaugeData_withTests _ (inA := inA) (hp := hd) hβ) rfl rfl⟩)
  have hstate : IsSymmetricFunctional (G := R.gaugeData) (R.state (V P)) :=
    ⟨mul_mem (exp_mem (residualAction_mem R))
        (feynmanState_mem_formalFunctionals R.deg_le (feynmanStateConverges R (V P))),
      isWordSymmetric_mul_exp R (isWordSymmetric_feynmanState (V P) R.gaugeData R.deg_le
        P.orientation P.boundaryOrientation)⟩
  have hweight := hasWeightBound_state (V P) h3 R
  obtain ⟨k, z, hk, hz₁, ⟨E, hE, hE₀, hE₁⟩, ζ, hζ, hζs, hζd, hseg⟩ :=
    D.exists_primitive_exactSegment hcme hU hhidden
      (fun r => hinterior r _ (isStokesGaugeData _) rfl rfl) hlow hmem hdeg
      (fun r x hx _ N i hi l => by
        rw [hval r x hx l i N hi]
        exact congrArg _ (collapseField_liftKernel_with_eta R.gaugeData _ _ x l).symm) hMc hMr
  -- the constants
  obtain ⟨hz, w, hzw, hw, hC⟩ := exists_mem_constants_sumsTo h (G := R.gaugeData)
    (η := fun t => (primitiveShift R hlam hparts t).propagator)
    (fun t => isStokesGaugeData (primitiveShift R hlam hparts t)) hlam hk hE hE₀ hE₁
  have hz₀ : z₀ ∈ framingConstants := ⟨hneg, Or.inl hone⟩
  have hw₁ : w.coeff 0 = 1 := by
    obtain ⟨w', -, hw', hzw'⟩ := exists_framing_value hz hz₁
    rw [(hzw 0).2, ← hw', (hzw' 0).2]
  have hwz : w * z₀⁻¹ ∈ C := by
    cases h with
    | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
      rw [hvac fun t k => markedVacuum_bf b _ _ _ k]
      exact hC 1 one_mem_framingConstants fun _ => rfl
    | splitChernSimons => exact mul_mem_framingConstants hw (inv_mem_framingConstants hz₀)
  refine ⟨_, ζ, z, w, z₀, hz, hzw, (ne_zero_and_order_eq_zero hz₀).1,
    ⟨⟨hwz, ?_⟩, mul_mem_framingConstants hw (inv_mem_framingConstants hz₀)⟩, fun _ => ?_, hζ, hζs,
    hζd, hbound hstate hweight, hseg, fun f hf hfR => (hflow f hf).imp fun f' hf' =>
      ⟨hf'.1, hf'.2.1, hf'.2.2 hstate hweight hfR⟩⟩
  on_goal 2 =>
    rw [hvac fun t k => markedVacuum_eq_zero_of_isEmpty _ k, inv_one, mul_one]
    exact ⟨k, E, fun t => (hk t).trans (congrArg (closedClusterSeries (V P) · D.exactPrimitive)
      (rfl : (D.exactSpace t).gaugeData = _)), hE, hE₀, hE₁.symm ▸ hzw⟩
  have hinv := coeff_zero_mul hz₀.1 (inv_mem_framingConstants hz₀).1
  rw [mul_inv_cancel₀ (ne_zero_and_order_eq_zero hz₀).1, hone, one_mul, HahnSeries.coeff_one,
    if_pos rfl] at hinv
  rw [Set.mem_ofPred_eq, coeff_zero_mul hw.1 (inv_mem_framingConstants hz₀).1, hw₁, ← hinv,
    one_mul]

end StatementNotions.BVBFV
