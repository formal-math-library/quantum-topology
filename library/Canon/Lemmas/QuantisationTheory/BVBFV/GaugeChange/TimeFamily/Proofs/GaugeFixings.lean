/-
The states of two gauge fixings in one coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Extension
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.TransportedBases
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Proofs.Segment
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.KernelRelations
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.SegmentOperators
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation

/-!
# A change of gauge fixing

Along the exact part of the change from one gauge fixing to another the marked faces transport the
boundary operator, and the rest of the change is exact: the sum over graphs of the second gauge
fixing, times a constant starting with one, is the transported one of the first plus a value of
the operator of the master equation of the second propagator.

## Main results

* `QuantisationTheory.BVBFV.SpaceChange.boundaryOperator_exactSpace_one`
* `QuantisationTheory.BVBFV.SpaceChange.exists_conjugation_exactSegment`
* `QuantisationTheory.BVBFV.exists_conjugation_transportedBases`
-/

open scoped Manifold ContDiff Polynomial
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]

/-- **The boundary operator at the end of the exact part is that of the second propagator.** -/
theorem SpaceChange.boundaryOperator_exactSpace_one {W W' : ResidualSpace P}
    {e : W.Res ≃ W'.Res} (D : SpaceChange W W' e) {V : Interaction (m + 1) P.M ι}
    (F : List ((W.gaugeData.boundaryData W'.propagator).variables ι).Point → StateRing) :
    boundaryOperator V (W.gaugeData.boundaryData W'.propagator) P.boundaryOrientation F =
      boundaryOperator V (W.gaugeData.boundaryData (D.exactSpace 1).propagator)
        P.boundaryOrientation F := by
  have hmaster : ∀ η : P.PairForm (m + 1),
      masterOperator V (W.gaugeData.boundaryData η) P.boundaryOrientation F =
        boundaryOperator V (W.gaugeData.boundaryData η) P.boundaryOrientation F := fun η => by
    funext l
    show constantCoefficient 1 2 * (∑ i : ι, ∑ r : Empty, _) + _ = _
    simp
  rw [← hmaster, ← hmaster]
  have hmem : firstSum W D.a W.chiDual + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b ∈
      FieldTheoryResults.BV.pairForms P (m + 1) := Submodule.add_mem _ (productSum_mem _ _ _ _)
      (productSum_mem _ _ _ _)
  refine masterOperator_withEta_of_negligible
    (G := W.gaugeData.boundaryData (D.exactSpace 1).propagator) rfl
    (D.exactSpace 1).smooth_propagator W'.smooth_propagator (fun y => ?_) P.boundaryOrientation F
  have hs := (isRegular_of_mem_pairForms hmem).mem_pairForms
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  obtain ⟨γ, h₁, h₂, h₃⟩ := isNegligibleAt_of_boundaryConditions
    (isSmoothForm_of_mem_pairForms hmem)
    (fun z hz x u w => (hs (P.incl z, x) (Set.mem_univ _)).2.1 ⟨z, hz, rfl⟩ _ fun i => hb z (u i))
    (fun z hz x u w => (hs (x, P.incl z) (Set.mem_univ _)).2.2 ⟨z, hz, rfl⟩ _ fun i => hb z (u i)) y
  exact ⟨γ, h₁, h₂, h₃.mono fun z hz hne => (D.propagator_sub_exactSpace hne).trans (hz hne)⟩

/-- The operator of the master equation of a space is linear. -/
theorem masterOperator_add_smul (W : ResidualSpace P) {V : Interaction (m + 1) P.M ι}
    (F F' : List (W.gaugeData.variables ι).Point → StateRing) (z : StateRing) :
    masterOperator V W.gaugeData P.boundaryOrientation (F + z • F') =
      masterOperator V W.gaugeData P.boundaryOrientation F +
        z • masterOperator V W.gaugeData P.boundaryOrientation F' := by
  rw [← StateScaling.masterOperator_smul]
  funext l
  simp only [masterOperator, Pi.add_apply, residualLaplacian_add, mul_add,
    boundaryOperator_add V (Nat.succ_ne_zero m) W]
  ring

variable {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res} [DecidableEq ι]

/-- **The transport along the exact part of a change** when the faces inside with the mark are
multiples of the states, also next to test coordinates: the marked faces transport the operator
to that of the second propagator, and the state at the end, times a
constant starting with one, is the transported first one plus a value of the operator of the
master equation.  The constant is one where the series of the clusters alone vanishes. -/
theorem SpaceChange.exists_conjugation_exactSegment (D : SpaceChange W W' e)
    {V : Interaction (m + 1) P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ t : ℝ, HiddenFacesVanish V (D.exactSpace t).gaugeData)
    (hinterior : ∀ (r : ℕ) K (l : List ((D.exactSpace r).gaugeData.variables ι).Point),
      markedInteriorSum V (D.exactSpace r).gaugeData D.exactPrimitive K l =
        PowerSeries.coeff K
          (closedClusterSeries V (D.exactSpace r).gaugeData D.exactPrimitive *
            feynmanState V (D.exactSpace r).gaugeData P.orientation P.boundaryOrientation l))
    (hints : ∀ (r : ℕ) (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool)
      (hd : ∀ t, d t ≤ m + 1)
      (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
      (∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t)) →
      (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
        Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0) →
      ∃ a : StateRing, ∀ K l,
        markedInteriorSum V (withTests (D.exactSpace r) inA hd β) D.exactPrimitive K l =
          PowerSeries.coeff K (a * feynmanState V (withTests (D.exactSpace r) inA hd β)
            P.orientation P.boundaryOrientation l)) :
    ∃ (Z : (List ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point →
          PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
        (List ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point →
          PowerSeries (LaurentPolynomial ℂ)[X])) (z : StateRing),
      HasLowerRows Z ∧
      (∀ F ∈ timeFunctionals ι (W.gaugeData.boundaryData W.gaugeData.eta),
        Z F ∈ timeFunctionals ι (W.gaugeData.boundaryData W.gaugeData.eta)) ∧
      (∀ (r : ℕ), ∀ x ∈ formalFunctionals
          ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι) StateRing,
        ∀ (U : List ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point) (j K : ℕ),
          j ≤ K → PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) x U) =
            PowerSeries.coeff j (collapseField
              (markedKernel V (W.gaugeData.boundaryData (D.exactSpace r).propagator)
                D.exactPrimitive P.boundaryOrientation K) x U)) ∧
      IsBoundaryConjugation W.gaugeData W'.propagator V P.boundaryOrientation
        (pathExponential Z) ∧
      PowerSeries.constantCoeff z = 1 ∧
      ((∀ r : ℕ, closedClusterSeries V (D.exactSpace r).gaugeData D.exactPrimitive = 0) → z = 1) ∧
      ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
          (show List (W.gaugeData.variables ι).Point → StateRing from
            z • (D.exactSpace 1).state V) -
            extendToResidual W.gaugeData W'.propagator (pathExponential Z) (W.state V) =
          masterOperator V (D.exactSpace 1).gaugeData P.boundaryOrientation ζ := by
  set η : ℕ → P.PairForm (m + 1) := fun r => (D.exactSpace (r : ℝ)).propagator with hη'
  have hL : IsSmoothOnTwoPoints P D.exactPrimitive :=
    isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  obtain ⟨A, a, ha, hinj', -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1 + 1)) (M := P.M)
  have he : ∀ i, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ fun y => a y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin A) →L[ℝ] ℝ).contMDiff.comp ha
  have hinj : ∀ y y', (∀ i, a y i = a y' i) → y = y' := fun y y' h =>
    hinj'.injective (PiLp.ext h)
  have hμ := isSmoothOnTwoPointsIn_univ_iff.1
    (D.isAdmissible_exactPrimitive.extDeriv isOpen_univ).smooth
  have hη₀ : η 0 = W.propagator := by
    show W.propagator + ((0 : ℕ) : ℝ) • _ = _
    simp
  obtain ⟨Z, M', hZ, hmem, hval, hconj, hext, hZ', hmem', hdeg', hM, hMr, hval'⟩ :=
    exists_segmentTransport (V := V) (G := W.gaugeData) (e := ![W.propagator,
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.exactPrimitive])
      (Nat.succ_ne_zero m) rfl P.isClopen_aPart
      (fun i => by fin_cases i <;> first | exact W.smooth_propagator | exact hμ)
      P.boundaryOrientation hL rfl (η := η)
      (fun r => by
        show W.propagator + (r : ℝ) • _ = _
        simp [Fin.sum_univ_two])
      (fun r g hg => isSymmetricFunctional_boundaryOperator (D.exactSpace r)
        (Nat.succ_ne_zero m) hcme hV (hhidden r) hg)
      (fun r K g hg => isSymmetricFunctional_markedKernel (D.exactSpace r) he hinj hL
        D.isAdmissible_exactPrimitive.vanishes hcme hV (hhidden r) (hints r) K hg)
      (fun K j₀ κ hκw hκnil hκsum r x hx hw U j hj =>
        coeff_timeKernel_eq_commutator W hL D.isAdmissible_exactPrimitive.vanishes hcme hV hhidden
          he hinj hκw hκnil hints hκsum r hx hw U hj)
  obtain ⟨k, z, hk, hz, ⟨E, hE, hE₀, hE₁⟩, ζ, hζ, hζs, hζd, hζe⟩ :=
    D.exists_primitive_exactSegment hcme hV hhidden hinterior hZ' hmem' hdeg'
      (fun r x hx _ N K hK l => (hval' r x hx l K N hK).trans
        (congrArg (PowerSeries.coeff K)
          (collapseField_liftKernel_with_eta W.gaugeData (η r) _ x l).symm)) hM hMr
  have hz₁ : (∀ r : ℕ, closedClusterSeries V (D.exactSpace r).gaugeData D.exactPrimitive = 0) →
      z = 1 := fun h => by
    have hk₀ : k = 0 := eq_of_evalTime_eq fun r => by
      rw [map_zero, ← h r, ← hk r, map_natCast]
    have hE' : timeDeriv E = 0 := by rw [hE, hk₀, neg_zero, zero_mul]
    rw [← hE₁, ← hE₀]
    refine PowerSeries.ext fun j => ?_
    have h' : Polynomial.derivative (PowerSeries.coeff j E) = 0 := by
      rw [← coeff_timeDeriv, hE', map_zero]
    have hC : PowerSeries.coeff j E = Polynomial.C ((PowerSeries.coeff j E).coeff 0) :=
      Polynomial.ext fun i => by
        rcases i with _ | i
        · simp
        · have h'' := congrArg (Polynomial.coeff · i) h'
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h''
          have hu : IsUnit ((i : LaurentPolynomial ℂ) + 1) := by
            rw [show (i : LaurentPolynomial ℂ) + 1 = algebraMap ℂ _ ((i : ℂ) + 1) by simp]
            exact (IsUnit.mk0 _ (Nat.cast_add_one_ne_zero i)).map _
          rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero i), hu.mul_left_eq_zero.1 h'']
    simp only [coeff_evalTime]
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]
  refine ⟨Z, z, hZ, hmem, hval, fun F hF hFw => ?_, hz, hz₁, ζ, hζ, hζs, hζd, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hconj F hF hFw
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, ?_⟩
    rw [hη₀] at h₇
    refine h₇.trans ?_
    rw [show η 1 = (D.exactSpace 1).propagator from congrArg
      (fun t => (D.exactSpace t).propagator) Nat.cast_one]
    exact (D.boundaryOperator_exactSpace_one _).symm
  · have hxm : W.state V ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
      mul_mem (exp_mem (residualAction_mem W))
        (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))
    rw [hext _ hxm, extendToResidual_with_eta (η' := W'.propagator)] at hζe
    exact hζe

open Classical in
/-- **The change of the gauge fixing along its exact part**: with the hypotheses
of the transport along it, the sum over graphs in the transported bases, times a constant starting
with one, is the conjugated sum of the first gauge fixing plus a value of the operator of the
master equation, and the conjugation is the path exponential of the marked faces. -/
theorem exists_conjugation_transportedBases {gf : GaugeFixing P} (c : ResidualBases gf)
    (gf' : GaugeFixing P)
    (D : SpaceChange (ResidualSpace.ofBases c)
      (ResidualSpace.ofBases (transportedBases c gf')) (Equiv.refl _))
    {V : Interaction (m + 1) P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ t : ℝ, HiddenFacesVanish V (D.exactSpace t).gaugeData)
    (hhidden' : ∀ (μ : P.PairForm (m + 1)),
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ → ∀ χ χd,
      HiddenFacesVanish V ((D.exactSpace 1).gaugeData.withForms
        ((D.exactSpace 1).propagator + μ) χ χd))
    (hinterior : ∀ (r : ℕ) K (l : List ((D.exactSpace r).gaugeData.variables ι).Point),
      markedInteriorSum V (D.exactSpace r).gaugeData D.exactPrimitive K l =
        PowerSeries.coeff K
          (closedClusterSeries V (D.exactSpace r).gaugeData D.exactPrimitive *
            feynmanState V (D.exactSpace r).gaugeData P.orientation P.boundaryOrientation l))
    (hints : ∀ (r : ℕ) (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool)
      (hd : ∀ t, d t ≤ m + 1)
      (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
      (∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t)) →
      (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
        Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0) →
      ∃ a : StateRing, ∀ K l,
        markedInteriorSum V (withTests (D.exactSpace r) inA hd β) D.exactPrimitive K l =
          PowerSeries.coeff K (a * feynmanState V (withTests (D.exactSpace r) inA hd β)
            P.orientation P.boundaryOrientation l)) :
    ∃ (Z : (List ((c.gaugeData.boundaryData c.gaugeData.eta).variables ι).Point →
          PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
        (List ((c.gaugeData.boundaryData c.gaugeData.eta).variables ι).Point →
          PowerSeries (LaurentPolynomial ℂ)[X])) (z : StateRing),
      HasLowerRows Z ∧
      (∀ F ∈ timeFunctionals ι (c.gaugeData.boundaryData c.gaugeData.eta),
        Z F ∈ timeFunctionals ι (c.gaugeData.boundaryData c.gaugeData.eta)) ∧
      (∀ (r : ℕ), ∀ x ∈ formalFunctionals
          ((c.gaugeData.boundaryData c.gaugeData.eta).variables ι) StateRing,
        ∀ (U : List ((c.gaugeData.boundaryData c.gaugeData.eta).variables ι).Point) (j K : ℕ),
          j ≤ K → PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) x U) =
            PowerSeries.coeff j (collapseField
              (markedKernel V (c.gaugeData.boundaryData (D.exactSpace r).propagator)
                D.exactPrimitive P.boundaryOrientation K) x U)) ∧
      IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation
        (pathExponential Z) ∧
      PowerSeries.constantCoeff z = 1 ∧
      ((∀ r : ℕ, closedClusterSeries V (D.exactSpace r).gaugeData D.exactPrimitive = 0) → z = 1) ∧
      ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
        IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
          z • (show List (c.gaugeData.variables ι).Point → StateRing from
              feynmanState V (transportedBases c gf').gaugeData P.orientation
                P.boundaryOrientation) -
            extendToResidual c.gaugeData gf'.propagator (pathExponential Z)
              (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) =
          masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ξ := by
  obtain ⟨Z, z, hZ, hmem, hval, hconj, hz, hz₁, ζ₀, hζ₀, hζ₀s, hζ₀d, hζ₀e⟩ :=
    D.exists_conjugation_exactSegment hcme hV hhidden hinterior hints
  obtain ⟨ξ, hξ, hξs, hξd, hξe⟩ :=
    exists_primitive_transportedBases c gf' D hcme hV hhidden'
  have h₀ : (ResidualSpace.ofBases c).state V =
      feynmanState V c.gaugeData P.orientation P.boundaryOrientation :=
    MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl
  have h₁ : (D.exactSpace 1).state V =
      feynmanState V (D.exactSpace 1).gaugeData P.orientation P.boundaryOrientation :=
    MasterEquationFree.state_eq_feynmanState _ (D.exactSpace 1) fun _ _ => rfl
  rw [h₀, h₁] at hζ₀e
  obtain ⟨ζ, hζ, hζs, hζd, hζe⟩ : ∃ ζ : List (c.gaugeData.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric c.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        z • (show List (c.gaugeData.variables ι).Point → StateRing from
            feynmanState V { c.gaugeData with eta := (D.exactSpace 1).propagator } P.orientation
              P.boundaryOrientation) -
          extendToResidual c.gaugeData gf'.propagator (pathExponential Z)
            (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) =
          masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ζ :=
    ⟨ζ₀, hζ₀, hζ₀s, hζ₀d, hζ₀e.trans (D.masterOperator_exactSpace_one ζ₀).symm⟩
  refine ⟨Z, z, hZ, hmem, hval, hconj, hz, hz₁, ζ + z • ξ,
    Submodule.add_mem _ hζ (Submodule.smul_mem _ z hξ), fun pre post inA v w x y q α => ?_,
    fun l hl => by simp [hζd l hl, hξd l hl], ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hζs pre post inA v w x y q α,
      hξs pre post inA v w x y q α, mul_add]
    exact congrArg _ (mul_left_comm _ _ _)
  · have hadd : masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation
          (ζ + z • ξ) =
        masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ζ +
          z • masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation
            ξ := by
      exact (D.masterOperator_exactSpace_one (ζ + z • ξ)).trans
        ((masterOperator_add_smul (D.exactSpace 1) ζ ξ z).trans (congrArg₂ (· + ·)
          (D.masterOperator_exactSpace_one ζ).symm
          (congrArg (z • ·) (D.masterOperator_exactSpace_one ξ).symm)))
    rw [hadd, hξe, ← hζe, smul_sub]
    abel

end QuantisationTheory.BVBFV

end
