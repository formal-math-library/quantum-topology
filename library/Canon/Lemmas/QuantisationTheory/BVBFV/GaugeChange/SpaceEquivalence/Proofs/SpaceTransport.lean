/-
The transport along the exact segment of a change of spaces and its value at one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PathConjugation
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.VacuumBF
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.FlowAtOne
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.MarkedValues
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Proofs.Models
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.KernelRelations
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.SegmentOperators
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.BoundaryEndomorphism

/-!
# The transport along an exact segment

Along `η + t · dλ` the collapses with a mark give a transport of the operators of the master
equation on families in the time.  Its value at one is a constant series times the flow of the
generators of the marked faces, a change of states from one end to the other; the constant is one
when the constants of the marked faces vanish.

## Main results

* `QuantisationTheory.BVBFV.exists_shiftTransport`: **the transport along `dλ` and its flow.**
-/

open Set
open scoped Manifold ContDiff Classical Polynomial
open Manifold BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [hι : Fintype ι] [hι' : DecidableEq ι]

section Shift

variable {V : Interaction (m + 1) P.M ι} (W : ResidualSpace P) {lam : P.PairForm m}

/-- **The transport along `dλ`**, with a change of states as its value at one up to a constant
series. -/
theorem exists_shiftTransport (h3 : ∀ t, 3 ≤ V.arity t)
    (hlam : IsSmoothOnTwoPoints P lam) (hparts : VanishesOnParts P univ lam)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hwords : ∀ G : GaugeData (m + 1) P.M P.N, HasBoundedWords V G)
    (hhidden : ∀ t : ℝ, HiddenFacesVanish V (primitiveShift W hlam hparts t).gaugeData)
    (hint : ∀ (t : ℝ) (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool)
      (hd : ∀ a, d a ≤ m + 1)
      (β : ∀ a, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (d a)]→L[ℝ] ℝ),
      (∀ a, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β a)) →
      (∀ a, ∀ y ∉ (bif inA a then P.aPart else P.bPart),
        Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β a) y = 0) →
      ∃ c : StateRing, ∀ K l,
        markedInteriorSum V (withTests (primitiveShift W hlam hparts t) inA hd β) lam K l =
          PowerSeries.coeff K (c * feynmanState V
            (withTests (primitiveShift W hlam hparts t) inA hd β) P.orientation
            P.boundaryOrientation l)) :
    ∃ (Z M' : (List (W.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
        PowerSeries (LaurentPolynomial ℂ)[X]]
        (List (W.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]))
      (z₀ : LaurentSeries ℂ),
      HasLowerRows Z ∧
      (∀ F ∈ timeFunctionals ι W.gaugeData, Z F ∈ timeFunctionals ι W.gaugeData) ∧
      (∀ F ∈ timeFunctionals ι W.gaugeData, HasDegree (-1) F → HasDegree (-1) (Z F)) ∧
      (∀ (r : ℕ), ∀ x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
        ∀ (l : List (W.gaugeData.variables ι).Point) (j K : ℕ), j ≤ K →
          PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) x l) =
            PowerSeries.coeff j (collapseField (liftKernel W.gaugeData (markedKernel V
              (W.gaugeData.boundaryData (W.propagator +
                (r : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam))
              lam P.boundaryOrientation K)) x l)) ∧
      (∀ x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
        IsWordSymmetric W.gaugeData x →
        timeDeriv ∘ M' (constTime ∘ x) = Z (M' (constTime ∘ x)) - M' (Z (constTime ∘ x))) ∧
      (∀ (r : ℕ), ∀ x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
        IsWordSymmetric W.gaugeData x → evalTime (r : LaurentPolynomial ℂ) ∘ M' (constTime ∘ x) =
          masterOperator V (primitiveShift W hlam hparts (r : ℝ)).gaugeData P.boundaryOrientation
            x) ∧
      (∀ b < 0, z₀.coeff b = 0) ∧ z₀.coeff 0 = 1 ∧
      ((∀ t k, markedVacuum V (primitiveShift W hlam hparts t).gaugeData lam P.boundaryOrientation
        k = 0) → z₀ = 1) ∧
      (∀ {ψ : List (W.gaugeData.variables ι).Point → StateRing}, IsSymmetricFunctional ψ →
        ∀ {c : ℤ}, HasWeightBound variableWeight c ψ →
          HasWeightBound variableWeight c (pathExponential Z ψ)) ∧
      ∀ φ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
        ∃ φ' ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
          (IsFormalImage (masterOperator V W.gaugeData P.boundaryOrientation) φ 0 →
            IsStateChange V W W.propagator (primitiveShift W hlam hparts 1).propagator φ φ') ∧
          ∀ {ψ : List (W.gaugeData.variables ι).Point → StateRing}, IsSymmetricFunctional ψ →
            ∀ {c : ℤ}, HasWeightBound variableWeight c ψ → IsValueAtOne ψ φ →
              IsValueAtOne (pathExponential Z ψ) (z₀ • φ') := by
  set oN := P.boundaryOrientation
  set dL := Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam with hdL
  set e : Fin 2 → P.PairForm (m + 1) := ![W.propagator, dL]
  obtain ⟨A, a, ha, hinj, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1 + 1)) (M := P.M)
  have hea : ∀ i, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ fun y => a y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin A) →L[ℝ] ℝ).contMDiff.comp ha
  have hea' : ∀ y y', (∀ i, a y i = a y' i) → y = y' := fun y y' h => hinj.injective (PiLp.ext h)
  have hn : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hA : IsClopen W.gaugeData.aPart := P.isClopen_aPart
  have he : ∀ i, IsSmoothOnTwoPoints P (e i) := fun i => by
    fin_cases i
    · exact W.smooth_propagator
    · exact isSmoothOnTwoPointsIn_univ_iff.1
        ((isSmoothOnTwoPointsIn_univ_iff.2 hlam).extDeriv isOpen_univ)
  have hsum : ∀ t : ℝ, ∑ i : Fin 2, t ^ (i : ℕ) • e i = W.propagator + t • dL := fun t => by
    simp [e, Fin.sum_univ_two]
  have hΩ : ∀ (t : ℝ) (K : ℕ)
      (g : List ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point → StateRing),
      IsSymmetricFunctional g →
        IsSymmetricFunctional (G := W.gaugeData.boundaryData W.gaugeData.eta) fun U =>
          listKernelValue (operatorKernel V
            (W.gaugeData.boundaryData (∑ i : Fin 2, t ^ (i : ℕ) • e i)) oN K U) g :=
    fun t K g hg => by
      rw [hsum t]
      exact isSymmetricFunctional_operatorKernel (primitiveShift W hlam hparts t) hn hcme hV
        (hhidden t) K hg
  have hτ : ∀ (t : ℝ) (K : ℕ)
      (g : List ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point → StateRing),
      IsSymmetricFunctional g →
        IsSymmetricFunctional (G := W.gaugeData.boundaryData W.gaugeData.eta) fun U =>
          listKernelValue (markedKernel V
            (W.gaugeData.boundaryData (∑ i : Fin 2, t ^ (i : ℕ) • e i)) lam oN K U) g :=
    fun t K g hg => by
      rw [hsum t]
      exact isSymmetricFunctional_markedKernel (primitiveShift W hlam hparts t) hea hea' hlam
        hparts hcme hV (hhidden t) (hint t) K hg
  have hq : m + 1 = m + 1 := rfl
  obtain ⟨Z, M', -, -, -, -, -, hlow, hmem, hdeg, hMc, hMr, hval⟩ :=
    exists_segmentTransport (V := V) (G := W.gaugeData) hn rfl hA he oN hlam hq
      (η := fun r => W.propagator + (r : ℝ) • dL) (fun r => (hsum r).symm)
      (fun r g hg => isSymmetricFunctional_boundaryOperator (primitiveShift W hlam hparts (r : ℝ))
        hn hcme hV (hhidden r) hg)
      (fun r K g hg => isSymmetricFunctional_markedKernel (primitiveShift W hlam hparts (r : ℝ))
        hea hea' hlam hparts hcme hV (hhidden r) (hint r) K hg)
      (fun K D κ hκw hκnil hκsum r x hx hw U j hj => coeff_timeKernel_eq_commutator W hlam hparts
        hcme hV hhidden hea hea' hκw hκnil (fun r => hint (r : ℝ)) hκsum r hx hw U hj)
  have hB : ∀ t : ℝ, ∃ B, IsBoundaryEndomorphism V W (∑ i : Fin 2, t ^ (i : ℕ) • e i) B :=
    fun t => by
      rw [hsum t]
      exact RegularPrimitive.exists_boundaryEndomorphism (primitiveShift W hlam hparts t) hn h3 hcme
        hV (hhidden t) (hwords _)
  obtain ⟨L, hL, hLt, hchange⟩ := exists_isStateChange_polynomialPath (V := V) W hn h3 hlam hq he
    ((hsum 0).trans (by simp)) ((hsum 1).trans (by rfl)) (fun _ => hwords _) hB hΩ hτ
    (fun K D κ hκw hκnil hκsum r x hx hw U j hj => by
      rw [hsum r]
      exact coeff_timeKernel_eq_commutator W hlam hparts
        hcme hV hhidden hea hea' hκw hκnil (fun r => hint (r : ℝ)) hκsum r hx hw U hj)
  choose τ _ _ _ hτS using fun K => exists_markedKernel_polynomial V
    (W.gaugeData.boundaryData W.gaugeData.eta) rfl hA hlam hq he oN K
  set η : ℝ → P.PairForm (m + 1) := fun t => ∑ i : Fin 2, t ^ (i : ℕ) • e i
  have hsmooth : ∀ t, IsSmoothOnTwoPoints P (η t) := fun t =>
    isSmoothOnTwoPoints_sum _ _ fun i => he i
  have hsymM : ∀ (t : ℝ) (f : List (W.gaugeData.variables ι).Point → StateRing),
      IsSymmetricFunctional f → IsSymmetricFunctional (G := W.gaugeData)
        (markedSeries V { W.gaugeData with eta := η t } lam oN f) :=
    fun t f hf => isSymmetricFunctional_markedSeries hn (hτ t) hf
  obtain ⟨z, hz⟩ := exists_isFormalImage_markedPathSeries W.gaugeData τ V hτS hn h3 rfl hsmooth hA
    hlam hq (fun _ => hwords _) hL hLt
  obtain ⟨z₀, hneg, hone, hzero, hflow⟩ := exists_isValueAtOne_pathExponential
    (T := markedPathSeries W.gaugeData τ) hmem
    (isVertexRaising_markedPathSeries W.gaugeData τ V hτS hn h3 hsymM)
    (exists_timeValue_eq_sum_markedPathSeries V W.gaugeData τ hτS hn fun r x hx l j => by
      rw [hval r x hx.1 l j j le_rfl, hsum])
    hlow.constantCoeff_eq_zero hL hz
  refine ⟨_, M', z₀, hlow, hmem, hdeg, hval, hMc, hMr, hneg, hone, fun hvac => hzero ?_,
    fun hψ _ hc => (hflow hψ hc).1, fun φ hφ => ?_⟩
  · refine constantSeries_eq_zero_of_markedVacuum τ hτS hn h3 rfl hsmooth hA hlam hq
      (fun _ => hwords _) hL hLt (fun t k => ?_) hz
    simp only [hsum]
    exact hvac t k
  · obtain ⟨φ', hφ', hS, hc⟩ := hchange φ hφ
    exact ⟨φ', hφ', hc, fun hψ _ hw h =>
      (hflow hψ hw).2 (mem_boundedSymmetric_of_mem_boundedOrderStates hφ) h hS⟩

end Shift

end QuantisationTheory.BVBFV

end
