/-
The states along a change of representatives on a complex differ by an exact term.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Path
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ContractionProperties
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Replaced
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.NegligibleShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ProductsDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Velocity
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SameForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Shift

/-!
# A change of representatives with a differential is exact

Along forms on the complex of a space that move linearly by the changes of test forms, with the
propagator moving by their products, the states at the ends differ by the value of the master
operator with the derivation by the differential at a formal primitive of degree `-1`, symmetric
in the letters.

## Main definitions

* `QuantisationTheory.BVBFV.flowWindow`: the window of the primitives.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_flow`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
  {ι : Type}

open Classical in
/-- The window of the primitives. -/
def flowWindow (V : Interaction n P.M ι) (l : List (W.gaugeData.variables ι).Point) (K : ℕ) :
    Finset ℤ :=
  ((replacedLists (primitiveField W (β := β) (hp := hp) target htarget ι)
    (l.map (includeResidual W inA hp β))).toFinset.biUnion fun m =>
      stateWindow V (withTests W inA hp β) m K).image fun e => e - 1

/-- **The scaled primitive** is formal, symmetric in the letters, of degree `-1`, with its powers
of `ħ` in the window. -/
theorem flowPrimitive_properties [Fintype ι] (V : Interaction n P.M ι) {η : P.PairForm n}
    {χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
    {χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
    (hη : IsComplexForms W η χ χd) (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) (a : ℂ) :
    let ξ : List (W.gaugeData.variables ι).Point → StateRing :=
      constantCoefficient a (-1) •
        flowPrimitive W (β := β) (hp := hp) target htarget η χ χd V
    ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧ IsWordSymmetric W.gaugeData ξ ∧
      HasDegree (-1) ξ ∧ HasWindow (flowWindow W (hp := hp) (β := β) target htarget V) ξ := by
  classical
  intro ξ
  set H := complexTests W inA hp β η χ χd
  set L : GradedMap ((withTests W inA hp β).variables ι) ((withTests W inA hp β).variables ι) 1 :=
    primitiveField W (β := β) (hp := hp) target htarget ι
  set ψ : List ((withTests W inA hp β).variables ι).Point → StateRing :=
    feynmanState V H P.orientation P.boundaryOrientation
  have hG : IsStokesGaugeData P H := hη.isStokesGaugeData_complexTests hβ
  have hψ : ψ ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := H) hG.deg_le (hG.feynmanStateConverges V)
  refine ⟨Submodule.smul_mem _ _
      (comp_includeResidual_mem_formalFunctionals W (derivation_mem L hψ) []),
    fun pre post c u v x y q α => ?_, fun l hl => mul_eq_zero_of_right _ ?_, fun l K e he => ?_⟩
  · show _ * derivation L ψ (List.map _ _) = _ * (_ * derivation L ψ (List.map _ _))
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons, mul_left_comm]
    have hzero : ∀ (z : (W.gaugeData.variables ι).Point) (b : Bool) (J : { I : List ι // I ≠ [] })
        (k : ℕ), z.1 = Sum.inr (b, J, k) → L.apply (includeResidual W inA hp β z) = [] := by
      rintro ⟨i, α⟩ b J k rfl
      exact (movesResidual_primitiveField W target htarget ι).2 _ (by
        simp [includeResidual, CompositeIndex.block?])
    refine congrArg (_ * ·) (derivation_swap L _ (hzero _ c _ q rfl) (hzero _ c _ q rfl) ?_ _ _
      fun pre post => isWordSymmetric_feynmanState V H hG.deg_le P.orientation
        P.boundaryOrientation pre post c u v x y q α)
    cases c <;> simp [GaugeData.variables, compositeSpace, includeResidual]
  · refine hasDegree_derivation L (hasDegree_feynmanState (G := H) _ _ hG.deg_le) _ ?_
    rw [listDegree_map_includeResidual]
    simpa using hl
  · show (PowerSeries.coeff K (constantCoefficient a (-1) * derivation L ψ _)).coeff e = 0
    rw [coeff_constantCoefficient_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e + 1) fun m _ => by omega]
    refine mul_eq_zero_of_right _ (map_derivation_eq_zero
      (AddMonoidHom.mk' (seriesCoefficient K (e + 1))
        (isLinearMap_seriesCoefficient K (e + 1)).map_add)
      L _ fun m hm => seriesCoefficient_feynmanState_eq_zero (G := H) fun h => he ?_)
    exact Finset.mem_image.2 ⟨e + 1, Finset.mem_biUnion.2 ⟨m, List.mem_toFinset.2 hm,
      (stateWindow_withForms V (withTests W inA hp β) η (complexChi W inA hp β χ)
        (complexChiDual W inA hp β χd) m K).subst (motive := fun S => e + 1 ∈ S) h⟩,
      add_sub_cancel_right e 1⟩

variable [Fintype ι] [DecidableEq ι] {η₀ μ : P.PairForm n}
  {χS : ℝ → ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {χdS : ℝ → ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}

include htarget in
open Classical in
/-- **The change along the flow is exact.** -/
theorem exists_primitive_flow (hn : n ≠ 0) {V : Interaction n P.M ι} (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hflow : ∀ s, IsComplexForms W (η₀ + -s • μ) (χS s) (χdS s))
    (hhidden : ∀ s, HiddenFacesVanish V (W.gaugeData.withForms (η₀ + -s • μ) (χS s) (χdS s)))
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
    (hμs : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (hμ : ∀ s (q : P.M × P.M),
      ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        μ q u = ∑ t, (leafPairSign n p inA t : ℝ) *
          (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1) *
            crossValue (complexChi W inA hp β (χS s) (leafPairLeft W target t) q.1)
              (complexChiDual W inA hp β (χdS s) (leafPairRight W target t) q.2) u)
    (hχ : ∀ s r x (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χS s r x w = χS 0 r x w + s * flowFormA W (inA := inA) (hp := hp) (β := β) target r x w)
    (hχd : ∀ s r x (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χdS s r x w = χdS 0 r x w + s * flowFormB W (inA := inA) (hp := hp) (β := β) target r x w) :
    ∃ ζ : List (W.gaugeData.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        HasWindow (flowWindow W (hp := hp) (β := β) target htarget V) ζ ∧
        ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ζ l =
          feynmanState V (W.gaugeData.withForms (η₀ + -(1 : ℝ) • μ) (χS 1) (χdS 1))
              P.orientation P.boundaryOrientation l -
            feynmanState V (W.gaugeData.withForms η₀ (χS 0) (χdS 0)) P.orientation
              P.boundaryOrientation l := by
  obtain ⟨ζ, h₁, h₂, h₃, h₄, h₅⟩ := exists_primitive_of_hasDerivAt V W.gaugeData
    P.boundaryOrientation hn
    (R := fun l F => constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      derivation (residualDifferential W ι) F l)
    (fun l => (isFiniteLinear_derivation _ l).constMul _)
    (flowWindow W (hp := hp) (β := β) target htarget V)
    (ξ := fun t => constantCoefficient ((-1) ^ (n + 1) * Complex.I)⁻¹ (-1) •
      flowPrimitive W (β := β) (hp := hp) target htarget (η₀ + -t • μ) (χS t) (χdS t) V)
    (y := fun t => feynmanState V (W.gaugeData.withForms (η₀ + -t • μ) (χS t) (χdS t))
      P.orientation P.boundaryOrientation)
    (fun t => flowPrimitive_properties W target htarget V (hflow t) hβ _)
    fun t l K e => by
      have h := hasDerivAt_state_flow W target htarget hn hcme hV (hflow t) (hhidden t) hβ hβ0
        (hμ t) hμs (χS := fun u => χS (t + u)) (χdS := fun u => χdS (t + u))
        (fun u r x w => by rw [hχ (t + u) r x w, hχ t r x w]; ring)
        (fun u r x w => by rw [hχd (t + u) r x w, hχd t r x w]; ring) K e l
      have h' : HasDerivAt _ _ (t - t) := (sub_self t).symm ▸ h
      refine ((h'.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_))
      exact congrArg (seriesCoefficient K e) (feynmanState_withForms_congr (G := W.gaugeData) V
        (show η₀ + -s • μ = η₀ + -t • μ + -(s - t) • μ by
          rw [add_assoc, ← add_smul]; congr 2; ring)
        (congrArg χS (add_sub_cancel t s).symm) (congrArg χdS (add_sub_cancel t s).symm) l)
  refine ⟨ζ, h₁, h₂, h₃, h₄, fun l => (h₅ l).trans (congrArg₂ (· - ·) rfl ?_)⟩
  exact feynmanState_withForms_congr (G := W.gaugeData) V
    (show η₀ + -(0 : ℝ) • μ = η₀ by rw [neg_zero, zero_smul, add_zero]) rfl rfl l

end QuantisationTheory.BVBFV

end
