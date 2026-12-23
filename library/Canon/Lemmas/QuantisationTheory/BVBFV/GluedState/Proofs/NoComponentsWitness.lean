/-
Sums over graphs and pushforwards without field components.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.NoComponents
import Canon.Lemmas.QuantisationTheory.BVBFV.NoComponents

/-!
# Sums over graphs without field components

Without components there are no variables, so the operator of the master equation vanishes and the
pushforward of the pairing of two states has the value one, as has the state of every gauge fixing.

## Main results

* `QuantisationTheory.BVBFV.GluedState.masterOperator_eq_zero_of_isEmpty`
* `QuantisationTheory.BVBFV.GluedState.feynmanState_nil_of_isEmpty`
* `QuantisationTheory.BVBFV.GluedState.apply_nil_of_isResidualPushforward`
-/

open scoped Manifold ContDiff
open Manifold _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {A B C : PolarisedManifold n} {G : BoundaryGluing A B C} {ι : Type} [IsEmpty ι]
  [Fintype ι]

/-- Without components and monomials the operator of the master equation vanishes. -/
theorem masterOperator_eq_zero_of_isEmpty {gf : GaugeFixing C} {c : ResidualBases gf}
    (V : Interaction n C.M ι) [IsEmpty V.Monomial] (η : C.PairForm n)
    (F : List (c.gaugeData.variables ι).Point → StateRing) :
    masterOperator V { c.gaugeData with eta := η } C.boundaryOrientation F = 0 := by
  have := isEmpty_point (n := n) (ι := ι) (N := C.N) (ρ := c.gaugeData.Res) (s := C.aPart)
    (deg := c.gaugeData.deg)
  funext l
  obtain rfl : l = [] := by
    rcases l with _ | ⟨x, _⟩
    · rfl
    · exact this.elim x
  refine PowerSeries.ext fun K => ?_
  simp [masterOperator, boundaryOperator, boundaryDeRhamOperator, boundaryDeRhamAux,
    perturbativeBoundaryOperator, collapseTerm, residualLaplacian]

omit [IsEmpty ι] [Fintype ι] in
/-- Without monomials a sum over graphs has the value one on no variables. -/
theorem feynmanState_nil_of_isEmpty {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) (V : Interaction n P.M ι) [IsEmpty V.Monomial] :
    feynmanState V c.gaugeData P.orientation P.boundaryOrientation [] = 1 := by
  refine PowerSeries.ext fun k => ?_
  rcases k with _ | k
  · rw [coeff_zero_feynmanState_empty, PowerSeries.coeff_one, if_pos rfl]
  · rw [feynmanState, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg k.succ_ne_zero,
      Fintype.sum_empty, smul_zero]

/-- Without components a pushforward keeps the value. -/
theorem apply_nil_of_isResidualPushforward {gf₁ : GaugeFixing A} {gf₂ : GaugeFixing B}
    {gf : GaugeFixing C} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf}
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualPushforward G c₁ c₂ c F Ψ₀) : Ψ₀ [] = F [] := by
  have : IsEmpty (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :=
    ⟨fun x => isEmptyElim x.2.1⟩
  obtain ⟨_, _, _, _, -, -, -, -, m, de, e, f, q, g, -, -, hdual, -, -, -, -, -, hF, hexp⟩ := h
  obtain rfl : m = 0 := by
    by_contra hm
    have h1 := (hdual ⟨0, Nat.pos_of_ne_zero hm⟩ ⟨0, Nat.pos_of_ne_zero hm⟩).2
    rw [if_pos rfl, Subsingleton.elim (e _) 0, Subsingleton.elim (f _) 0] at h1
    simp [coordinatePairing] at h1
  have hg : F [] = g [] := by
    have := congrFun hF []
    rwa [comap_nil, mul_nil, exp_nil, one_mul] at this
  refine PowerSeries.ext fun K => ((hexp [] K).2).trans ?_
  rw [List.map_nil, finsum_eq_single _ 0 fun j hj => ?_]
  · simp [hbarMonomial, hg]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply']
    simp [seriesContraction]

end QuantisationTheory.BVBFV.GluedState

end
