/-
The orders at one of a glued state are regular.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedState
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Average
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Contraction
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Divisions
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Existence

/-!
# The orders at one of a glued state are regular

The pairing along the seam of the Feynman series of two pieces is regular, being a sum over
divisions of their contraction.  So is the series of the joined forms, which is the pairing times
the exponential of minus the quadratic function of the seam, and every fibre integral averages
the restriction of that series.  So the orders at one of such a fibre integral are regular
functionals of the fields.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.hasRegularOrders_joinedState`
* `QuantisationTheory.BVBFV.GluedRegular.isLogSum_orderCoefficient_of_isResidualPushforward`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf}
  {ι : Type} [Fintype ι] {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι}
  {V₂ : Interaction n P₂.M ι}

omit [Fintype ι] in
/-- The quadratic function of the seam, also with the other sign, sees no composite field. -/
theorem neg_seamQuadratic_eq_zero {l : List (gluedVariables c₁ c₂ G ι).Point}
    (h : ∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) : (-seamQuadratic G c₁ c₂) l = 0 := by
  refine neg_eq_zero.2 ?_
  obtain ⟨x, hx, hb⟩ := h
  rcases l with _ | ⟨⟨_ | _, _⟩, _ | ⟨⟨_ | _, _⟩, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact absurd rfl hb

/-- **The series of the joined forms has regular orders.** -/
theorem hasRegularOrders_joinedState (hn : 1 ≤ n) (Vg : GluedInteraction G V V₁ V₂)
    {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {eta : P.PairForm n} (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) {k : ℕ}
    (w : Fin k → WordKind ι) :
    HasRegularOrders G P.boundaryOrientation w
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation) := by
  classical
  set Q := seamQuadratic G c₁ c₂ (ι := ι)
  set R : List (gluedVariables c₁ c₂ G ι).Point → StateRing :=
    feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation
  obtain ⟨C, hC, hCw⟩ := GluedState.exists_isBiformal_contraction G
    (seamContractible_feynmanState G c₁ c₂ V₁ V₂)
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges_gaugeData P₁ V₁ gf₁ c₁))
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges_gaugeData P₂ V₂ gf₂ c₂))
  have hF : mul (exp Q) R = pairSum (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι) C :=
    eq_pairSum_of_isCompositeSeamPairing G c₁ c₂ hC hCw
      (isCompositeSeamPairing_joined G c₁ c₂ hn Vg hJ)
  have hreg := fun K e r =>
    isLogSum_pairSum G (hasRegularContraction_feynmanState G c₁ c₂ hn V₁ V₂ hCw) w K e r
  rw [← hF] at hreg
  have hQn : ∀ b, twist b (-Q) = -Q := fun b => funext fun l => by
    have h := congrFun (twist_seamQuadratic G (c₁ := c₁) (c₂ := c₂) (ι := ι) b) l
    simp only [twist, Pi.neg_apply, mul_neg] at h ⊢
    exact congrArg Neg.neg h
  have hR : mul (exp (-Q)) (mul (exp Q) R) = R := by
    rw [← mul_assoc', ← exp_add hQn (twist_seamQuadratic G), neg_add_cancel, exp_zero', one_mul']
  have hE : IsResidualOnly (joinedData c₁ c₂ G chi chiDual eta)
      (exp (-Q) : List (gluedVariables c₁ c₂ G ι).Point → StateRing) := fun l hl =>
    exp_eq_zero_of_marked
      (p := fun x : (gluedVariables c₁ c₂ G ι).Point => CompositeIndex.block? x.1 ≠ none)
      (fun l h => neg_seamQuadratic_eq_zero h) l hl
  intro K e r
  have h := isLogSum_mul_residualOnly (G := joinedData c₁ c₂ G chi chiDual eta)
    (oN := P.boundaryOrientation) r hE hreg K e
  exact Eq.subst (motive := fun R' : List (gluedVariables c₁ c₂ G ι).Point → StateRing =>
    IsLogSum P.boundaryOrientation w fun q β =>
      (PowerSeries.coeff K (R' (variableList r (fun a => (w a).inDegree (q a)) β))).coeff e) hR h

/-- **The orders at one of a fibre integral of the pairing are regular.** -/
theorem isLogSum_orderCoefficient_of_isResidualPushforward (hn : 1 ≤ n)
    (h3 : ∀ t, 3 ≤ V.arity t) (Vg : GluedInteraction G V V₁ V₂)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F)
    (hΨ : IsResidualPushforward G c₁ c₂ c F Ψ₀)
    {f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ} (hf : IsValueAtOne Ψ₀ f)
    (r : List ((Bool × ι × c.gaugeData.Res) × ℝ)) {k : ℕ} (w : Fin k → WordKind ι) (p : ℤ) :
    IsLogSum P.boundaryOrientation w (orderCoefficient f r w p) := by
  obtain ⟨chi, chiDual, eta, hJ⟩ := exists_isJoinedForms G c₁ c₂
  obtain rfl := hF.eq (isCompositeSeamPairing_joined G c₁ c₂ hn Vg hJ)
  obtain ⟨hone, hpair⟩ := coeff_zero_joinedState (G := G) (c₁ := c₁) (c₂ := c₂) (chi := chi)
    (chiDual := chiDual) (eta := eta) (V := V)
  obtain ⟨b₁, b₂, b, Φ, -, -, -, -, m, de, e, e', q, hdeg, -, -, -, -, -, hexp⟩ :=
    exists_frame_of_isResidualPushforward_factor G c₁ c₂ c hpair
      (fun h => one_ne_zero (hone.symm.trans h)) hΨ
  have hdeg' : ∀ r : (joinedData c₁ c₂ G chi chiDual eta).Res,
      (joinedData c₁ c₂ G chi chiDual eta).deg r ≤ n + 1 := by
    rintro (r | r) <;> exact Nat.le_of_lt_succ r.1.2
  obtain ⟨A, hA⟩ := exists_forall_coeff_feynmanState_eq_zero V
    (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation
  refine isLogSum_orderCoefficient_average G (fun r y => (hdeg r y).1)
    (feynmanState_mem_formalFunctionals (G := joinedData c₁ c₂ G chi chiDual eta) hdeg'
      (feynmanStateConverges_joinedData G c₁ c₂ hn Vg hJ))
    hexp (b := 1)
    (hasWeightBound_feynmanState (G := joinedData c₁ c₂ G chi chiDual eta) P.orientation
      P.boundaryOrientation h3)
    (fun K C => ⟨K * A + C, fun res l hl hres => hA K res l ?_⟩)
    (hasRegularOrders_joinedState hn Vg hJ w) hf r p
  refine lt_of_le_of_lt (Nat.add_le_add_left ?_ _) hres
  exact le_trans ((sum_variableWeight l).symm ▸ Nat.le_add_left _ _) hl

end QuantisationTheory.BVBFV.GluedRegular

end
