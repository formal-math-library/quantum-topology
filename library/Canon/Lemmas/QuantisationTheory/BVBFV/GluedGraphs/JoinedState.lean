/-
The pairing along the seam of two Feynman states is the state of the joined forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParts
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedTerm
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitData
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Reduction

/-!
# The pairing of two Feynman states along a seam

For forms joined from those of two pieces and corresponding interactions, the pairing along the
seam of the Feynman states of the pieces is the exponential of the quadratic function of the seam
times the Feynman state of the joined forms.

## Main results

* `QuantisationTheory.BVBFV.isCompositeSeamPairing_joined`: **the pairing of two states.**
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A scalar moves into a power of `ħ`. -/
theorem smul_hbarMonomial (a b : ℂ) (e : ℤ) :
    a • hbarMonomial b e = hbarMonomial (a * b) e := by
  rw [hbarMonomial, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T]
  exact AddMonoidAlgebra.smul_single a e b

/-- **Sums over pairings of two pieces are sums over their pairings with seam ends.** -/
theorem sum_endPairings_eq_sum_seamPairings {E₁ E₂ ι : Type} [Fintype E₁]
    {f₁ : E₁ → ι ⊕ ι} {f₂ : E₂ → ι ⊕ ι} {ok₁ : E₁ → E₁ → Prop} {ok₂ : E₂ → E₂ → Prop}
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    [∀ k, Fintype (SeamPairings f₁ f₂ ok₁ ok₂ k)]
    [Fintype {p : E₁ ⊕ E₂ → E₁ ⊕ E₂ //
      IsEndPairing (Sum.elim f₁ f₂) (crossingOk f₁ ok₁ ok₂) p}]
    (g : {p : E₁ ⊕ E₂ → E₁ ⊕ E₂ //
      IsEndPairing (Sum.elim f₁ f₂) (crossingOk f₁ ok₁ ok₂) p} → A) :
    ∑ p, g p = ∑ k ∈ Finset.range (Fintype.card E₁ + 1), (k.factorial : ℂ)⁻¹ •
      ∑ D : SeamPairings f₁ f₂ ok₁ ok₂ k, g ⟨D.joined, D.isEndPairing_joined⟩ := by
  classical
  simp only [sum_seamPairings, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (Fintype.card (CrossingEnd p.1))]
  · rw [if_pos rfl, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
  · intro k _ hk
    rw [if_neg (Ne.symm hk), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Fintype.card_subtype_le _))) h

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {ι : Type} [Fintype ι] {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι}
  {V₂ : Interaction n P₂.M ι}
  {K K₁ K₂ : ℕ} {τ : Fin K → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}
  {τ₁ : Fin K₁ → V₁.Monomial} {a : List (c₁.gaugeData.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point}
  (S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁ a τ₂ c)

/-- **The crossed pairings of given parts are the pairs of graphs with seam ends.** -/
theorem sum_crossedWeight_part
    {part : Fin K ⊕ Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → Bool}
    (hpart : S.part = part) (hn : 1 ≤ n) (hm : IsMatchedSplit S) (h : IsGluedSplit Gl S)
    (hfst : S.resFst = Sum.inl) (hsnd : S.resSnd = Sum.inr)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hfield₁ : ∀ b s, (boundaryForm (G := c₁.gaugeData)
      ((boundaryPositions c₁.gaugeData a).get b) (Gl.seam₁ s)).2 = 0)
    (hfield₂ : ∀ b s, (boundaryForm (G := c₂.gaugeData)
      ((boundaryPositions c₂.gaugeData c).get b) (Gl.seam₂ s)).2 = 0) :
    (∑ p ∈ Finset.univ.filter (fun p : GraphEnd V (joinedData c₁ c₂ Gl chi chiDual eta) τ l →
          GraphEnd V (joinedData c₁ c₂ Gl chi chiDual eta) τ l =>
          IsCrossedPairing Sum.isRight part p),
        crossedWeight V (joinedData c₁ c₂ Gl chi chiDual eta) τ l P.orientation
          P.boundaryOrientation (joinedBulk Gl) (joinedBdry Gl) Sum.isRight (seamValue Gl c₁ c₂)
          part p) =
      (signValue (crossParity
          ((List.finRange a.length).map fun j =>
            ((c₁.gaugeData.variables ι).degree (a.get j).1, (S.posFst j : ℕ)))
          ((List.finRange c.length).map fun j =>
            ((c₂.gaugeData.variables ι).degree (c.get j).1, (S.posSnd j : ℕ)))).negOnePow : ℂ) •
        ∑ k ∈ Finset.range (Fintype.card (GraphEnd V₁ c₁.gaugeData τ₁ a) + 1),
          (k.factorial : ℂ)⁻¹ • ∑ i : Fin k → ι,
            ∑ Γ₁ ∈ Finset.univ.filter (IsGraph V₁ c₁.gaugeData τ₁ (frontRef false i a)),
              ∑ Γ₂ ∈ Finset.univ.filter (IsGraph V₂ c₂.gaugeData τ₂ (frontRef true i c)),
                hbarMonomial (frontPairWeight Gl Γ₁ Γ₂)
                  (graphExponent Γ₁ + graphExponent Γ₂ + k) := by
  classical
  subst hpart
  calc
    _ = ∑ p : {p // IsEndPairing (Sum.elim (endField (V := V₁) (τ := τ₁) (l := a))
          (endField (V := V₂) (τ := τ₂) (l := c))) (crossingOk endField endOk endOk) p},
        crossedWeight V (joinedData c₁ c₂ Gl chi chiDual eta) τ l P.orientation
          P.boundaryOrientation (joinedBulk Gl) (joinedBdry Gl) Sum.isRight (seamValue Gl c₁ c₂)
          S.part (S.endEquiv ∘ p.1 ∘ S.endEquiv.symm) := by
      rw [Finset.sum_subtype (p := IsCrossedPairing Sum.isRight S.part) _ fun p => by simp]
      refine (Fintype.sum_equiv ((S.endEquiv.arrowCongr S.endEquiv).subtypeEquiv fun p =>
        (S.isCrossedPairing_iff p).symm) _ _ fun p => rfl).symm
    _ = _ := by
      have : ∀ k, Fintype (SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
          (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k) :=
        fun k => Fintype.ofFinite _
      refine (sum_endPairings_eq_sum_seamPairings _).trans ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm, sum_frontGraphs]
      refine congrArg _ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      refine (crossedWeight_seamValue_joinedPairing Gl c₁ c₂ S D hn hm h hfst hsnd hJ hfield₁
        hfield₂).trans ?_
      rw [smul_hbarMonomial]
      rfl

variable (V V₁ V₂)

/-- The coefficients of the crossed state are sums over the divisions of the variables. -/
theorem coeff_crossedState_joined (hn : 1 ≤ n) (W : GluedInteraction Gl V V₁ V₂)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta) :
    PowerSeries.coeff K (crossedState V (joinedData c₁ c₂ Gl chi chiDual eta) P.orientation
        P.boundaryOrientation (joinedBulk Gl) (joinedBdry Gl) Sum.isRight
        (seamValue Gl c₁ c₂) l) =
      ∑ f ∈ Finset.univ.filter (fun f => IsSidedParts Gl c₁ c₂ l f),
        (signValue (crossParity (partItems l f false) (partItems l f true)).negOnePow : ℂ) •
          PowerSeries.coeff K (frontPairSeries Gl V₁ V₂ (leftList Gl c₁ c₂ l f)
            (rightList Gl c₁ c₂ l f)) := by
  classical
  refine (PowerSeries.coeff_mk K _).trans ?_
  rw [Finset.sum_congr rfl fun τ _ => sum_sidedParts Gl c₁ c₂ l _, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  set F : ∀ L₁ L₂ : ℕ, (Fin L₁ → V.Monomial) → (Fin L₂ → V.Monomial) → LaurentPolynomial ℂ :=
    fun L₁ L₂ t₁ t₂ =>
      ∑ k ∈ Finset.range (Fintype.card (GraphEnd V₁ c₁.gaugeData (W.toFst ∘ t₁)
          (leftList Gl c₁ c₂ l f)) + 1),
        (k.factorial : ℂ)⁻¹ • ∑ i : Fin k → ι,
          ∑ Γ₁ ∈ Finset.univ.filter (IsGraph V₁ c₁.gaugeData (W.toFst ∘ t₁)
              (frontRef false i (leftList Gl c₁ c₂ l f))),
            ∑ Γ₂ ∈ Finset.univ.filter (IsGraph V₂ c₂.gaugeData (W.toSnd ∘ t₂)
                (frontRef true i (rightList Gl c₁ c₂ l f))),
              hbarMonomial (frontPairWeight Gl Γ₁ Γ₂)
                (graphExponent Γ₁ + graphExponent Γ₂ + k) with hF
  set s := (signValue (crossParity (partItems l f false) (partItems l f true)).negOnePow : ℂ)
  trans s • ((K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial, ∑ g : Fin K → Bool,
      F (partPositions g false).length (partPositions g true).length
        (τ ∘ (partPositions g false).get) (τ ∘ (partPositions g true).get))
  · rw [smul_comm, Finset.smul_sum (r := s)]
    refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨S, hfst, hsnd, hm, hglue, hpart, hpar, h₁, h₂⟩ := exists_partSplit
      (chi := chi) (chiDual := chiDual) (eta := eta) Gl c₁ c₂ l f W (Finset.mem_filter.1 hf).2 τ g
    refine (sum_crossedWeight_part Gl c₁ c₂ S hpart hn hm hglue hfst hsnd hJ h₁ h₂).trans ?_
    simp only [hpar, hF, s]
    rfl
  · refine congrArg (s • ·) ?_
    rw [inv_factorial_smul_sum_parts K F, frontPairSeries, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
    exact Fintype.sum_equiv ((Equiv.refl _).arrowCongr W.toFst) _ _ fun t₁ =>
      Fintype.sum_equiv ((Equiv.refl _).arrowCongr W.toSnd) _ _ fun t₂ => rfl

variable {V V₁ V₂}

/-- **The pairing along the seam of the Feynman states of the pieces** is the exponential of the
quadratic function of the seam times the Feynman state of the joined forms. -/
theorem isCompositeSeamPairing_joined (hn : 1 ≤ n) (W : GluedInteraction Gl V V₁ V₂)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta) :
    IsCompositeSeamPairing Gl (c₁ := c₁) (c₂ := c₂)
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation)
      (mul (exp (seamQuadratic Gl c₁ c₂))
        (feynmanState V (joinedData c₁ c₂ Gl chi chiDual eta) P.orientation
          P.boundaryOrientation)) := by
  classical
  have hconv := feynmanStateConverges_joinedData Gl c₁ c₂ hn W hJ
  have hdeg : ∀ r, (joinedData c₁ c₂ Gl chi chiDual eta).deg r ≤ n + 1 := by
    rintro (r | r) <;> exact Nat.le_of_lt_succ r.1.2
  have hQ : seamQuadratic Gl c₁ c₂ ∈ formalFunctionals (gluedVariables c₁ c₂ Gl ι) StateRing :=
    pairSum_seamCross Gl c₁ c₂ ▸ pairSum_mem (isBiformal_pairEntries_seamCross Gl c₁ c₂)
  have hΨ : (show List (gluedVariables c₁ c₂ Gl ι).Point → StateRing from
      feynmanState V (joinedData c₁ c₂ Gl chi chiDual eta) P.orientation P.boundaryOrientation) ∈
        formalFunctionals (gluedVariables c₁ c₂ Gl ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := joinedData c₁ c₂ Gl chi chiDual eta) hdeg hconv
  refine ⟨mul_mem (W := gluedVariables c₁ c₂ Gl ι) (exp_mem hQ) hΨ,
    fun x => ((leftVariable Gl c₁ c₂ ι).apply x).head?,
    fun x => ((rightVariable Gl c₁ c₂ ι).apply x).head?, isVariableRestriction_variables Gl,
    fun l => ?_⟩
  let w : List (gluedVariables c₁ c₂ Gl ι).Point → List (gluedVariables c₁ c₂ Gl ι).Point →
      StateRing := fun u v =>
    if (∀ x ∈ u, ((leftVariable Gl c₁ c₂ ι).apply x).head?.isSome) ∧
        ∀ x ∈ v, ((rightVariable Gl c₁ c₂ ι).apply x).head?.isSome then
      frontPairSeries Gl V₁ V₂
        (u.filterMap fun x => ((leftVariable Gl c₁ c₂ ι).apply x).head?)
        (v.filterMap fun x => ((rightVariable Gl c₁ c₂ ι).apply x).head?)
    else 0
  refine ⟨w, fun s _ h => ?_, fun s _ h => if_neg h, ?_⟩
  · simp only [w]
    rw [if_pos h]
    exact isCompositeSeamContraction_frontPairSeries Gl _ _
  refine Eq.trans ?_ (sum_splits_eq_sum_parts (W := gluedVariables c₁ c₂ Gl ι) l w).symm
  have hstate := congrFun (crossedState_eq_mul_exp (V := V)
    (G := joinedData c₁ c₂ Gl chi chiDual eta) (oM := P.orientation)
    (oN := P.boundaryOrientation) (bulk := joinedBulk Gl) (bdry := joinedBdry Gl)
    (side := Sum.isRight) (value := seamValue Gl c₁ c₂) (seamValue_spec Gl c₁ c₂)
    (fun k τ l Γ part h => configurationIntegral_partIntegrand_eq_zero Gl c₁ c₂ hJ Γ part h)
    fun k τ l Γ => configurationIntegral_eq_sum_parts Gl Γ.1 (hconv k τ l Γ.1 Γ.2)) l
  rw [crossedQuadratic_seamValue] at hstate
  refine hstate.symm.trans (PowerSeries.ext fun K => ?_)
  refine (coeff_crossedState_joined Gl c₁ c₂ V V₁ V₂ (K := K) (l := l) hn W hJ).trans ?_
  rw [Finset.sum_filter, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with h₁
  · rw [show w (partList l f false) (partList l f true) =
        frontPairSeries Gl V₁ V₂ (leftList Gl c₁ c₂ l f) (rightList Gl c₁ c₂ l f) from if_pos h₁,
      ← zsmul_eq_mul, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, signValue, Complex.ofReal_intCast]
    rfl
  · rw [show w (partList l f false) (partList l f true) = 0 from if_neg h₁, mul_zero, map_zero]

end QuantisationTheory.BVBFV
