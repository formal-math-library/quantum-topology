/-
The weight of a joined graph is that of both graphs paired along the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GraphBalance
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedConstant
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParity
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.MismatchedPair
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamValue
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.TripleIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreSlices
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.TermKernel

/-!
# The weight of a joined graph

For two pairings with seam ends, the weight of the crossed pairing they join to, with the values
of the seam for the pairs of residual coordinates, is the term of both graphs in the contraction
along the seam with the Koszul sign of the parts.

## Main results

* `QuantisationTheory.BVBFV.integrable_frontFactors_graphs`: integrability.
* `QuantisationTheory.BVBFV.crossedWeight_seamValue_joinedPairing`: **the weight.**
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The sign of a sum of exponents is the product of their signs. -/
theorem negOnePow_sum_signValue {α : Type*} [Fintype α] (f : α → ℤ) :
    (signValue (∑ r, f r).negOnePow : ℂ) = ∏ r, (signValue (f r).negOnePow : ℂ) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp [signValue]
  | insert r t hr ih =>
    rw [Finset.sum_insert hr, Finset.prod_insert hr, Int.negOnePow_add, signValue_mul,
      Complex.ofReal_mul, ih]

/-- The sign of a natural exponent. -/
theorem signValue_natCast (m : ℕ) : (signValue (Int.negOnePow m) : ℂ) = (-1) ^ m := by
  rw [signValue_negOnePow]
  push_cast
  rfl

section Graphs

variable {n : ℕ} {M₁ : Type} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]
  {ι : Type} {V₁ : Interaction n M₁ ι} {G₁ : GaugeData n M₁ N₁} {V₂ : Interaction n M₂ ι}
  {G₂ : GaugeData n M₂ N₂} {K₁ K₂ k : ℕ} {τ₁ : Fin K₁ → V₁.Monomial}
  {a : List (G₁.variables ι).Point} {τ₂ : Fin K₂ → V₂.Monomial}
  {c : List (G₂.variables ι).Point}
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Both pairings give graphs. -/
theorem isGraph_graphs :
    IsGraph V₁ G₁ τ₁ (frontRef false D.1.1 a) (graphFst D) ∧
      IsGraph V₂ G₂ τ₂ (frontRef true D.1.1 c) (graphSnd D) :=
  ⟨isGraph_pairingGraph (frontPairingEquiv false D.1.1 a τ₁ ⟨D.1.2.1, D.2.1⟩).2,
    isGraph_pairingGraph (frontPairingEquiv true D.1.1 c τ₂ ⟨D.1.2.2, D.2.2⟩).2⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- An `A`-coordinate of a first piece at a seam end: degree and form degree. -/
theorem parameterDegree_end₁ (hdeg : ∀ r, G₁.deg r ≤ n + 1) {r : Fin k}
    {j : ResidualPosition a} (h : D.end₁ r = Sum.inr j) :
    (G₁.variables ι).degree (a.get j.1).1 = 1 - (variableFormDegree G₁ (a.get j.1).1 : ℤ) := by
  have hf := D.field_end₁ r
  rw [h] at hf
  change residualEndField (a.get j.1).1 = _ at hf
  rcases hx : (a.get j.1).1 with ⟨_ | _, i, x⟩ | x
  · rw [hx] at hf; exact absurd hf Sum.inl_ne_inr
  · have := hdeg x
    simp [GaugeData.variables, compositeSpace, variableFormDegree]
  · rw [hx] at hf; exact absurd hf Sum.inl_ne_inr

end Graphs

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {ι : Type} {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {K K₁ K₂ : ℕ} {τ : Fin K → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}
  {τ₁ : Fin K₁ → V₁.Monomial} {a : List (c₁.gaugeData.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point} {k : ℕ}
  (S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

/-- The exponent of the sign of two representatives meeting at the crossing `r`. -/
def pairParity (r : Fin k) : ℤ :=
  match D.end₂ r, D.end₁ r with
  | Sum.inr j, Sum.inr j' => (variableFormDegree c₂.gaugeData (c.get j.1).1 : ℤ) *
      (1 + variableFormDegree c₁.gaugeData (a.get j'.1).1)
  | _, _ => 0

/-- The exponent of the sign of a representative carried across at the crossing `r`. -/
def carryParity (r : Fin k) : ℤ :=
  match D.end₂ r, D.end₁ r with
  | Sum.inl _, Sum.inr j => (n : ℤ) * (variableFormDegree c₁.gaugeData (a.get j.1).1 + 1)
  | _, _ => 0

/-- **The signs at one crossing cancel.** -/
theorem even_crossing_parity (r : Fin k) :
    Even (pairParity c₁ c₂ D r + carryParity c₁ c₂ D r +
      (seamCrossing S D r).first.1 * degreeTotal (seamCrossing S D r).second.2.toList) := by
  have hdeg₁ : ∀ r, c₁.gaugeData.deg r ≤ n + 1 := fun r => Nat.le_of_lt_succ r.1.2
  have h₁ : graphFst D (seamInsertion false D.1.1 a τ₁ r) =
      Sum.map (behindInsertion false D.1.1 a τ₁) (fun j => behindPosition false D.1.1 a j.1)
        (D.end₁ r) := by
    refine (frontGraph_seam false D.1.1 a τ₁ D.1.2.1 r).trans ?_
    rw [D.apply_inr₁]
    rfl
  rcases e₁ : D.end₁ r with g | j'
  · have hsec : (seamCrossing S D r).second.2 = none := by
      simp [seamCrossing, pieceFactor, crossSlotFst, slotData, slotPosition, h₁, e₁]
    rw [hsec]
    simp [pairParity, carryParity, e₁, degreeTotal]
  · have hget : (frontRef false D.1.1 a).get (behindPosition false D.1.1 a j'.1) = a.get j'.1 :=
      get_frontList_behind _ _ _ _ _ _ _ rfl
    have hsec : (seamCrossing S D r).second.2.map Prod.fst =
        some (1 - (variableFormDegree c₁.gaugeData (a.get j'.1).1 : ℤ)) := by
      rw [← parameterDegree_end₁ D hdeg₁ e₁, ← hget]
      simp [seamCrossing, pieceFactor, crossSlotFst, slotData, slotPosition, h₁, e₁,
        parameterDegree]
    obtain ⟨⟨u, p⟩, hu, rfl⟩ := Option.map_eq_some_iff.1 hsec
    rw [hu]
    rcases e₂ : D.end₂ r with h | j
    · have hfirst : (seamCrossing S D r).first.1 = n := by
        have hp : D.1.2.2 (Sum.inl (Sum.inl h)) = Sum.inr r := e₂ ▸ seamPairings_apply_end₂ D r
        simp [seamCrossing, pieceFactor, crossSlotSnd, slotData, slotDegree, e₂,
          frontGraph_behind, hp, behindJoin, insertionDegree]
      rw [hfirst]
      simp only [pairParity, carryParity, e₁, e₂, degreeTotal, Option.toList_some, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      exact ⟨(n : ℤ), by ring⟩
    · have hget' : (frontRef true D.1.1 c).get (behindPosition true D.1.1 c j.1) = c.get j.1 :=
        get_frontList_behind _ _ _ _ _ _ _ rfl
      have hfirst : (seamCrossing S D r).first.1 =
          variableFormDegree c₂.gaugeData (c.get j.1).1 := by
        rw [← hget']
        simp [seamCrossing, pieceFactor, crossSlotSnd, slotData, slotDegree, e₂,
          frontGraph_seam, D.apply_inr₂, behindJoin, insertionDegree]
      rw [hfirst]
      simp only [pairParity, carryParity, e₁, e₂, degreeTotal, Option.toList_some, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact ⟨(variableFormDegree c₂.gaugeData (c.get j.1).1 : ℤ), by ring⟩

open Classical in
/-- **The factors of both pieces with fields at seam points are integrable**, together and in the
fibres. -/
theorem integrable_frontFactors_graphs (hn : 1 ≤ n) :
    (∀ p e, IntegrableOn
      (tripleValue Gl (frontFactors (graphFst D)) (frontFactors (graphSnd D)) p e)
      ((configurationTarget p.1.1 p.1.2 ×ˢ configurationTarget p.2.1 p.2.2) ×ˢ
        (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target))
      ((volume.prod volume).prod volume)) ∧
    (∀ (D₁ : ℕ) (b : (Fin K₁ → P₁.M) × (Fin (boundaryCount c₁.gaugeData a) → P₁.N))
      (e : Fin k → Gl.S), ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        IntegrableOn (fibreValue P₁.orientation P₁.boundaryOrientation (frontFactors (graphFst D))
            D₁ b.1 b.2 (Gl.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (Gl.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))) ∧
    ∀ (D₂ : ℕ) (b : (Fin K₂ → P₂.M) × (Fin (boundaryCount c₂.gaugeData c) → P₂.N))
      (e : Fin k → Gl.S), ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        IntegrableOn (fibreValue P₂.orientation P₂.boundaryOrientation (frontFactors (graphSnd D))
            D₂ b.1 b.2 (Gl.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (Gl.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))) := by
  obtain ⟨hΓ₁, hΓ₂⟩ := isGraph_graphs D
  have hchi₁ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₁.gaugeData.chi r) := fun r =>
    (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1
  have hchiDual₁ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₁.gaugeData.chiDual r) := fun r =>
    (gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.1
  have hchi₂ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₂.gaugeData.chi r) := fun r =>
    (gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.1
  have hchiDual₂ : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₂.gaugeData.chiDual r) := fun r =>
    (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1
  obtain ⟨L₁, hL₁, eL₁, -⟩ := exists_frontPointFactors (graphFst D) hchi₁ hchiDual₁ hΓ₁
  obtain ⟨L₂, hL₂, eL₂, -⟩ := exists_frontPointFactors (graphSnd D) hchi₂ hchiDual₂ hΓ₂
  refine ⟨?_, fun D₁ => ?_, fun D₂ => ?_⟩
  · rw [eL₁, eL₂]
    exact integrableOn_tripleValue Gl hn rfl gf₁.isPropagator.1 rfl gf₂.isPropagator.1 hL₁ hL₂
  · rw [eL₁]
    exact fun b e => ae_integrableOn_fibreValue_seam (isSeamMap_seam₁ Gl)
      (fun q θ hθ => isConfigurationIntegrable_frontIntegrand rfl gf₁.isPropagator.1 hL₁ hθ) e
  · rw [eL₂]
    exact fun b e => ae_integrableOn_fibreValue_seam (isSeamMap_seam₂ Gl)
      (fun q θ hθ => isConfigurationIntegrable_frontIntegrand rfl gf₂.isPropagator.1 hL₂ hθ) e

/-- **The degrees along the seam of two graphs in balance.** -/
theorem frontDegree_of_balanced
    (hT : (c₁.gaugeData.variables ι).listDegree a + (c₂.gaugeData.variables ι).listDegree c = 0)
    (hT₁ : (c₁.gaugeData.variables ι).listDegree a ≤ k)
    (hT₂ : (c₂.gaugeData.variables ι).listDegree c ≤ (k : ℤ) * ((n : ℤ) - 1)) :
    (frontDegree (graphFst D) : ℤ) = k - (c₁.gaugeData.variables ι).listDegree a ∧
      frontDegree (graphFst D) + frontDegree (graphSnd D) = k * n ∧
      ((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map
          (slotDegree (graphFst D))).sum =
        frontDegree (graphFst D) + (K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n) ∧
      ((frontRest V₂ c₂.gaugeData τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map
          (slotDegree (graphSnd D))).sum =
        frontDegree (graphSnd D) + (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n) := by
  obtain ⟨hΓ₁, hΓ₂⟩ := isGraph_graphs D
  have hdeg₁ : ∀ r, c₁.gaugeData.deg r ≤ n + 1 := fun r => Nat.le_of_lt_succ r.1.2
  have hdeg₂ : ∀ r, c₂.gaugeData.deg r ≤ n + 1 := fun r => Nat.le_of_lt_succ r.1.2
  have b₁ := sum_frontRest_degree hdeg₁ hΓ₁
  have b₂ := sum_frontRest_degree hdeg₂ hΓ₂
  simp only [Bool.false_eq_true, if_false, if_true, mul_one] at b₁ b₂
  set T₁ := (c₁.gaugeData.variables ι).listDegree a
  set T₂ := (c₂.gaugeData.variables ι).listDegree c
  have s₁ : (((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map
      (slotDegree (graphFst D))).sum : ℤ) =
      ((K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n : ℕ) : ℤ) + (k - T₁) := by
    push_cast at b₁ ⊢
    linarith
  have s₂ : (((frontRest V₂ c₂.gaugeData τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map
      (slotDegree (graphSnd D))).sum : ℤ) =
      ((K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n : ℕ) : ℤ) +
        ((k : ℤ) * ((n : ℤ) - 1) - T₂) := by
    push_cast at b₂ ⊢
    linarith
  have eD₁ : (frontDegree (graphFst D) : ℤ) = k - T₁ := by rw [frontDegree]; omega
  have eD₂ : (frontDegree (graphSnd D) : ℤ) = k * ((n : ℤ) - 1) - T₂ := by rw [frontDegree]; omega
  have hDD : frontDegree (graphFst D) + frontDegree (graphSnd D) = k * n := by
    zify
    rw [eD₁, eD₂]
    linear_combination -hT
  have hD₁ : ((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map
      (slotDegree (graphFst D))).sum =
      frontDegree (graphFst D) + (K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n) := by
    omega
  have hD₂ : ((frontRest V₂ c₂.gaugeData τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map
      (slotDegree (graphSnd D))).sum =
      frontDegree (graphSnd D) + (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n) := by
    omega
  exact ⟨eD₁, hDD, hD₁, hD₂⟩

/-- **The weight of a joined graph.** -/
theorem crossedWeight_seamValue_joinedPairing (hn : 1 ≤ n) (hm : IsMatchedSplit S)
    (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl) (hsnd : S.resSnd = Sum.inr)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hfield₁ : ∀ b s, (boundaryForm (G := c₁.gaugeData)
      ((boundaryPositions c₁.gaugeData a).get b) (Gl.seam₁ s)).2 = 0)
    (hfield₂ : ∀ b s, (boundaryForm (G := c₂.gaugeData)
      ((boundaryPositions c₂.gaugeData c).get b) (Gl.seam₂ s)).2 = 0) :
    crossedWeight V (joinedData c₁ c₂ Gl chi chiDual eta) τ l P.orientation P.boundaryOrientation
        (joinedBulk Gl) (joinedBdry Gl) Sum.isRight (seamValue Gl c₁ c₂) S.part
        (joinedPairing S D) =
      hbarMonomial
        ((signValue (crossParity
            ((List.finRange a.length).map fun j =>
              ((c₁.gaugeData.variables ι).degree (a.get j).1, (S.posFst j : ℕ)))
            ((List.finRange c.length).map fun j =>
              ((c₂.gaugeData.variables ι).degree (c.get j).1, (S.posSnd j : ℕ)))).negOnePow : ℂ) *
          (((-1) ^ (n + 1) * Complex.I) ^ k *
            (graphConstant (graphFst D) * graphConstant (graphSnd D) * (-1) ^ k *
              (signValue ((pairKernelExponent (graphFst D) (graphSnd D)
                ((c₁.gaugeData.variables ι).listDegree a)).negOnePow *
                  frontRestSign k (graphFst D) * frontRestSign k (graphSnd D)) : ℂ) *
              configurationIntegral P.orientation Gl.seamOrientation
                (frontPairIntegrand Gl (graphFst D) (graphSnd D) (frontDegree (graphFst D))
                  (frontDegree (graphSnd D))))))
        (graphExponent (graphFst D) + graphExponent (graphSnd D) + k) := by
  classical
  obtain ⟨hΓ₁, hΓ₂⟩ := isGraph_graphs D
  have hdeg₁ : ∀ r, c₁.gaugeData.deg r ≤ n + 1 := fun r => Nat.le_of_lt_succ r.1.2
  have hdeg₂ : ∀ r, c₂.gaugeData.deg r ≤ n + 1 := fun r => Nat.le_of_lt_succ r.1.2
  obtain ⟨hint, hfib₁, hfib₂⟩ := integrable_frontFactors_graphs Gl c₁ c₂ D hn
  set D₁ := frontDegree (graphFst D) with hD₁def
  set D₂ := frontDegree (graphSnd D) with hD₂def
  refine (crossedWeight_joinedPairing (G := joinedData c₁ c₂ Gl chi chiDual eta) S D P.orientation
    P.boundaryOrientation (joinedBulk Gl) (joinedBdry Gl) (seamValue Gl c₁ c₂)).trans ?_
  refine congrArg (fun t => hbarMonomial t _) ?_
  set I := configurationIntegral P.orientation P.boundaryOrientation
    (crossedIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl)
      (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D)) with hI
  set J := configurationIntegral P.orientation Gl.seamOrientation
    (frontPairIntegrand Gl (graphFst D) (graphSnd D) D₁ D₂) with hJ'
  -- the factors of the pairs
  have hfac : (∏ r, Sum.elim (fun _ => (1 : ℂ))
      (fun j => Sum.elim (fun _ => (1 : ℂ))
        (fun j' => (-1) ^ (n + 1) * Complex.I *
          seamValue Gl c₁ c₂ (l.get (S.posSnd j.1)) (l.get (S.posFst j'.1))) (D.end₁ r))
        (D.end₂ r)) =
      (signValue (∑ r, pairParity c₁ c₂ D r).negOnePow : ℂ) * ∏ r, (crossValue Gl D r : ℂ) := by
    rw [negOnePow_sum_signValue, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rcases e₂ : D.end₂ r with h' | j <;> rcases e₁ : D.end₁ r with g | j'
    · simp [pairParity, crossValue, e₁, e₂, signValue]
    · simp [pairParity, crossValue, e₁, e₂, signValue]
    · simp [pairParity, crossValue, e₁, e₂, signValue]
    · simp only [Sum.elim_inr]
      rw [seamValue_eq_crossValue Gl c₁ c₂ S D h hfst hsnd e₂ e₁, ← mul_assoc]
      congr 1
      simp only [pairParity, e₁, e₂]
      rw [show ((variableFormDegree c₂.gaugeData (c.get j.1).1 : ℤ) *
          (1 + variableFormDegree c₁.gaugeData (a.get j'.1).1)) =
        ((variableFormDegree c₂.gaugeData (c.get j.1).1 *
          (1 + variableFormDegree c₁.gaugeData (a.get j'.1).1) : ℕ) : ℤ) by push_cast; ring,
        signValue_natCast, pow_add, pow_succ]
      have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((-1 : ℂ) ^ (variableFormDegree c₂.gaugeData (c.get j.1).1 *
          (1 + variableFormDegree c₁.gaugeData (a.get j'.1).1))) * hsq -
        ((-1 : ℂ) ^ n * (-1) ^ n * (-1) ^ (variableFormDegree c₂.gaugeData (c.get j.1).1 *
          (1 + variableFormDegree c₁.gaugeData (a.get j'.1).1))) * Complex.I_sq
  rw [hfac]
  by_cases hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c.get j.1).1 +
        variableFormDegree c₁.gaugeData (a.get j'.1).1 = n
  swap
  · push Not at hLL
    obtain ⟨r, j, j', e₂, e₁, hne⟩ := hLL
    have hJ0 : J = 0 :=
      configurationIntegral_frontPairIntegrand_eq_zero_of_mismatch Gl D e₂ e₁ hne D₁ D₂
    have hv : ∏ r, (crossValue Gl D r : ℂ) = 0 := Finset.prod_eq_zero (Finset.mem_univ r) (by
      rw [crossValue_eq_zero_of_mismatch Gl D e₂ e₁ hne, Complex.ofReal_zero])
    simp [hv, hJ0]
  by_cases hbal : (c₁.gaugeData.variables ι).listDegree a +
        (c₂.gaugeData.variables ι).listDegree c ≠ 0 ∨
      (k : ℤ) < (c₁.gaugeData.variables ι).listDegree a ∨
      (k : ℤ) * ((n : ℤ) - 1) < (c₂.gaugeData.variables ι).listDegree c
  · have hJ0 : J = 0 := by
      rw [hJ', frontPairIntegrand_eq_zero_of_unbalanced Gl hdeg₁ hdeg₂ hΓ₁ hΓ₂ hbal]
      simp [configurationIntegral, configurationIntegrand]
    have hI0 := crossValue_mul_configurationIntegral_eq_zero_of_unbalanced Gl c₁ c₂ S D hfst
      hsnd hJ hLL hbal
    linear_combination ((-1 : ℂ) ^ ((n + 1) * k) *
      (graphConstant (graphFst D) * graphConstant (graphSnd D) *
        ((-1) ^ (n + 1) * Complex.I) ^ k * (-1) ^ k) *
      (signValue (∑ r, pairParity c₁ c₂ D r).negOnePow : ℂ)) * hI0 -
      ((signValue (crossParity
            ((List.finRange a.length).map fun j =>
              ((c₁.gaugeData.variables ι).degree (a.get j).1, (S.posFst j : ℕ)))
            ((List.finRange c.length).map fun j =>
              ((c₂.gaugeData.variables ι).degree (c.get j).1, (S.posSnd j : ℕ)))).negOnePow : ℂ) *
          (((-1) ^ (n + 1) * Complex.I) ^ k *
            (graphConstant (graphFst D) * graphConstant (graphSnd D) * (-1) ^ k *
              (signValue ((pairKernelExponent (graphFst D) (graphSnd D)
                ((c₁.gaugeData.variables ι).listDegree a)).negOnePow *
                  frontRestSign k (graphFst D) * frontRestSign k (graphSnd D)) : ℂ)))) * hJ0
  push Not at hbal
  obtain ⟨hT, hT₁, hT₂⟩ := hbal
  obtain ⟨eD₁, hDD, hD₁, hD₂⟩ := frontDegree_of_balanced c₁ c₂ D hT hT₁ hT₂
  set T₁ := (c₁.gaugeData.variables ι).listDegree a with hT₁def
  set T₂ := (c₂.gaugeData.variables ι).listDegree c with hT₂def
  have eD₂ : (D₂ : ℤ) = k * ((n : ℤ) - 1) - T₂ := by
    have := congrArg (Nat.cast : ℕ → ℤ) hDD
    push_cast at this
    linear_combination this - eD₁ + hT
  have key := crossValue_mul_configurationIntegral_crossedIntegrand Gl c₁ c₂ S D hn hm h hfst hsnd
    hJ hLL hfield₁ hfield₂ hDD hD₁ hD₂ hint (hfib₁ D₁) (hfib₂ D₂)
  rw [← hI, show seamPairIntegral Gl c₁ c₂ D D₁ D₂ = J from rfl] at key
  have hcs : ∏ r, (crossSign D r : ℂ) =
      (signValue (∑ r, carryParity c₁ c₂ D r).negOnePow : ℂ) := by
    rw [negOnePow_sum_signValue]
    refine Finset.prod_congr rfl fun r _ => ?_
    rcases e₂ : D.end₂ r with h' | j <;> rcases e₁ : D.end₁ r with g | j' <;>
      simp only [crossSign, carryParity, e₁, e₂]
    · simp [signValue]
    · rw [show ((n : ℤ) * (variableFormDegree c₁.gaugeData (a.get j'.1).1 + 1)) =
        ((n * (variableFormDegree c₁.gaugeData (a.get j'.1).1 + 1) : ℕ) : ℤ) by push_cast; ring,
        signValue_natCast]
      push_cast
      rfl
    · simp [signValue]
    · simp [signValue]
  rw [hcs] at key
  have hsign : ((-1 : ℂ) ^ ((n + 1) * k)) * (signValue (∑ r, pairParity c₁ c₂ D r).negOnePow : ℂ) *
      ((signValue (∑ r, carryParity c₁ c₂ D r).negOnePow : ℂ) *
        (signValue ((joinedIntegralExponent Gl c₁ c₂ S D D₁ D₂).negOnePow) : ℂ)) =
      (signValue (crossParity
            ((List.finRange a.length).map fun j =>
              ((c₁.gaugeData.variables ι).degree (a.get j).1, (S.posFst j : ℕ)))
            ((List.finRange c.length).map fun j =>
              ((c₂.gaugeData.variables ι).degree (c.get j).1, (S.posSnd j : ℕ)))).negOnePow : ℂ) *
        (signValue (pairKernelExponent (graphFst D) (graphSnd D) T₁).negOnePow : ℂ) := by
    have hev : Even (∑ r, (pairParity c₁ c₂ D r + carryParity c₁ c₂ D r +
        (seamCrossing S D r).first.1 * degreeTotal (seamCrossing S D r).second.2.toList)) :=
      Finset.even_sum _ fun r _ => even_crossing_parity Gl c₁ c₂ S D r
    rw [← signValue_natCast]
    simp only [← Complex.ofReal_mul, ← signValue_mul, ← Int.negOnePow_add]
    refine congrArg (fun u : ℤˣ => ((signValue u : ℝ) : ℂ)) ?_
    have hp := joinedParity n k K₁ K₂ (boundaryCount c₁.gaugeData a)
      (boundaryCount c₂.gaugeData c) T₁ T₂ D₁ D₂ (crossParity
            ((List.finRange a.length).map fun j =>
              ((c₁.gaugeData.variables ι).degree (a.get j).1, (S.posFst j : ℕ)))
            ((List.finRange c.length).map fun j =>
              ((c₂.gaugeData.variables ι).degree (c.get j).1, (S.posSnd j : ℕ))))
      (∑ r, (seamCrossing S D r).first.1 * degreeTotal (seamCrossing S D r).second.2.toList)
      (∑ j : Fin k, ((j : ℕ) : ℤ) * (crossDegree D j : ℤ)) eD₁ (by exact_mod_cast hDD)
    rw [Int.negOnePow_eq_iff] at hp ⊢
    have hdim :
        ((configurationDimension n K (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) :
          ℕ) : ℤ) = ((K₁ : ℤ) * (n + 1) + (boundaryCount c₁.gaugeData a : ℤ) * n) +
          ((K₂ : ℤ) * (n + 1) + (boundaryCount c₂.gaugeData c : ℤ) * n) := by
      have hK : K₁ + K₂ = K := by simpa using Fintype.card_congr S.bulk
      have hB : boundaryCount c₁.gaugeData a + boundaryCount c₂.gaugeData c =
          boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l := by
        simpa using Fintype.card_congr S.boundary
      simp only [configurationDimension, ← hK, ← hB]
      push_cast
      ring
    have hev' := hp.add hev
    simp only [joinedIntegralExponent, joinedExponent, pairKernelExponent,
      degreeTotal_frontRest hΓ₁, degreeTotal_frontRest hΓ₂, ← hT₁def, ← hT₂def, ← hD₁def, hdim,
      Finset.sum_add_distrib, configurationDimension] at hev' ⊢
    rw [even_iff_two_dvd, ← Nat.cast_ofNat (n := 2), ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hev' ⊢
    push_cast at hev' ⊢
    have htwo : (2 : ZMod 2) = 0 := rfl
    linear_combination (norm := ring_nf) hev'
    simp only [htwo, mul_zero, add_zero]
  simp only [signValue_mul, Complex.ofReal_mul] at key ⊢
  linear_combination ((-1 : ℂ) ^ ((n + 1) * k) *
      (graphConstant (graphFst D) * graphConstant (graphSnd D) *
        ((-1) ^ (n + 1) * Complex.I) ^ k * (-1) ^ k) *
      (signValue (∑ r, pairParity c₁ c₂ D r).negOnePow : ℂ)) * key +
    (graphConstant (graphFst D) * graphConstant (graphSnd D) *
        ((-1) ^ (n + 1) * Complex.I) ^ k * (-1) ^ k *
      (signValue (frontRestSign k (graphFst D)) : ℂ) *
      (signValue (frontRestSign k (graphSnd D)) : ℂ) * J) * hsign

end QuantisationTheory.BVBFV
