/-
The coefficients of the Feynman series as regular functionals of the fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.GraphTerm

/-!
# Coefficients of the Feynman series on fields of given words

At a given number of bulk vertices and a given power of `ħ` the Feynman series on residual
variables followed by fields is a finite sum over monomials and graphs, the same for all form
degrees and values of the fields.  So each coefficient is a sum of terms with one field at
each point, hence a regular functional of the fields.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.hasLogTerms_coeff_feynmanState`
* `QuantisationTheory.BVBFV.GluedRegular.exists_finset_coeff_feynmanState_eq_zero`
* `QuantisationTheory.BVBFV.isLogSum_coeff_feynmanState`
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

open Classical in
/-- A coefficient of the Feynman series on fields in any form degrees, as a sum over the graphs on
given fields of the same words. -/
theorem GluedRegular.coeff_feynmanState_fieldList {n : ℕ} {P : PolarisedManifold n} {ι : Type}
    (V : Interaction n P.M ι) (W : ResidualSpace P) {k : ℕ} {c : Fin k → WordKind ι}
    (K : ℕ) (e : ℤ) (r : List ((Bool × ι × W.Res) × ℝ))
    (β₀ : ∀ a, KindForms n P.N W.gaugeData.aPart ((c a).inDegree ((0 : Fin k → ℕ) a)))
    (q : Fin k → ℕ) (β : ∀ a, KindForms n P.N W.gaugeData.aPart ((c a).inDegree (q a))) :
    (PowerSeries.coeff K (feynmanState V W.gaugeData P.orientation P.boundaryOrientation
        (fieldList W.gaugeData r c q β))).coeff e = (K.factorial : ℂ)⁻¹ *
      ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V W.gaugeData τ (fieldList W.gaugeData r c 0 β₀)),
          (if graphExponent Γ = e then graphConstant Γ else 0) *
            configurationIntegral P.orientation P.boundaryOrientation
              (graphIntegrand V W.gaugeData τ (fieldList W.gaugeData r c q β)
                (fieldTransport β₀ β Γ)) := by
  simp only [coeff_feynmanState, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum,
    Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => (Finset.sum_equiv (fieldTransport β₀ β)
    (fun Γ => ?_) fun Γ _ => ?_).symm)
  · simp [isGraph_fieldTransport (G := W.gaugeData) β₀ β Γ]
  · obtain ⟨hprod, hlen⟩ := prod_blockConstant_relabel (n := n) (G := W.gaugeData)
      (boundaryPositions_fieldList (r := r) β₀ β) (block_fieldList_eq (r := r) β₀ β)
    rw [graphWeight_eq, coeff_hbarMonomial_apply, graphExponent, graphExponent, graphConstant,
      graphConstant, edgeCount_graphTransport, hprod, hlen]
    split_ifs <;> simp

/-- **Finitely many powers of `ħ`** occur at a given order, for fields of given words. -/
theorem GluedRegular.exists_finset_coeff_feynmanState_eq_zero {n : ℕ} {P : PolarisedManifold n}
    {ι : Type} (V : Interaction n P.M ι) (W : ResidualSpace P) {k : ℕ} (c : Fin k → WordKind ι)
    (K : ℕ) (r : List ((Bool × ι × W.Res) × ℝ)) :
    ∃ S : Finset ℤ, ∀ e ∉ S, ∀ (q : Fin k → ℕ)
      (β : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q a))),
      (PowerSeries.coeff K (feynmanState V W.gaugeData P.orientation P.boundaryOrientation
        (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e = 0 := by
  classical
  let β₀ : ∀ a, KindForms n P.N W.gaugeData.aPart ((c a).inDegree ((0 : Fin k → ℕ) a)) :=
    fun _ => 0
  refine ⟨Finset.univ.biUnion fun τ : Fin K → V.Monomial => (Finset.univ.filter
    (IsGraph V W.gaugeData τ (fieldList W.gaugeData r c 0 β₀))).image graphExponent,
    fun e he q β => (coeff_feynmanState_fieldList V W K e r β₀ q β).trans ?_⟩
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ hΓ => ?_)
  rw [if_neg fun h => he (Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _,
    Finset.mem_image.2 ⟨Γ, hΓ, h⟩⟩), zero_mul]

open Classical in
/-- **The coefficients of the Feynman series are sums of terms with one field at each point.** -/
theorem GluedRegular.hasLogTerms_coeff_feynmanState {n : ℕ} {P : PolarisedManifold n} {ι : Type}
    (hn : 1 ≤ n) (V : Interaction n P.M ι) (W : ResidualSpace P) {k : ℕ} (c : Fin k → WordKind ι)
    (K : ℕ) (e : ℤ) (r : List ((Bool × ι × W.Res) × ℝ)) :
    GluedRegular.HasLogTerms P.boundaryOrientation c fun q β =>
      (PowerSeries.coeff K (feynmanState V W.gaugeData P.orientation P.boundaryOrientation
        (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e := by
  let β₀ : ∀ a, KindForms n P.N W.gaugeData.aPart ((c a).inDegree ((0 : Fin k → ℕ) a)) :=
    fun _ => 0
  refine cast (congrArg _ (funext fun q => funext fun β =>
    (coeff_feynmanState_fieldList V W K e r β₀ q β).symm)) ?_
  exact HasLogTerms.const_mul (hasLogTerms_finsetSum _ fun τ _ =>
    hasLogTerms_finsetSum _ fun Γ hΓ => HasLogTerms.const_mul
      (hasLogTerms_graph (W := W) β₀ hn (Finset.mem_filter.1 hΓ).2) _) _

/-- **The coefficients of the Feynman series are regular functionals of the fields.** -/
theorem isLogSum_coeff_feynmanState {n : ℕ} {P : PolarisedManifold n} {ι : Type}
    (hn : 1 ≤ n) (V : Interaction n P.M ι) (W : ResidualSpace P) {k : ℕ} (c : Fin k → WordKind ι)
    (K : ℕ) (e : ℤ) (r : List ((Bool × ι × W.Res) × ℝ)) :
    IsLogSum P.boundaryOrientation c fun q β =>
      (PowerSeries.coeff K (feynmanState V W.gaugeData P.orientation P.boundaryOrientation
        (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e :=
  (GluedRegular.hasLogTerms_coeff_feynmanState hn V W c K e r).isLogSum

end QuantisationTheory.BVBFV

end
