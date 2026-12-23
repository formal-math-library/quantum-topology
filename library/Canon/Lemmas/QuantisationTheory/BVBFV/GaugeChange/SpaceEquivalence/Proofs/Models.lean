/-
The constants of an exact change in the two models.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.ClusterBound
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Factor
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Proofs.Segment
import Canon.Lemmas.QuantisationTheory.BVBFV.FramingGroup

/-!
# The constants of the two models

The constant of the transport along an exact change of the propagator is one in BF theory and a
framing series in split Chern–Simons theory.

## Main results

* `QuantisationTheory.BVBFV.exists_mem_constants_sumsTo`
-/

open scoped Manifold ContDiff Classical Polynomial
open Manifold BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}

omit [Fintype ι] in
/-- Both models have cubic interactions. -/
theorem arity_eq_three_of_isBFOrSplitChernSimons (h : IsBFOrSplitChernSimons V S C)
    (P : PolarisedManifold (m + 1)) (t : (V P).Monomial) : (V P).arity t = 3 := by
  cases h <;> rfl

omit [Fintype ι] in
/-- The constant of the segment is in the constants of the model. -/
theorem exists_mem_constants_sumsTo (h : IsBFOrSplitChernSimons V S C)
    {G : GaugeData (m + 1) P.M P.N}
    {η : ℝ → P.PairForm (m + 1)} (hG : ∀ t, IsStokesGaugeData P { G with eta := η t })
    {lam : P.PairForm m} (hlam : IsSmoothOnTwoPoints P lam)
    {k E : PowerSeries (LaurentPolynomial ℂ)[X]} {z : StateRing}
    (hk : ∀ t : ℝ, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) k =
      closedClusterSeries (V P) { G with eta := η t } lam)
    (hE : timeDeriv E = -k * E) (hE₀ : evalTime 0 E = 1) (hE₁ : evalTime 1 E = z) :
    HasOrderBound 0 z ∧ ∃ w : LaurentSeries ℂ, Union.SumsTo z w ∧ w ∈ framingConstants ∧
      ∀ z₀ ∈ framingConstants, (C = signConstants → z₀ = 1) → w * z₀⁻¹ ∈ C := by
  have hcubic := arity_eq_three_of_isBFOrSplitChernSimons h P
  have hk₀ : PowerSeries.constantCoeff k = 0 := by
    have h0 : PowerSeries.C (PowerSeries.constantCoeff k) = 0 :=
      eq_of_evalTime_eq fun r => PowerSeries.ext fun j => by
        rw [map_zero, map_zero, coeff_evalTime, PowerSeries.coeff_C]
        split
        · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_evalTime,
            ← map_natCast (algebraMap ℝ (LaurentPolynomial ℂ)), hk]
          simp [closedClusterSeries]
        · exact Polynomial.eval_zero
    simpa using congrArg PowerSeries.constantCoeff h0
  have hbound := hasOrderBound_evalTime_factor
    (le_two_mul_of_coeff_timeSeries_ne_zero hcubic lam hk) hk₀ hE hE₀ 1
  rw [Nat.cast_one, hE₁] at hbound
  refine ⟨hbound, ?_⟩
  have : CharZero (LaurentPolynomial ℂ) :=
    charZero_of_injective_ringHom (algebraMap ℂ _).injective
  have : IsAddTorsionFree (LaurentPolynomial ℂ) := IsAddTorsionFree.of_isDomain_charZero
  have hz₀ : PowerSeries.constantCoeff z = 1 := by
    rw [← hE₁, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalTime,
      Polynomial.eq_C_of_derivative_eq_zero (p := PowerSeries.coeff 0 E) ?_, Polynomial.eval_C,
      Polynomial.coeff_zero_eq_eval_zero, ← coeff_evalTime, hE₀,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
    rw [← coeff_timeDeriv, hE, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_neg,
      hk₀, neg_zero, zero_mul]
  obtain ⟨w, hw, hw₀, hzw⟩ := exists_framing_value hbound hz₀
  refine ⟨w, hzw, hw, fun z₀ hz hone => ?_⟩
  cases h with
  | @bf _ _ _ hn 𝔤 _ _ b htr =>
    have hk' : k = 0 := eq_of_evalTime_eq fun r => by
      rw [map_zero, ← map_natCast (algebraMap ℝ (LaurentPolynomial ℂ)), hk,
        closedClusterSeries_bf b (hG r) hlam rfl]
    have hz1 : z = 1 := hE₁ ▸ evalTime_factor_eq_one hk' hE hE₀ 1
    have hw1 : w = 1 := by
      ext e
      rw [(hzw e).2, hz1]
      exact ((Union.sumsTo_intCast 1 e).2.trans (finsum_congr fun K => by simp)).symm.trans
        (by simp)
    rw [hw1, hone rfl, inv_one, mul_one]
    exact Or.inl rfl
  | @splitChernSimons => exact mul_mem_framingConstants hw (inv_mem_framingConstants hz)

end QuantisationTheory.BVBFV

end
