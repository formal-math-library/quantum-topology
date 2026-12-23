/-
The grading of the series of closed clusters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClusterTimeSeries

/-!
# The order of closed clusters

In a closed graph of cubic vertices all insertions are joined, so the vertices are twice the power
of `ħ`.  So this holds in the series of closed clusters and in its polynomial form along a family
of propagators.

## Main results

* `QuantisationTheory.BVBFV.two_mul_eq_of_coeff_closedClusterSeries_ne_zero`: the grading.
* `QuantisationTheory.BVBFV.le_two_mul_of_coeff_timeSeries_ne_zero`: in the polynomial form.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- **The vertices of a closed cubic cluster are twice the power of `ħ`.** -/
theorem two_mul_eq_of_coeff_closedClusterSeries_ne_zero (hcubic : ∀ t, V.arity t = 3)
    (lam : P.PairForm q) {K : ℕ} {e : ℤ}
    (he : (PowerSeries.coeff K (closedClusterSeries V G lam)).coeff e ≠ 0) :
    2 * e = (K : ℤ) := by
  classical
  rw [closedClusterSeries, PowerSeries.coeff_mk] at he
  split_ifs at he with hK
  swap
  · simp at he
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, closedClusterSum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul he)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hτ
  obtain ⟨Γ, hΓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  have hexp := (ite_ne_right_iff.1 hne).1
  obtain ⟨hjoin, -, -⟩ := (Finset.mem_filter.1 hΓ).2
  have hleft : ∀ h, ∃ h', Γ h = Sum.inl h' ∧ Γ h' = Sum.inl h ∧ h' ≠ h := fun h => by
    rcases hh : Γ h with h' | a
    · obtain ⟨hback, hcan, -⟩ := hjoin h h' hh
      refine ⟨h', rfl, hback, fun heq => ?_⟩
      subst heq
      rcases hcan with ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩ <;> rw [h₁] at h₂ <;> cases h₂
    · exact a.elim0
  choose partner hp hback hne' using hleft
  have h0 : ∑ _h : HalfEdge V G τ [], (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun h _ => partner h) (fun h _ => by decide)
      (fun h _ _ => hne' h) (fun _ _ => Finset.mem_univ _) fun h _ =>
      Sum.inl_injective ((hp (partner h)).symm.trans (hback h))
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even, Finset.card_univ] at h0
  obtain ⟨c, hc⟩ := h0
  have hblocks : ∀ b : Fin (boundaryCount G ([] : List (G.variables ι).Point)), False := fun b =>
    absurd b.isLt (by simp [boundaryCount, boundaryPositions])
  have hcard : Fintype.card (HalfEdge V G τ []) = 3 * (K - 2 + 2) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp [hcubic, Finset.sum_eq_zero fun b _ => (hblocks b).elim, Nat.mul_comm]
  have hedge : edgeCount V G τ [] Γ = c := by
    rw [edgeCount, Finset.filter_true_of_mem fun h _ => by simp [hp h], Finset.card_univ, hc]
    omega
  have hsum : (∑ b, ((blockAt G ([] : List (G.variables ι).Point) b).2.length : ℤ)) = 0 :=
    Finset.sum_eq_zero fun b _ => (hblocks b).elim
  rw [graphExponent, hedge, hsum] at hexp
  omega

/-- **The polynomial form has the bound.** -/
theorem le_two_mul_of_coeff_timeSeries_ne_zero (hcubic : ∀ t, V.arity t = 3) (lam : P.PairForm q)
    {k : PowerSeries (LaurentPolynomial ℂ)[X]} {η : ℝ → P.PairForm n}
    (hk : ∀ t : ℝ, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) k =
      closedClusterSeries V { G with eta := η t } lam) (K m : ℕ) (e : ℤ)
    (he : ((PowerSeries.coeff K k).coeff m).coeff e ≠ 0) : (K : ℤ) ≤ 2 * e := by
  by_contra hlt
  refine he ?_
  set p := PowerSeries.coeff K k
  let pe : ℂ[X] := ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).coeff e)
  have hpe : ∀ i, pe.coeff i = (p.coeff i).coeff e := fun i => by
    simp only [pe, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    split
    · rfl
    · next hi => simp [Polynomial.notMem_support_iff.1 hi]
  have hroot : pe = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (f := fun r : ℕ => (r : ℂ)) Nat.cast_injective fun r => ?_)
    have h0 : (Polynomial.eval (r : LaurentPolynomial ℂ) p).coeff e = 0 := by
      by_contra hne
      rw [← coeff_evalTime, ← map_natCast (algebraMap ℝ (LaurentPolynomial ℂ)), hk] at hne
      have := two_mul_eq_of_coeff_closedClusterSeries_ne_zero hcubic lam hne
      omega
    show pe.eval (r : ℂ) = 0
    rw [Polynomial.eval_eq_sum, Polynomial.sum, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] at h0
    refine Eq.trans ?_ h0
    simp only [pe, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul', ← nsmul_eq_mul',
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  rw [← hpe, hroot, Polynomial.coeff_zero]

end QuantisationTheory.BVBFV

end
