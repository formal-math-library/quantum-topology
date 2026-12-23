/-
The polynomials of the sheets of an end are nearly holomorphic.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NearlyHolomorphic
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange

/-!
# The coefficients of the polynomials of the sheets

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_le_const`: the sheets are bounded.
* `SeibergWitten.VortexEnd.IsSheets.isNearlyHolomorphic`: the coefficients of their polynomials are
  holomorphic, bounded, and turn with the fibres.
-/

open Complex Filter Polynomial Set StableMappingClass.Moduli

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The coefficients of a polynomial with given roots. -/
theorem coeff_prod_X_sub_C (u : Fin m → ℂ) {j : ℕ} (hj : j ≤ m) :
    (∏ i, (X - C (u i))).coeff j =
      ∑ J ∈ Finset.univ.powersetCard (m - j), ∏ i ∈ J, -u i := by
  simp only [sub_eq_add_neg, ← C_neg]
  rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hj), Finset.card_univ, Fintype.card_fin]

/-- The sheets are bounded away from the boundary of their domain. -/
theorem IsSheets.exists_norm_le_const (ha : IsSheets τ φ S a) (hτ : 0 < τ) {S' : ℝ} (hS : S < S') :
    ∃ R, ∀ i b, S' < b.re → ‖a i b‖ ≤ R := by
  have ho : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have h1 : ∀ᶠ b in comap re atTop, ∀ i, ‖a i b‖ < 1 := eventually_all.2 fun i =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (ha.tendsto i)).eventually_lt_const one_pos
  obtain ⟨s, -, h2⟩ := (atTop_basis.comap re).eventually_iff.1 h1
  let f (p : ℝ × ℝ) : ℝ := ∑ i, ‖a i (p.1 + p.2 * I)‖
  have hf : ContinuousOn f (Icc S' s ×ˢ Icc 0 τ) := by
    refine continuousOn_finsetSum _ fun i _ => ((ha.differentiableOn i).continuousOn.comp
      (by fun_prop) fun p hp => ?_).norm
    simpa using hS.trans_le hp.1.1
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine ⟨max 1 R, fun i b hb => ?_⟩
  rcases le_or_gt s b.re with h | h
  · exact (h2 h i).le.trans (le_max_left _ _)
  · obtain ⟨σ, hσ⟩ := ha.exists_apply_add
    have hper : Function.Periodic (fun t : ℝ => f (b.re, t)) τ := fun t => by
      have h3 (i : Fin m) : ‖a i (b.re + (t + τ : ℝ) * I)‖ = ‖a (σ i) (b.re + t * I)‖ := by
        have h4 : (b.re + (t + τ : ℝ) * I : ℂ) = b.re + t * I + τ * I := by push_cast; ring
        rw [h4, hσ i _ (by simpa using hS.trans hb), norm_mul, ← neg_mul, ← ofReal_neg,
          norm_exp_ofReal_mul_I, one_mul]
      simp only [f, h3]
      exact Equiv.sum_comp σ fun i => ‖a i (b.re + t * I)‖
    obtain ⟨t, ht, hft⟩ := hper.exists_mem_Ico₀ hτ b.im
    have h3 := hR (b.re, t) ⟨⟨hb.le, h.le⟩, ht.1, ht.2.le⟩
    rw [← hft, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h3
    refine le_trans ?_ (h3.trans (le_max_right _ _))
    have h4 := Finset.single_le_sum (f := fun i => ‖a i (b.re + b.im * I)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    simpa only [re_add_im] using h4

/-- **The polynomials of the sheets** are nearly holomorphic. -/
theorem IsSheets.isNearlyHolomorphic (ha : IsSheets τ φ S a) (hτ : 0 < τ) {S' : ℝ} (hS : S < S') :
    IsNearlyHolomorphic τ φ S' 0 m (sheetPolynomial 1 a) := by
  have ho : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have hP (b : ℂ) : sheetPolynomial 1 a b = ∏ i, (X - C (a i b)) := by
    simp [sheetPolynomial]
  have hd (j : ℕ) :
      DifferentiableOn ℂ (fun b => (sheetPolynomial 1 a b).coeff j) {b | S < b.re} := by
    rcases le_or_gt j m with hj | hj
    · simp only [hP, coeff_prod_X_sub_C _ hj]
      exact DifferentiableOn.fun_sum fun J _ => DifferentiableOn.fun_finsetProd fun i _ =>
        (ha.differentiableOn i).neg
    · refine (differentiableOn_const 0).congr fun b _ => coeff_eq_zero_of_natDegree_lt ?_
      rwa [(monic_sheetPolynomial 1 a b).2]
  refine ⟨fun b _ => monic_sheetPolynomial 1 a b, fun j => ?_, fun j b hb => ?_, fun j b hb => ?_,
    fun j => ?_⟩
  · exact (((hd j).contDiffOn ho).restrict_scalars ℝ).mono fun b hb => hS.trans hb
  · rcases le_or_gt j m with hj | hj
    · obtain ⟨σ, hσ⟩ := ha.exists_apply_add
      have h1 : sheetPolynomial 1 a (b + τ * I) = ∏ i, (X - C (exp (-(φ * I)) * a i b)) := by
        rw [hP, ← Equiv.prod_comp σ fun i => X - C (exp (-(φ * I)) * a i b)]
        exact Finset.prod_congr rfl fun i _ => by rw [hσ i b (hS.trans hb)]
      have h2 : (sheetPolynomial 1 a (b + τ * I)).coeff j =
          exp (-(φ * I)) ^ (m - j) * (sheetPolynomial 1 a b).coeff j := by
        rw [h1, hP, coeff_prod_X_sub_C _ hj, coeff_prod_X_sub_C _ hj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        simp only [← mul_neg, Finset.prod_mul_distrib, Finset.prod_const,
          (Finset.mem_powersetCard.1 hJ).2]
      rw [h2, ← exp_nat_mul, mul_right_comm, ← exp_add, Nat.cast_sub hj]
      ring_nf
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, zero_mul, mul_zero]
      all_goals rwa [(monic_sheetPolynomial 1 a _).2]
  · rw [(wirtinger_of_differentiableAt ((hd j).differentiableAt (ho.mem_nhds (hS.trans hb)))).2,
      norm_zero]
  · obtain ⟨R, hR⟩ := ha.exists_norm_le_const hτ hS
    rcases le_or_gt j m with hj | hj
    · refine ⟨∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - j), ∏ _i ∈ J, R,
        fun b hb => ?_⟩
      rw [hP, coeff_prod_X_sub_C _ hj]
      refine norm_sum_le_of_le _ fun J _ => ?_
      rw [norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ =>
        (norm_neg _).trans_le (hR i b hb)
    · refine ⟨0, fun b _ => ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (by rwa [(monic_sheetPolynomial 1 a b).2]), norm_zero]

end SeibergWitten.VortexEnd
