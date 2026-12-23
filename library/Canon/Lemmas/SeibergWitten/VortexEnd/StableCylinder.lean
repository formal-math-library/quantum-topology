/-
Multiple cylinders over an elliptic orbit with sheets of an end do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CylinderContinuation
import Canon.Lemmas.SeibergWitten.VortexEnd.Exponents
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetCoefficients

/-!
# Multiple cylinders do not move

The zeros near an elliptic orbit are described by monic polynomials `Q b`. If the limit contains the
cylinder over the orbit with multiplicity `k` the polynomials have factors `R b` near `X ^ k` on a
long part of the cylinder. Divided by the product of the other sheets the coefficients of `Q b`
continue those of `R b` to the ends of the cylinder, so these grow at most as fast as the product
decays. If no rate is possible for them between the two growths they are as small as the error.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_exponent_prod`: the exponent of the product of the
  sheets.
* `SeibergWitten.VortexEnd.exists_norm_coeff_le_of_cylinder`: the coefficients of the factors are
  small.
-/

open Complex Filter Polynomial Set StableMappingClass.Moduli Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

section Sheets

variable {τ φ S Λ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- **The exponent** of the product of the sheets. -/
theorem IsSheets.exists_exponent_prod (ha : IsSheets τ φ S a) (hτ : 0 < τ) {c : ℝ} (hc : 0 < c)
    (hΛ : ∀ b : ℂ, S < b.re → c * Real.exp (-(Λ * b.re)) ≤ ∏ i, ‖a i b‖) : ∃ w, 0 ≤ w ∧ w ≤ Λ ∧
      exp (w * τ * I) = exp (m * φ * I) ∧ ∃ c > 0, ∀ b : ℂ, S < b.re →
        c * Real.exp (-(w * b.re)) ≤ ∏ i, ‖a i b‖ := by
  obtain ⟨w, c', hw, hc', hwτ, h⟩ : ∃ (w : ℝ) (c' : ℂ), 0 ≤ w ∧ c' ≠ 0 ∧
      exp (w * τ * I) = exp (m * φ * I) ∧
        Tendsto (fun b => exp (w * b) * ∏ i, a i b) (comap re atTop) (𝓝 c') := by
    rcases m.eq_zero_or_pos with rfl | hm
    · exact ⟨0, 1, le_rfl, one_ne_zero, by simp, by simpa using tendsto_const_nhds⟩
    · obtain ⟨σ, hσ⟩ := ha.exists_apply_add
      have h0 : Tendsto (fun b => ∏ i, a i b) (comap re atTop) (𝓝 0) := by
        have h1 := tendsto_finsetProd Finset.univ fun i _ => ha.tendsto i
        rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow hm.ne'] at h1
      rcases exists_tendsto_exp_mul (φ := m * φ) (f := fun b => ∏ i, a i b) hτ one_pos
        (DifferentiableOn.fun_finsetProd fun i _ => ha.differentiableOn i) (fun b hb => by
          have h1 (i : Fin m) := hσ i b hb
          simp only [Nat.cast_one, one_mul, h1, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Equiv.prod_comp σ fun i => a i b]
          rw [← exp_nat_mul]
          push_cast
          ring_nf) h0 with h1 | ⟨w, p, c', hw, hc', hp, h⟩
      · have h2 := hΛ (S + 1 : ℝ) (by simp)
        rw [← norm_prod, h1 _ (by simp), norm_zero] at h2
        exact absurd h2 (not_le.2 (by positivity))
      · refine ⟨w, c', hw.le, hc', exp_eq_exp_iff_exists_int.2 ⟨p, ?_⟩, h⟩
        rw [Nat.cast_one, one_mul, sub_eq_iff_eq_add] at hp
        rw [← ofReal_mul, hp]
        push_cast
        ring
  have h0 : 0 < ‖c'‖ := norm_pos_iff.2 hc'
  obtain ⟨s, -, hs⟩ := (atTop_basis.comap re).eventually_iff.1
    ((h.norm.eventually_const_lt (half_lt_self h0)).and
      (h.norm.eventually_lt_const (lt_add_one ‖c'‖)))
  have hn (b : ℂ) : ‖exp (w * b) * ∏ i, a i b‖ = Real.exp (w * b.re) * ∏ i, ‖a i b‖ := by
    rw [norm_mul, norm_prod, norm_exp]
    simp
  have hwΛ : w ≤ Λ := by
    by_contra! h1
    have h2 : Tendsto (fun x => c * Real.exp ((w - Λ) * x)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.2 h1))).const_mul_atTop hc
    obtain ⟨x, hx, hxs, hxS⟩ := ((h2.eventually_gt_atTop (‖c'‖ + 1)).and
      ((eventually_ge_atTop s).and (eventually_gt_atTop S))).exists
    have h3 := (hs (x := x) (by simpa using hxs)).2
    rw [hn] at h3
    have h4 := mul_le_mul_of_nonneg_left (hΛ x (by simpa using hxS)) (Real.exp_pos (w * x)).le
    rw [mul_left_comm, ofReal_re, ← Real.exp_add, ← sub_eq_add_neg, ← sub_mul] at h4
    exact absurd (h4.trans_lt h3) hx.not_gt
  refine ⟨w, hw, hwΛ, hwτ, min (‖c'‖ / 2) (c * Real.exp (-((Λ - w) * s))), by positivity,
    fun b hb => ?_⟩
  rcases le_or_gt s b.re with h1 | h1
  · have h2 := (hs (x := b) h1).1
    rw [hn] at h2
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (∏ i, ‖a i b‖)]
    exact h2.le
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
      (le_trans ?_ (hΛ b hb))
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
    nlinarith

/-- The coefficients of a factor from those of a product. -/
private theorem norm_coeff_sub_div_le {R O P : ℂ[X]} {i : ℕ} {δ K M N : ℝ}
    (hM : ∀ l < i, ‖R.coeff l‖ ≤ M) (hN : ‖R.coeff i‖ ≤ N) (hK : ∀ l ≤ i, ‖P.coeff l‖ ≤ K)
    (hδ : ∀ l, ‖(O - P).coeff l‖ ≤ δ) (hP : P.coeff 0 ≠ 0) :
    ‖R.coeff i - (R * O).coeff i / P.coeff 0‖ ≤
      (δ * N + i * ((K + δ) * M)) / ‖P.coeff 0‖ := by
  have h1 : R.coeff i - (R * O).coeff i / P.coeff 0 = -((O - P).coeff 0 * R.coeff i +
      ∑ l ∈ Finset.range i, O.coeff (i - l) * R.coeff l) / P.coeff 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      coeff_sub, Nat.sub_self]
    simp only [mul_comm (R.coeff _)]
    field_simp
    ring
  have hO {l : ℕ} (hl : l ≤ i) : ‖O.coeff l‖ ≤ K + δ := by
    have h2 := norm_add_le (P.coeff l) ((O - P).coeff l)
    rw [coeff_sub, add_sub_cancel, ← coeff_sub] at h2
    exact h2.trans (add_le_add (hK l hl) (hδ l))
  rw [h1, norm_div, norm_neg]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul (hδ 0) hN (norm_nonneg _) ((norm_nonneg _).trans (hδ 0))
  · refine (norm_sum_le_of_le _ fun l hl => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [norm_mul]
    exact mul_le_mul (hO (Nat.sub_le _ _)) (hM l (Finset.mem_range.1 hl)) (norm_nonneg _)
      ((norm_nonneg _).trans (hO (Nat.sub_le i l)))

private theorem norm_coeff_zero_sheetPolynomial (b : ℂ) :
    ‖(sheetPolynomial 1 a b).coeff 0‖ = ∏ i, ‖a i b‖ := by
  simp [sheetPolynomial, coeff_zero_eq_eval_zero, eval_prod]

/-- The coefficients over the end, divided by the last coefficient of the sheets. -/
private theorem IsSheets.turns_div (ha : IsSheets τ φ S a) (hτ : 0 < τ) {c w η B : ℝ} (hc : 0 < c)
    (hA : ∀ b : ℂ, S < b.re → c * Real.exp (-(w * b.re)) ≤ ∏ i, ‖a i b‖) {i j k : ℕ}
    (hk : i + j = k) {Q : ℂ → ℂ[X]} (hQ : IsNearlyHolomorphic τ φ S η (k + m) Q)
    (hB : ∀ b : ℂ, S < b.re → ‖(Q b).coeff i‖ ≤ B) {b : ℂ} (hb : S < b.re) :
    Turns τ (exp (-((j * φ : ℝ) * I))) (B / c * Real.exp (w * b.re)) (η / c * Real.exp (w * b.re))
      (fun b => (Q b).coeff i / (sheetPolynomial 1 a b).coeff 0) b := by
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  obtain ⟨S', hS, hSb⟩ := exists_between hb
  have hn : c * Real.exp (-(w * b.re)) ≤ ‖(sheetPolynomial 1 a b).coeff 0‖ :=
    (hA b hb).trans_eq (norm_coeff_zero_sheetPolynomial b).symm
  have h0 : (sheetPolynomial 1 a b).coeff 0 ≠ 0 :=
    norm_pos_iff.1 ((by positivity : 0 < c * Real.exp (-(w * b.re))).trans_le hn)
  have hd : DifferentiableAt ℂ (fun b => (sheetPolynomial 1 a b).coeff 0) b := by
    simp only [sheetPolynomial, coeff_zero_eq_eval_zero, eval_prod, eval_sub, eval_X, eval_C,
      ofReal_one, one_mul, zero_sub]
    exact DifferentiableAt.fun_finsetProd fun i _ =>
      ((ha.differentiableOn i).differentiableAt (hU.mem_nhds hb)).neg
  have hdiv {z : ℂ} {t : ℝ} (hz : ‖z‖ ≤ t) :
      ‖z / (sheetPolynomial 1 a b).coeff 0‖ ≤ t / c * Real.exp (w * b.re) := by
    rw [norm_div]
    refine (div_le_div₀ ((norm_nonneg _).trans hz) hz (by positivity) hn).trans_eq ?_
    rw [Real.exp_neg]
    field_simp
  have hP := ha.isNearlyHolomorphic hτ hS
  have hAc : ContDiffAt ℝ 1 (fun b => (sheetPolynomial 1 a b).coeff 0) b :=
    (hP.contDiffOn 0).contDiffAt ((isOpen_lt continuous_const continuous_re).mem_nhds hSb)
  have hQc := (hQ.contDiffOn i).contDiffAt (hU.mem_nhds hb)
  refine ⟨?_, ?_, hdiv (hB b hb), ?_⟩
  · simp only [div_eq_mul_inv]
    exact hQc.mul (hAc.inv h0)
  · have h1 := hQ.coeff_add i b hb
    have h2 := hP.coeff_add 0 b hSb
    have h3 : exp ((k + m : ℕ) * φ * I) = exp (k * φ * I) * exp (m * φ * I) := by
      rw [← exp_add]
      push_cast
      ring_nf
    have h4 : exp (-((j * φ : ℝ) * I)) = exp (i * φ * I) / exp (k * φ * I) := by
      rw [← exp_sub, ← hk]
      push_cast
      ring_nf
    rw [Nat.cast_zero, zero_mul, zero_mul, exp_zero, one_mul] at h2
    rw [h3] at h1
    rw [← h2] at h0
    have h5 := left_ne_zero_of_mul h0
    rw [h4, ← h2]
    have h6 := exp_ne_zero (k * φ * I)
    have h7 := exp_ne_zero (m * φ * I)
    generalize exp (k * φ * I) = x at h1 h6 ⊢
    generalize exp (m * φ * I) = y at h1 h7 ⊢
    generalize exp (i * φ * I) = z at h1 ⊢
    field_simp
    linear_combination h1
  · have h1 := (wirtinger_mul (f := fun b => (Q b).coeff i)
      (g := fun b => ((sheetPolynomial 1 a b).coeff 0)⁻¹) (hQc.differentiableAt one_ne_zero)
        ((hAc.inv h0).differentiableAt one_ne_zero)).2
    have h2 : wirtingerBar (fun b => ((sheetPolynomial 1 a b).coeff 0)⁻¹) b = 0 :=
      (wirtinger_of_differentiableAt (hd.inv h0)).2
    rw [h2, mul_zero, add_zero, ← div_eq_mul_inv] at h1
    simp only [div_eq_mul_inv] at h1 ⊢
    rw [h1, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact hdiv (hQ.norm_wirtingerBar_le i b hb)

/-- **Continuations** of the coefficients of a factor over the end. -/
private theorem IsSheets.exists_turns_div (ha : IsSheets τ φ S a) (hτ : 0 < τ) {c w u T : ℝ}
    (hc : 0 < c) (hw : 0 ≤ w)
    (hA : ∀ b : ℂ, S < b.re → c * Real.exp (-(w * b.re)) ≤ ∏ i, ‖a i b‖) (hu : S < u) (hT : 0 ≤ T)
    {i j k : ℕ} (hk : i + j = k) : ∃ D, 0 ≤ D ∧ ∀ {η δ M N : ℝ} {Q : ℂ → ℂ[X]}, 0 ≤ η → 0 ≤ δ →
      δ ≤ 1 → 0 ≤ M → 0 ≤ N → IsNearlyHolomorphic τ φ S η (k + m) Q → ∃ B, ∀ b, u < b.re →
        Turns τ (exp (-((j * φ : ℝ) * I))) (B * Real.exp (w * b.re))
          (D * (η + δ * N + M) * Real.exp (w * b.re))
            (fun b => (Q b).coeff i / (sheetPolynomial 1 a b).coeff 0) b ∧
        ∀ R O : ℂ[X], ‖(Q b - R * O).coeff i‖ ≤ η →
          (∀ l, ‖(O - sheetPolynomial 1 a b).coeff l‖ ≤ δ) → (∀ l < i, ‖R.coeff l‖ ≤ M) →
            ‖R.coeff i‖ ≤ N → b.re < T →
              ‖R.coeff i - (Q b).coeff i / (sheetPolynomial 1 a b).coeff 0‖ ≤
                D * (η + δ * N + M) := by
  choose K hK using (ha.isNearlyHolomorphic hτ hu).exists_norm_le
  set K' := ∑ l ∈ Finset.range (i + 1), |K l|
  have hK' {l : ℕ} (hl : l ≤ i) : K l ≤ K' := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |K l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
  have hK0 : 0 ≤ K' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(1 + i * (K' + 1)) * (Real.exp (w * T) / c), by positivity,
    fun {η δ M N Q} hη hδ hδ1 hM hN hQ => ?_⟩
  have h1 {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ (1 + i * (K' + 1)) * (η + δ * N + M)) :
      x * (Real.exp (w * T) / c) ≤
        (1 + i * (K' + 1)) * (Real.exp (w * T) / c) * (η + δ * N + M) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h2 : 0 ≤ i * (K' + 1) * (η + δ * N + M) := by positivity
  have h3 : 0 ≤ δ * N := mul_nonneg hδ hN
  obtain ⟨B, hB⟩ := hQ.exists_norm_le i
  refine ⟨B / c, fun b hb => ⟨(ha.turns_div hτ hc hA hk hQ hB (hu.trans hb)).mono le_rfl ?_,
    fun R O hRO hO hRM hRN hbT => ?_⟩⟩
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 hη (by linarith))) (Real.exp_pos _).le
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hη
      (Real.one_le_exp (mul_nonneg hw hT))) hc.le
  · have h4 : c * Real.exp (-(w * T)) ≤ ‖(sheetPolynomial 1 a b).coeff 0‖ := by
      rw [norm_coeff_zero_sheetPolynomial]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left hbT.le hw))) hc.le).trans (hA b (hu.trans hb))
    have h5 : 0 < c * Real.exp (-(w * T)) := by positivity
    have h6 : 0 ≤ η + (δ * N + i * ((K' + δ) * M)) := by positivity
    have h7 : (Q b).coeff i = (Q b - R * O).coeff i + (R * O).coeff i := by simp
    rw [h7, add_div, sub_add_eq_sub_sub_swap]
    refine (norm_sub_le_of_le (norm_coeff_sub_div_le hRM hRN (fun l hl =>
      (hK l b hb).trans (hK' hl)) hO (norm_pos_iff.1 (h5.trans_le h4)))
        ((norm_div _ _).trans_le (div_le_div_of_nonneg_right hRO (norm_nonneg _)))).trans ?_
    rw [← add_div, add_comm]
    refine (div_le_div_of_nonneg_left h6 h5 h4).trans (le_trans (le_of_eq ?_) (h1 h6 ?_))
    · rw [Real.exp_neg]
      field_simp
    · have h8 : i * ((K' + δ) * M) ≤ i * (K' + 1) * (η + δ * N + M) := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
          (by linarith) hM (by positivity)
      linarith

end Sheets

/-- The rates of the deformations are not the exponents of the sheets at the two ends. -/
private theorem exists_gap {τ φ Λ Λ' w w' : ℝ} {j m m' : ℕ} (hτ : 0 < τ) (hj : 0 < j)
    (hφ : ∀ k : ℕ, 0 < k → exp (k * φ * I) ≠ 1) (hw : exp (w * τ * I) = exp (m * φ * I))
    (hwΛ : w ≤ Λ) (hw' : exp (w' * τ * I) = exp (m' * (-φ : ℝ) * I)) (hwΛ' : w' ≤ Λ')
    (hadd : ∀ μ : ℝ, exp (μ * τ * I) = exp (j * φ * I) → μ ≤ -Λ ∨ Λ' ≤ μ) : ∃ μ > 0, ∀ ν : ℝ,
      exp (ν * τ * I) = exp ((j * φ : ℝ) * I) → w' + μ ≤ ν ∨ ν ≤ -(w + μ) := by
  set d : ℕ → ℝ := fun n => ‖exp ((j + n : ℕ) * φ * I) - 1‖ / τ
  have hd (n : ℕ) : 0 < d n :=
    div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hφ _ (Nat.add_pos_left hj n)))) hτ
  refine ⟨min (d m) (d m'), lt_min (hd m) (hd m'), fun ν hν => ?_⟩
  rw [ofReal_mul, ofReal_natCast] at hν
  rcases hadd ν hν with h | h
  · have h1 : d m ≤ |ν + w| := norm_sub_one_div_le_abs hτ (by
      rw [ofReal_add, add_mul, add_mul, exp_add, hν, hw, ← exp_add]
      push_cast
      ring_nf)
    rw [abs_of_nonpos (by linarith)] at h1
    exact Or.inr (by linarith [min_le_left (d m) (d m')])
  · have h1 : d m' ≤ |ν - w'| := norm_sub_one_div_le_abs hτ (by
      rw [ofReal_sub, sub_mul, sub_mul, exp_sub, hν, hw', ← exp_sub]
      push_cast
      ring_nf)
    rw [abs_of_nonneg (by linarith)] at h1
    exact Or.inl (by linarith [min_le_right (d m) (d m')])

/-- **Multiple cylinders do not move**, if no rates are possible for their deformations. -/
theorem exists_norm_coeff_le_of_cylinder {τ φ S Λ Λ' : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ}
    {a' : Fin q' → ℂ → ℂ} (hτ : 0 < τ) (ha : IsSheets τ φ S a) (ha' : IsSheets τ (-φ) S a')
    (hΛ : ∃ c > 0, ∀ b : ℂ, S < b.re → c * Real.exp (-(Λ * b.re)) ≤ ∏ i, ‖a i b‖ ∧
      c * Real.exp (-(Λ' * b.re)) ≤ ∏ i, ‖a' i b‖) (hφ : ∀ k : ℕ, 0 < k → exp (k * φ * I) ≠ 1)
    (hadd : ∀ (j : ℕ) (μ : ℝ), 0 < j → j ≤ k → exp (μ * τ * I) = exp (j * φ * I) →
      μ ≤ -Λ ∨ Λ' ≤ μ) : ∃ C δ₀, 0 < C ∧ 0 < δ₀ ∧ ∀ (R Q Q' : ℂ → ℂ[X]) (η : ℝ), 0 ≤ η → η ≤ δ₀ →
      (∀ b : ℂ, |b.re| < S + 1 → (R b).Monic ∧ (R b).natDegree = k ∧ ∀ j < k,
        ‖(R b).coeff j‖ ≤ δ₀ ∧ ‖wirtingerBar (fun b => (R b).coeff j) b‖ ≤ η ∧
          (R (b + τ * I)).coeff j * exp (k * φ * I) = exp (j * φ * I) * (R b).coeff j) →
      (∀ j, ContDiffOn ℝ 1 (fun b => (R b).coeff j) {b | |b.re| < S + 1}) →
      IsNearlyHolomorphic τ φ S η (k + q) Q → IsNearlyHolomorphic τ (-φ) S η (k + q') Q' →
      (∀ b : ℂ, S < b.re → b.re < S + 1 → ∃ O O' : ℂ[X], ∀ j, ‖(Q b - R b * O).coeff j‖ ≤ η ∧
        ‖(Q' b - R (-b) * O').coeff j‖ ≤ η ∧ ‖(O - sheetPolynomial 1 a b).coeff j‖ ≤ δ₀ ∧
          ‖(O' - sheetPolynomial 1 a' b).coeff j‖ ≤ δ₀) →
      ∀ b : ℂ, |b.re| < S + 1 → ∀ j < k, ‖(R b).coeff j‖ ≤ C * η := by
  obtain ⟨c, hc, hcΛ⟩ := hΛ
  obtain ⟨w, hw, hwΛ, hwτ, c₁, hc₁, hA⟩ :=
    ha.exists_exponent_prod hτ hc fun b hb => (hcΛ b hb).1
  obtain ⟨w', hw', hwΛ', hwτ', c₂, hc₂, hA'⟩ :=
    ha'.exists_exponent_prod hτ hc fun b hb => (hcΛ b hb).2
  rcases le_or_gt (S + 1) 0 with hS | hS
  · exact ⟨1, 1, one_pos, one_pos, fun R Q Q' η _ _ _ _ _ _ _ b hb =>
      absurd (hb.trans_le hS) (abs_nonneg _).not_gt⟩
  obtain ⟨u, hu, huT⟩ := exists_between (max_lt (lt_add_one S) hS)
  obtain ⟨huS, hu0⟩ := max_lt_iff.1 hu
  -- the constants for each coefficient
  choose μ hμ hgap using fun i : Fin k => exists_gap (j := k - i) hτ (by omega) hφ hwτ hwΛ hwτ' hwΛ'
    fun μ => hadd (k - i) μ (by omega) (by omega)
  choose C hC using fun i : Fin k => exists_norm_le_of_ends (u := u) (T := S + 1) hτ hw hw' (hμ i)
    (hgap i) (by linarith) huT
  choose D hD0 hD using fun i : Fin k => ha.exists_turns_div (i := i) (j := k - i) (k := k) hτ
    hc₁ hw hA huS hS.le (by omega)
  choose D' hD0' hD' using fun i : Fin k => ha'.exists_turns_div (i := i) (j := k - i) (k := k) hτ
    hc₂ hw' hA' huS hS.le (by omega)
  set E : ℝ := 1 + ∑ i, |C i| * (D i + D' i + 1)
  have hE0 : 0 ≤ ∑ i, |C i| * (D i + D' i + 1) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (by linarith [hD0 i, hD0' i])
  have hE1 : 1 ≤ E := le_add_of_nonneg_right hE0
  have hE (i : Fin k) : |C i| * (D i + D' i + 1) ≤ E := (Finset.single_le_sum
    (f := fun i => |C i| * (D i + D' i + 1)) (fun i _ => mul_nonneg (abs_nonneg _)
      (by linarith [hD0 i, hD0' i])) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  set δ₀ : ℝ := min 1 (1 / (2 * E))
  have hδ0 : 0 < δ₀ := by positivity
  refine ⟨(4 * E) ^ k, δ₀, by positivity, hδ0, fun R Q Q' η hη _ hR hRc hQ hQ' hO => ?_⟩
  have hU : IsOpen {b : ℂ | |b.re| < S + 1} := isOpen_lt (by fun_prop) continuous_const
  -- one coefficient
  have key (i : Fin k) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
      (hRM : ∀ b : ℂ, |b.re| < S + 1 → ∀ l < (i : ℕ), ‖(R b).coeff l‖ ≤ M)
      (hRN : ∀ b : ℂ, |b.re| < S + 1 → ‖(R b).coeff i‖ ≤ N) (b : ℂ) (hb : |b.re| < S + 1) :
      ‖(R b).coeff i‖ ≤ E * (η + δ₀ * N + M) := by
    obtain ⟨B, hB⟩ := hD i hη hδ0.le (min_le_left _ _) hM hN hQ
    obtain ⟨B', hB'⟩ := hD' i hη hδ0.le (min_le_left _ _) hM hN hQ'
    have h0 : 0 ≤ η + δ₀ * N + M := by positivity
    have h1 : 0 ≤ D i * (η + δ₀ * N + M) := mul_nonneg (hD0 i) h0
    have h1' : 0 ≤ D' i * (η + δ₀ * N + M) := mul_nonneg (hD0' i) h0
    have h2 : (D i + D' i + 1) * (η + δ₀ * N + M) =
      D i * (η + δ₀ * N + M) + D' i * (η + δ₀ * N + M) + (η + δ₀ * N + M) := by ring
    have h3 : 0 ≤ δ₀ * N := by positivity
    refine (hC i (κ := (D i + D' i + 1) * (η + δ₀ * N + M)) (B := max N (max B B'))
      (r := fun b => (R b).coeff i) (g := fun b => (Q b).coeff i / (sheetPolynomial 1 a b).coeff 0)
      (g' := fun b => (Q' b).coeff i / (sheetPolynomial 1 a' b).coeff 0) (fun b hb => ?_)
        (fun b hb => ⟨(hB b hb).1.mono ?_ ?_, fun hbT => ?_⟩) (fun b hb => ⟨?_, fun hbT => ?_⟩)
          b hb).trans ?_
    · refine ⟨(hRc i).contDiffAt (hU.mem_nhds hb), ?_, (hRN b hb).trans (le_max_left _ _),
        ((hR b hb).2.2 i i.2).2.1.trans (by linarith)⟩
      have h4 : exp (-(((k - i : ℕ) * φ : ℝ) * I)) = exp (i * φ * I) / exp (k * φ * I) := by
        rw [← exp_sub, Nat.cast_sub i.2.le]
        push_cast
        ring_nf
      rw [h4, div_mul_eq_mul_div, ← ((hR b hb).2.2 i i.2).2.2,
        mul_div_cancel_right₀ _ (exp_ne_zero _)]
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · have hb' : |b.re| < S + 1 := abs_lt.2 ⟨by linarith, hbT⟩
      obtain ⟨O, O', hO⟩ := hO b (huS.trans hb) hbT
      exact ((hB b hb).2 (R b) O (hO i).1 (fun l => (hO l).2.2.1) (hRM b hb') (hRN b hb')
        hbT).trans (by linarith)
    · have h4 := (hB' b hb).1
      rw [mul_neg, ofReal_neg, neg_mul, neg_neg] at h4
      exact h4.mono (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_pos _).le) (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · have hb' : |(-b).re| < S + 1 := abs_lt.2 ⟨by simpa using hbT, by rw [neg_re]; linarith⟩
      obtain ⟨O, O', hO⟩ := hO b (huS.trans hb) hbT
      exact ((hB' b hb).2 (R (-b)) O' (hO i).2.1 (fun l => (hO l).2.2.2) (hRM _ hb') (hRN _ hb')
        hbT).trans (by linarith)
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hE i)) h0
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hD0 i, hD0' i])
  have hEδ : E * δ₀ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans hE1)).trans_eq ?_
    field_simp
  have h4E : 1 ≤ 4 * E := by linarith
  -- go up from the last coefficient
  have hind (i : ℕ) : i < k → ∀ b : ℂ, |b.re| < S + 1 →
      ‖(R b).coeff i‖ ≤ (4 * E) ^ (i + 1) * η := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi b hb
      have h1 : η ≤ (4 * E) ^ i * η := le_mul_of_one_le_left hη (one_le_pow₀ h4E)
      refine (le_two_mul_of_forall (ι := {b : ℂ // |b.re| < S + 1}) (F := fun b => ‖(R b).coeff i‖)
        (K := E * (η + (4 * E) ^ i * η)) ⟨δ₀, ?_⟩ (fun N hN b => ?_) ⟨b, hb⟩).trans ?_
      · rintro _ ⟨b, rfl⟩
        exact ((hR b b.2).2.2 i hi).1
      · have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN b)
        have h2 := key ⟨i, hi⟩ (hη.trans h1) hN0 (fun b hb l hl =>
          (ih l hl (hl.trans hi) b hb).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ h4E hl) hη)) (fun b hb => hN ⟨b, hb⟩) b b.2
        linarith [mul_le_mul_of_nonneg_right hEδ hN0]
      · rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hE1)]
  exact fun b hb j hj => (hind j hj b hb).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h4E hj) hη)

end SeibergWitten.VortexEnd
