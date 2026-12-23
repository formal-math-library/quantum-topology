/-
Sheets near a multiple core.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StableCylinder
import Canon.Lemmas.SeibergWitten.VortexEnd.StableSheets

/-!
# Sheets near a multiple core

The sheets of an end and several copies of the core are again the sheets of an end. So polynomials
with nearly holomorphic coefficients that have their roots near them at the beginning of the end do
so everywhere.

## Main results

* `SeibergWitten.VortexEnd.exists_norm_sub_le_of_strip`: the roots over an end.
* `SeibergWitten.VortexEnd.exists_norm_coeff_le_of_ends`: the lower coefficients between two ends.
-/

open Complex Polynomial Set StableMappingClass.Moduli

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {q : ℕ} {a : Fin q → ℂ → ℂ}

theorem IsNearlyHolomorphic.mono {η η' : ℝ} {m : ℕ} {Q : ℂ → ℂ[X]}
    (h : IsNearlyHolomorphic τ φ S η m Q) (hη : η ≤ η') : IsNearlyHolomorphic τ φ S η' m Q :=
  { h with norm_wirtingerBar_le := fun j b hb => (h.norm_wirtingerBar_le j b hb).trans hη }

/-- Sheets together with several copies of the core. -/
theorem IsSheets.append_zero (ha : IsSheets τ φ S a) (k : ℕ) :
    IsSheets τ φ S fun i b => Fin.append (0 : Fin k → ℂ) (a · b) i where
  differentiableOn i := by
    induction i using Fin.addCases with
    | left i => simp
    | right i => simpa using ha.differentiableOn i
  exists_apply_add := by
    obtain ⟨σ, hσ⟩ := ha.exists_apply_add
    refine ⟨finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ), fun i b hb => ?_⟩
    induction i using Fin.addCases with
    | left i => simp
    | right i => simp [hσ i b hb]
  tendsto i := by
    induction i using Fin.addCases with
    | left i => simpa using tendsto_const_nhds
    | right i => simpa using ha.tendsto i
  exists_le := by
    obtain ⟨c, hc, h⟩ := ha.exists_le
    refine ⟨min c 1, by positivity, fun i j hij b hb => ?_⟩
    induction i using Fin.addCases with
    | left i => simp
    | right i =>
      induction j using Fin.addCases with
      | left j => simpa using mul_le_of_le_one_left (norm_nonneg (a i b)) (min_le_right c 1)
      | right j =>
        simp only [Fin.append_right]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
          (h i j (fun h => hij (h ▸ rfl)) b hb)

/-- The lower coefficients of the polynomials of sheets and copies of the core vanish. -/
theorem coeff_sheetPolynomial_append {k j : ℕ} (hj : j < k) (b : ℂ) :
    (sheetPolynomial 1 (fun i b => Fin.append (0 : Fin k → ℂ) (a · b) i) b).coeff j = 0 := by
  simp [sheetPolynomial, Fin.prod_univ_add, coeff_X_pow_mul', hj.not_ge]

/-- **The roots over an end**, from those where it begins. -/
theorem exists_norm_sub_le_of_strip {k : ℕ} {S' : ℝ} (hτ : 0 < τ) (ha : IsSheets τ φ S a)
    (hφ : ∀ j : ℕ, 0 < j → exp (j * φ * I) ≠ 1)
    (hμ : ∀ (j : ℕ) (μ : ℝ), j < q → 0 < μ → exp (μ * τ * I) = exp ((j + 1) * φ * I) →
      ∃ J : Finset (Fin q), J.card = j ∧ ∃ c > 0, ∀ b : ℂ, S < b.re →
        c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a i b‖) (hS : S < S') :
    ∃ K, 1 ≤ K ∧ ∀ (Q : ℂ → ℂ[X]) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → K * θ ≤ 1 →
      IsNearlyHolomorphic τ φ S' θ (k + q) Q → (∀ b : ℂ, S' < b.re → b.re < S' + 1 →
        (∀ j < k, ‖(Q b).coeff j‖ ≤ θ) ∧ ∀ j, ‖(Q b).coeff j -
          (∏ i, (X - C (Fin.append (0 : Fin k → ℂ) (a · b) i))).coeff j‖ ≤ δ) →
      ∀ b : ℂ, S' < b.re → ∃ y : Fin (k + q) → ℂ, Q b = ∏ i, (X - C (y i)) ∧
        ∀ i, ‖y i - Fin.append (0 : Fin k → ℂ) (a · b) i‖ ≤
          K * (δ + θ ^ (1 / ((k + q : ℕ) : ℝ))) := by
  have ha' := ha.append_zero k
  have hP := ha'.isNearlyHolomorphic hτ hS
  obtain ⟨K, hK, h⟩ := ha'.exists_prod_X_sub_C_eq_of_lt (l := q) hτ hφ (fun j hj μ hμ0 he => by
    obtain ⟨J, hJ, c, hc, h⟩ := hμ j μ hj hμ0 he
    exact ⟨J.map (Fin.natAddEmb k), by rw [Finset.card_map, hJ], c, hc, fun b hb => by
      simpa [Finset.prod_map] using h b hb⟩) hS
  choose D μ hD hμ0 hμe hDμ using fun j : Fin k => hP.exists_norm_coeff_sub_le hτ
    (k := k + q - j) (Nat.sub_le _ _) (hφ _ (by omega))
  set E : ℝ := 1 + ∑ j, D j
  have hE1 : 1 ≤ E := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hD j)
  have hE (j : Fin k) : D j ≤ E := (Finset.single_le_sum (f := D) (fun j _ => hD j)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨1 + 2 * E * K, le_add_of_nonneg_right (by positivity),
    fun Q δ θ hδ hθ hKθ hQ hQb b hb => ?_⟩
  have h1 (j) (hj : j < k) (b : ℂ) (hb : S' < b.re) : ‖(Q b).coeff j - (sheetPolynomial 1
      (fun i b => Fin.append (0 : Fin k → ℂ) (a · b) i) b).coeff j‖ ≤ 2 * E * θ := by
    have h1 := hDμ ⟨j, hj⟩ Q θ θ hθ hθ hQ
    rw [show k + q - (k + q - (⟨j, hj⟩ : Fin k)) = j from Nat.sub_sub_self (by simp; omega)] at h1
    refine (h1 (fun b hb hb' => ?_) b hb).trans ?_
    · rw [coeff_sheetPolynomial_append hj, sub_zero]
      exact (hQb b hb hb').1 j hj
    · have h2 : Real.exp (-(μ ⟨j, hj⟩ * (b.re - S'))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hμ0 _).le (sub_nonneg.2 hb.le)))
      have h3 := mul_le_mul_of_nonneg_left h2 hθ
      refine (mul_le_mul (hE _) (by linarith : _ ≤ 2 * θ) (by positivity) (by linarith)).trans_eq ?_
      ring
  have hEθ : θ ≤ 2 * E * θ := le_mul_of_one_le_left hθ (by linarith)
  obtain ⟨y, hy, hya⟩ := h Q δ (2 * E * θ) hδ (by positivity) (by nlinarith)
    (hQ.mono hEθ) (fun j hj b hb => h1 j (by omega) b hb) (fun j b hb hb' => by
      simpa [sheetPolynomial] using (hQb b hb hb').2 j) b hb
  refine ⟨y, hy, fun i => (hya i).trans ?_⟩
  have h2 : (2 * E * θ) ^ (1 / ((k + q : ℕ) : ℝ)) ≤ 2 * E * θ ^ (1 / ((k + q : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hθ]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_).trans_eq (Real.rpow_one _)
    rw [one_div]
    exact Nat.cast_inv_le_one _
  have h3 : 0 ≤ θ ^ (1 / ((k + q : ℕ) : ℝ)) := by positivity
  have h4 : δ ≤ 2 * E * δ := le_mul_of_one_le_left hδ (by linarith)
  calc K * (δ + (2 * E * θ) ^ (1 / ((k + q : ℕ) : ℝ)))
      ≤ K * (2 * E * δ + 2 * E * θ ^ (1 / ((k + q : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add h4 h2) hK.le
    _ ≤ _ := by nlinarith

/-- The sheets are separated over bounded parts of the cylinder. -/
theorem IsSheets.exists_le_of_ne_zero (ha : IsSheets τ φ S a)
    (hτ : 0 < τ) (h0 : ∀ b : ℂ, S < b.re → ∀ i, a i b ≠ 0) {S' : ℝ} (hS : S < S') (T : ℝ) :
    ∃ c > 0, ∀ b : ℂ, S' < b.re → b.re < T →
      (∀ i, c ≤ ‖a i b‖) ∧ ∀ i j, i ≠ j → c ≤ ‖a i b - a j b‖ := by
  let f (p : ℝ × ℝ) : ℝ := ∑ i, ‖a i (p.1 + p.2 * I)‖⁻¹
  have hf : ContinuousOn f (Icc S' T ×ˢ Icc 0 τ) := by
    refine continuousOn_finsetSum _ fun i _ => ((ha.differentiableOn i).continuousOn.comp
      (by fun_prop) fun p hp => ?_).norm.inv₀ fun p hp => norm_ne_zero_iff.2 (h0 _ ?_ i)
    all_goals simpa using hS.trans_le hp.1.1
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  have h1 (b : ℂ) (hb : S' < b.re) (hb' : b.re < T) (i) : (max 1 R)⁻¹ ≤ ‖a i b‖ := by
    have hper : Function.Periodic (fun t : ℝ => f (b.re, t)) τ := fun t => by
      have h3 (i : Fin q) : ‖a i (b.re + (t + τ : ℝ) * I)‖ = ‖a (σ i) (b.re + t * I)‖ := by
        have h4 : (b.re + (t + τ : ℝ) * I : ℂ) = b.re + t * I + τ * I := by push_cast; ring
        rw [h4, hσ i _ (by simpa using hS.trans hb), norm_mul, ← neg_mul, ← ofReal_neg,
          norm_exp_ofReal_mul_I, one_mul]
      simp only [f, h3]
      exact Equiv.sum_comp σ fun i => ‖a i (b.re + t * I)‖⁻¹
    obtain ⟨t, ht, hft⟩ := hper.exists_mem_Ico₀ hτ b.im
    have h3 := hR (b.re, t) ⟨⟨hb.le, hb'.le⟩, ht.1, ht.2.le⟩
    rw [← hft, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at h3
    have h4 := Finset.single_le_sum (f := fun i => ‖a i (b.re + b.im * I)‖⁻¹)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    simp only [re_add_im] at h4
    exact inv_le_of_inv_le₀ (norm_pos_iff.2 (h0 b (hS.trans hb) i))
      ((h4.trans (by simpa only [f, re_add_im] using h3)).trans (le_max_right _ _))
  obtain ⟨c, hc, hac⟩ := ha.exists_le
  refine ⟨min 1 c * (max 1 R)⁻¹, by positivity, fun b hb hb' => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (h1 b hb hb' i)
  · exact (mul_le_mul (min_le_right _ _) (h1 b hb hb' i) (by positivity) hc.le).trans
      (hac i j hij b (hS.trans hb))

/-- Lower coefficients on a part of the cylinder, from those near its ends. -/
theorem exists_norm_coeff_le_of_ends (k : ℕ) (S' : ℝ) (hτ : 0 < τ)
    (hφ : ∀ j : ℕ, 0 < j → exp (j * φ * I) ≠ 1) : ∃ K, 1 ≤ K ∧ ∀ {R : ℂ → ℂ[X]} {θ B : ℝ},
      (∀ b : ℂ, |b.re| < S' + 1 → ∀ j < k, ‖(R b).coeff j‖ ≤ B ∧
        ‖wirtingerBar (fun b => (R b).coeff j) b‖ ≤ θ ∧
          (R (b + τ * I)).coeff j * exp (k * φ * I) = exp (j * φ * I) * (R b).coeff j) →
      (∀ j, ContDiffOn ℝ 1 (fun b => (R b).coeff j) {b | |b.re| < S' + 1}) →
      (∀ b : ℂ, S' < b.re → b.re < S' + 1 → ∀ j < k, ‖(R b).coeff j‖ ≤ θ ∧
        ‖(R (-b)).coeff j‖ ≤ θ) → ∀ b : ℂ, |b.re| < S' + 1 → ∀ j < k, ‖(R b).coeff j‖ ≤ K * θ := by
  rcases le_or_gt (S' + 1) 0 with hS | hS
  · exact ⟨1, le_rfl, fun _ _ _ b hb => absurd (hb.trans_le hS) (abs_nonneg _).not_gt⟩
  have hμ (j : Fin k) : 0 < ‖exp ((k - j : ℕ) * φ * I) - 1‖ / τ :=
    div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hφ _ (by omega)))) hτ
  choose C hC using fun j : Fin k => exists_norm_le_of_ends (φ := (k - j : ℕ) * φ)
    (u := max S' (-(S' + 1))) (T := S' + 1) hτ le_rfl le_rfl (hμ j) (fun ν hν => by
      have h1 := norm_sub_one_div_le_abs hτ hν
      rw [ofReal_mul, ofReal_natCast] at h1
      rw [zero_add]
      exact (le_abs.1 h1).imp_right le_neg_of_le_neg) (le_max_right _ _)
        (max_lt (lt_add_one S') (by linarith))
  refine ⟨1 + ∑ j, |C j|, le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _),
    fun {R θ B} hR hRc hθ b hb j hj => ?_⟩
  have h0 := hR b hb j hj
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans h0.2.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h0.1
  have hzero (c : ℂ) (b : ℂ) : Turns τ c (B * Real.exp (0 * b.re)) (θ * Real.exp (0 * b.re))
      (fun _ => 0) b := by
    refine ⟨contDiffAt_const, (mul_zero c).symm, ?_, ?_⟩
    · simpa using hB0
    · simpa [wirtingerBar] using hθ0
  have hU : IsOpen {b : ℂ | |b.re| < S' + 1} := isOpen_lt (by fun_prop) continuous_const
  refine (hC ⟨j, hj⟩ (κ := θ) (B := B) (r := fun b => (R b).coeff j) (g := fun _ => 0)
    (g' := fun _ => 0) (fun b hb => ?_) (fun b hb => ⟨hzero _ b, fun hb' => ?_⟩)
    (fun b hb => ⟨hzero _ b, fun hb' => ?_⟩) b hb).trans ?_
  · obtain ⟨h1, h2, h3⟩ := hR b hb j hj
    refine ⟨(hRc j).contDiffAt (hU.mem_nhds hb), ?_, h1, h2⟩
    have h4 : exp (-(((k - j : ℕ) * φ : ℝ) * I)) = exp (j * φ * I) / exp (k * φ * I) := by
      rw [← exp_sub, Nat.cast_sub hj.le]
      push_cast
      ring_nf
    rw [h4, div_mul_eq_mul_div, ← h3, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  · rw [sub_zero]
    exact (hθ b ((le_max_left _ _).trans_lt hb) hb' j hj).1
  · rw [sub_zero]
    exact (hθ b ((le_max_left _ _).trans_lt hb) hb' j hj).2
  · refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hθ0
    exact (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)

end SeibergWitten.VortexEnd
