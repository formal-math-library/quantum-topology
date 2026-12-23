/-
The coefficients of a field near a vortex are small if the field is.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Hessian
import Canon.Lemmas.SeibergWitten.VortexEnd.ModeDerivative

/-!
# The size of the coefficients

`VortexEnd.Hessian` has the coefficients of a field near a vortex `P exp g`. They are integrals
against functions that are large if some zeros of `P` are far from the origin. We bound these
functions in the square integral, for polynomials of one degree whose zeros, up to a given number,
are at the origin.

## Main results

* `SeibergWitten.VortexEnd.exists_norm_coefficientPart_le`: the size of the coefficients.
-/

open Complex Filter MeasureTheory Metric Polynomial SeibergWitten.PlaneVortex
open StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Division by a power of `X` moves the coefficients. -/
theorem coeff_divByMonic_X_pow (P : ℂ[X]) (l j : ℕ) : (P /ₘ X ^ l).coeff j = P.coeff (j + l) := by
  have h1 := congrArg (coeff · (j + l)) (modByMonic_add_div P (X ^ l))
  simp only [coeff_add, coeff_X_pow_mul] at h1
  rwa [coeff_eq_zero_of_degree_lt, zero_add] at h1
  exact (degree_modByMonic_lt P (monic_X_pow l)).trans_le
    (by rw [degree_X_pow]; exact_mod_cast Nat.le_add_left l j)

/-- The quotient of a polynomial that has a power of `X` as a factor. -/
theorem eval_divByMonic_div {P : ℂ[X]} {l : ℕ} {z : ℂ} (h : X ^ l ∣ P) (hz : P.eval z ≠ 0) :
    (P /ₘ X ^ l).eval z / P.eval z = (z ^ l)⁻¹ := by
  obtain ⟨Q, rfl⟩ := h
  rw [eval_mul] at hz
  rw [mul_divByMonic_cancel_left _ (monic_X_pow _), eval_mul,
    div_mul_cancel_right₀ (right_ne_zero_of_mul hz), eval_pow, eval_X]

variable {κ M D : ℝ} {m n k : ℕ} {P : ℂ[X]} {g : ℂ → ℝ} {z : ℂ}

theorem partCutoff_of_lt (h : k < n) :
    partCutoff P g n k = fun z => cutoff (P.eval z * Real.exp (g z)) :=
  funext fun _ => if_pos h

theorem partCutoff_of_le (h : n ≤ k) : partCutoff P g n k = cutoff :=
  funext fun _ => if_neg h.not_gt

theorem contDiff_partCutoff (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partCutoff P g n k) := by
  rcases lt_or_ge k n with h | h
  · rw [partCutoff_of_lt h]
    exact contDiff_cutoff.comp ((P.differentiable.contDiff.restrict_scalars ℝ).mul
      (ofRealCLM.contDiff.comp hg.exp))
  · rw [partCutoff_of_le h]
    exact contDiff_cutoff

/-- The quotients of a polynomial by the powers of `X` are small near its zeros. -/
theorem norm_eval_divByMonic_le (hP : P.Monic) (hm : P.natDegree = m) (hn : X ^ (m - n) ∣ P)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (h0 : ∀ z, P.eval z = 0 → ‖z‖ ≤ M * D) (hk : k ≤ m)
    (hz : ‖z‖ ≤ 1 ∨ k < n ∧ ‖z‖ ≤ M * (1 + D)) :
    ‖(P /ₘ X ^ (m - k)).eval z‖ ≤ (m + 1) * 2 ^ m * (1 + M) ^ m * (1 + D) ^ min k n := by
  have h1 : (P /ₘ X ^ (m - k)).natDegree < m + 1 := by
    rw [natDegree_divByMonic _ (monic_X_pow _), hm]
    omega
  rw [eval_eq_sum_range' h1]
  have hW : 1 ≤ (1 + M) * (1 + D) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hW' : ((1 + M) * (1 + D)) ^ min k n ≤ (1 + M) ^ m * (1 + D) ^ min k n := by
    rw [mul_pow]
    gcongr
    · linarith
    · omega
  refine (norm_sum_le_of_le _ (f := fun j => (P /ₘ X ^ (m - k)).coeff j * z ^ j)
    (n := fun _ => 2 ^ m * ((1 + M) ^ m * (1 + D) ^ min k n)) fun j _ => ?_).trans_eq
      (by simp; ring)
  rw [coeff_divByMonic_X_pow, norm_mul, norm_pow]
  by_cases hj : j + (m - k) < m - n ∨ k < j
  · rw [hj.elim (X_pow_dvd_iff.1 hn _) fun hj => coeff_eq_zero_of_natDegree_lt (by omega),
      norm_zero, zero_mul]
    positivity
  push Not at hj
  have h2 := coeff_le_of_roots_le (f := RingHom.id ℂ) (B := M * D) (j + (m - k)) hP
    (IsAlgClosed.splits _) fun z hz => h0 z (by simpa using (mem_roots'.1 hz).2)
  rw [Polynomial.map_id, hm] at h2
  have h3 : ((m.choose (j + (m - k)) : ℕ) : ℝ) ≤ 2 ^ m := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have h4 : M * D ≤ (1 + M) * (1 + D) := by gcongr <;> linarith
  have h5 : (M * D) ^ (m - (j + (m - k))) * ‖z‖ ^ j ≤ (1 + M) ^ m * (1 + D) ^ min k n := by
    refine le_trans ?_ hW'
    have h6 := pow_le_pow_left₀ (mul_nonneg hM hD) h4 (m - (j + (m - k)))
    obtain hz | ⟨hkn, hz⟩ := hz
    · refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz)).trans
        (h6.trans (pow_le_pow_right₀ hW (by omega)))
    · have h7 := pow_le_pow_left₀ (norm_nonneg z) (hz.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by linarith))) j
      refine (mul_le_mul h6 h7 (by positivity) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ hW (by omega)
  calc _ ≤ (M * D) ^ (m - (j + (m - k))) * 2 ^ m * ‖z‖ ^ j := by gcongr; exact h2.trans (by gcongr)
    _ = 2 ^ m * ((M * D) ^ (m - (j + (m - k))) * ‖z‖ ^ j) := by ring
    _ ≤ _ := by gcongr

/-- Where a vortex is not nearly parallel there is a zero nearby. -/
theorem exists_forall_exists_norm_sub_le (hκ : 0 < κ) (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ {P : ℂ[X]} {z : ℂ}, P.Monic → P.natDegree = m →
      1 ≤ 9 * (1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2) →
        ∃ a, P.eval a = 0 ∧ ‖z - a‖ ≤ R := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_one_sub_norm_sq_le hκ m
  have h1 : 0 ≤ m * C := by positivity
  refine ⟨Real.log (9 * (m * C + 1)) / c, by
    have := Real.log_nonneg (show 1 ≤ 9 * (m * C + 1) by linarith)
    positivity, fun {P z} hP hm hz => ?_⟩
  by_contra! h2
  obtain ⟨hg, hv⟩ := potential_spec hκ hP
  have h3 := h hv hP hm (u := fun z => potential κ P z) (ofRealCLM.contDiff.comp hg)
    (fun z => by rw [ofReal_exp]) z
  have h4 := h3.trans (Multiset.sum_le_card_nsmul _ (C * (9 * (m * C + 1))⁻¹) fun x hx => ?_)
  · rw [Multiset.card_map, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hm, nsmul_eq_mul,
      ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h4
    nlinarith
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← Real.exp_log (by positivity : 0 < 9 * (m * C + 1)), ← Real.exp_neg, Real.exp_le_exp,
      neg_mul, neg_le_neg_iff, mul_comm c]
    exact ((div_lt_iff₀ hc).1 (h2 a (mem_roots'.1 ha).2)).le

/-- The potential near the origin, for polynomials with zeros there. -/
theorem exists_exp_neg_potential_le (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P : ℂ[X]} {M D : ℝ} {n : ℕ} {z : ℂ}, P.Monic → P.natDegree = m → X ^ (m - n) ∣ P → 0 ≤ M →
      0 ≤ D → (∀ z, P.eval z = 0 → ‖z‖ ≤ M * D) → ‖z‖ ≤ 1 →
        Real.exp (-potential κ P z) ≤ C * ((1 + M) * (1 + D)) ^ n := by
  classical
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  refine ⟨|K| * 2 ^ m, by positivity, fun {P M D n z} hP hm hn hM hD h0 hz => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_roots_eq hP hm
  have h1 := (hK a z).1
  rw [← ha'] at h1
  have hW : 1 ≤ (1 + M) * (1 + D) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h2 : ∏ i, (1 + ‖z - a i‖) ≤ 2 ^ m * ((1 + M) * (1 + D)) ^ n := by
    calc _ ≤ ∏ i, 2 * (if a i = 0 then 1 else (1 + M) * (1 + D)) := by
          refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
          have h3 := norm_sub_le z (a i)
          split_ifs with h4
          · rw [h4, norm_zero] at h3
            rw [h4]
            linarith
          · have h5 : ‖a i‖ ≤ M * D := h0 _ (mem_roots'.1 (by rw [ha]; simp : a i ∈ P.roots)).2
            nlinarith
      _ = 2 ^ m * ((1 + M) * (1 + D)) ^ (Finset.univ.filter fun i => ¬ a i = 0).card := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, one_mul]
          simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW ?_) (by positivity)
          have h3 := (le_rootMultiplicity_iff hP.ne_zero (a := 0)).2 (by simpa using hn)
          rw [← count_roots, ha, Multiset.count_map] at h3
          have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => a i = 0
          rw [Finset.card_univ, Fintype.card_fin] at h4
          have h5 : (Finset.univ.filter fun i => a i = 0).card =
              (Multiset.filter (fun i => 0 = a i) Finset.univ.val).card := by
            simp only [eq_comm (a := (0 : ℂ))]
            rfl
          omega
  have h3 := Real.exp_pos (potential κ P z)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ h3]
  refine h1.trans ?_
  calc _ ≤ |K| * (Real.exp (potential κ P z) * (2 ^ m * ((1 + M) * (1 + D)) ^ n)) := by
        gcongr
        exact le_abs_self K
    _ = _ := by ring

/-- The derivative of a function that is cut off. -/
theorem exists_norm_wirtingerBar_cutoff_comp_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : ℂ → ℂ} {z : ℂ},
    DifferentiableAt ℝ β z →
      ‖wirtingerBar (fun w => (cutoff (β w) : ℂ)) z‖ ≤ C * ‖fderiv ℝ β z‖ ∧
        (‖β z‖ ^ 2 ≤ 1 / 4 ∨ 1 / 2 ≤ ‖β z‖ ^ 2 →
          wirtingerBar (fun w => (cutoff (β w) : ℂ)) z = 0) := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_cutoff_le
  refine ⟨C, hC, fun {β z} hβ => ?_⟩
  have h1 : fderiv ℝ (fun w => (cutoff (β w) : ℂ)) z =
      ofRealCLM ∘L (fderiv ℝ cutoff (β z) ∘L fderiv ℝ β z) :=
    (ofRealCLM.hasFDerivAt.comp z ((contDiff_cutoff.differentiable (by simp)
      (β z)).hasFDerivAt.comp z hβ.hasFDerivAt)).fderiv
  have h2 := (norm_wirtinger_le (fun w => (cutoff (β w) : ℂ)) z).2
  rw [h1] at h2
  replace h2 := h2.trans_eq ofRealLI.norm_toContinuousLinearMap_comp
  refine ⟨h2.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (h _).1 (norm_nonneg _))), fun hz => norm_le_zero_iff.1 ?_⟩
  rwa [(h _).2 hz, ContinuousLinearMap.zero_comp, norm_zero] at h2

theorem norm_one_sub_cutoff_le (w : ℂ) : ‖(1 - cutoff w : ℂ)‖ ≤ 1 := by
  have h1 := cutoff_mem w
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.2 h1.2)]
  linarith [h1.1]

/-- The integrand of the coefficients is small if all zeros count. The function `β` is the section
along a curve through the point. -/
theorem exists_norm_sq_cutoff_comp_le (hκ : 0 < κ) (m : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P : ℂ[X]} {g : ℂ → ℝ} {D E : ℝ} {n k : ℕ} {z w : ℂ} {β : ℂ → ℂ}, P.Monic → P.natDegree = m →
      X ^ (m - n) ∣ P → 0 ≤ D → (∀ z, P.eval z = 0 → ‖z‖ ≤ M * D) → k ≤ m → k < n →
        |g z - potential κ P z| ≤ 1 / 8 → β w = P.eval z * Real.exp (g z) →
          DifferentiableAt ℝ β w → ‖fderiv ℝ β w‖ ≤ E →
            ‖(1 - cutoff (β w) : ℂ) * (P /ₘ X ^ (m - k)).eval z‖ ^ 2 +
              ‖wirtingerBar (fun w => (cutoff (β w) : ℂ)) w *
                ((P /ₘ X ^ (m - k)).eval z / P.eval z) * Real.exp (-g z)‖ ^ 2 ≤
                C * (1 + E ^ 2) * ((1 + D) ^ k) ^ 2 *
                  (1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2) := by
  obtain ⟨R, hR, h1⟩ := exists_forall_exists_norm_sub_le hκ m
  obtain ⟨C, hC, h2⟩ := exists_norm_wirtingerBar_cutoff_comp_le
  set A := |M| + R
  set B : ℝ := (m + 1) * 2 ^ m * (1 + A) ^ m
  refine ⟨9 * (B ^ 2 + (2 * C * B) ^ 2), by positivity,
    fun {P g D E n k z w β} hP hm hn hD h0 hk hkn hgk hβ hd hE => ?_⟩
  have hE0 := (norm_nonneg _).trans hE
  have hv : 0 ≤ 1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ((potential_spec hκ hP).2.norm_le_one z))
  obtain ⟨h3, h4⟩ := h2 hd
  obtain h5 | h5 := le_or_gt (1 / 2) (‖β w‖ ^ 2)
  · rw [h4 (.inr h5), cutoff_eq_one h5]
    exact (by simp : _ = (0 : ℝ)).trans_le (by positivity)
  have h6 := one_le_of_norm_sq_lt (P := P) hgk (hβ ▸ h5)
  have h7 : ‖(P /ₘ X ^ (m - k)).eval z‖ ≤ B * (1 + D) ^ k := by
    obtain ⟨a, ha, ha'⟩ := h1 hP hm h6
    have h7 := norm_le_norm_add_norm_sub' z a
    have h8 := h0 a ha
    refine (norm_eval_divByMonic_le hP hm hn (M := A) (by positivity) hD (fun z hz =>
      (h0 z hz).trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans
        (le_add_of_nonneg_right hR)) hD)) hk
          (.inr ⟨hkn, by nlinarith [le_abs_self M, abs_nonneg M]⟩)).trans_eq ?_
    rw [min_eq_left hkn.le]
  set Q := P /ₘ X ^ (m - k)
  have h8 : ‖(1 - cutoff (β w) : ℂ) * Q.eval z‖ ≤ B * (1 + D) ^ k := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_cutoff_le _)).trans h7)
  have h9 : ‖wirtingerBar (fun w => (cutoff (β w) : ℂ)) w * (Q.eval z / P.eval z) *
      Real.exp (-g z)‖ ≤ 2 * C * B * E * (1 + D) ^ k := by
    obtain h9 | h9 := le_or_gt (‖β w‖ ^ 2) (1 / 4)
    · rw [h4 (.inl h9), zero_mul, zero_mul, norm_zero]
      positivity
    have h10 : 1 / 2 ≤ ‖β w‖ :=
      le_of_sq_le_sq ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4).trans h9.le) (norm_nonneg _)
    have h11 : Q.eval z / P.eval z * Real.exp (-g z) = Q.eval z / β w := by
      rw [Real.exp_neg, ofReal_inv, ← div_eq_mul_inv, div_div, hβ]
    rw [mul_assoc, h11, norm_mul, norm_div]
    calc _ ≤ C * E * (B * (1 + D) ^ k / (1 / 2)) := mul_le_mul (h3.trans (by gcongr)) (by gcongr)
          (by positivity) (by positivity)
      _ = _ := by ring
  have h10 := pow_le_pow_left₀ (norm_nonneg _) h8 2
  have h11 := pow_le_pow_left₀ (norm_nonneg _) h9 2
  have h12 : 0 ≤ ((B * E) ^ 2 + (2 * C * B) ^ 2) * ((1 + D) ^ k) ^ 2 := by positivity
  have h13 := mul_le_mul_of_nonneg_left h6
    (by positivity : 0 ≤ (B ^ 2 + (2 * C * B) ^ 2) * (1 + E ^ 2) * ((1 + D) ^ k) ^ 2)
  linarith

/-- The integrand of the coefficients is small. -/
theorem exists_norm_sq_integrand_le (hκ : 0 < κ) (m : ℕ) (M E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P : ℂ[X]} {g : ℂ → ℝ} {D : ℝ} {n k : ℕ} {z : ℂ}, P.Monic → P.natDegree = m →
      X ^ (m - n) ∣ P → 0 ≤ D → (∀ z, P.eval z = 0 → ‖z‖ ≤ M * D) → DifferentiableAt ℝ g z →
        |g z - potential κ P z| ≤ 1 / 8 →
          ‖fderiv ℝ (fun w => P.eval w * Real.exp (g w)) z‖ ≤ E → k ≤ m →
            ‖(1 - partCutoff P g n k z : ℂ) * (P /ₘ X ^ (m - k)).eval z‖ ^ 2 +
              ‖wirtingerBar (fun w => (partCutoff P g n k w : ℂ)) z *
                ((P /ₘ X ^ (m - k)).eval z / P.eval z) * Real.exp (-g z)‖ ^ 2 ≤
                C * ((1 + D) ^ min k n) ^ 2 * (1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2 +
                  (closedBall (0 : ℂ) 1).indicator 1 z) := by
  obtain ⟨C₀, hC₀, h1⟩ := exists_norm_sq_cutoff_comp_le hκ m M
  obtain ⟨C₁, hC₁, h2⟩ := exists_norm_wirtingerBar_cutoff_comp_le
  obtain ⟨C₂, hC₂, h3⟩ := exists_exp_neg_potential_le hκ m
  set A := |M|
  set B : ℝ := (m + 1) * 2 ^ m * (1 + A) ^ m
  refine ⟨C₀ * (1 + E ^ 2) + (B ^ 2 + (C₁ * 2 ^ m * 2 * C₂ * (1 + A) ^ m) ^ 2), by positivity,
    fun {P g D n k z} hP hm hn hD h0 hg hgk hE hk => ?_⟩
  have hv : 0 ≤ 1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ((potential_spec hκ hP).2.norm_le_one z))
  have hI : 0 ≤ (closedBall (0 : ℂ) 1).indicator (1 : ℂ → ℝ) z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) z
  obtain hkn | hkn := lt_or_ge k n
  · rw [partCutoff_of_lt hkn, min_eq_left hkn.le]
    refine (h1 hP hm hn hD h0 hk hkn hgk (β := fun w => P.eval w * Real.exp (g w)) rfl
      ((P.differentiableAt.restrictScalars ℝ).fun_mul
        (ofRealCLM.differentiableAt.comp z hg.exp)) hE).trans ?_
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right hI
  obtain ⟨h4, h5⟩ := h2 (β := id) (z := z) differentiableAt_id
  simp only [partCutoff_of_le hkn]
  obtain h6 | h6 := le_or_gt (1 / 2) (‖z‖ ^ 2)
  · rw [show wirtingerBar (fun w => (cutoff w : ℂ)) z = 0 from h5 (.inr h6), cutoff_eq_one h6]
    exact (by simp : _ = (0 : ℝ)).trans_le (by positivity)
  have h7 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
  have h0' (z : ℂ) (hz : P.eval z = 0) : ‖z‖ ≤ A * D :=
    (h0 z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self M) hD)
  have h8 := norm_eval_divByMonic_le hP hm hn (abs_nonneg M) hD h0' hk (.inl h7)
  set Q := P /ₘ X ^ (m - k)
  have h9 : ‖wirtingerBar (fun w => (cutoff w : ℂ)) z * (Q.eval z / P.eval z) *
      Real.exp (-g z)‖ ≤ C₁ * 2 ^ m * 2 * C₂ * (1 + A) ^ m * (1 + D) ^ min k n := by
    obtain h9 | h9 := le_or_gt (‖z‖ ^ 2) (1 / 4)
    · rw [show wirtingerBar (fun w => (cutoff w : ℂ)) z = 0 from h5 (.inl h9), zero_mul, zero_mul,
        norm_zero]
      positivity
    have h10 : 1 / 2 ≤ ‖z‖ :=
      le_of_sq_le_sq ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4).trans h9.le) (norm_nonneg _)
    have h11 : ‖Q.eval z / P.eval z‖ ≤ 2 ^ m := by
      by_cases hQ : P.eval z = 0
      · rw [hQ, div_zero, norm_zero]
        positivity
      rw [eval_divByMonic_div ((pow_dvd_pow X (by omega)).trans hn) hQ, norm_inv, norm_pow,
        ← inv_pow]
      exact (pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ two_pos (by linarith)) _).trans
        (pow_le_pow_right₀ one_le_two (by omega))
    have h12 : Real.exp (-g z) ≤ 2 * (C₂ * ((1 + A) ^ m * (1 + D) ^ min k n)) := by
      have h12 : ((1 + A) * (1 + D)) ^ n ≤ (1 + A) ^ m * (1 + D) ^ min k n := by
        rw [mul_pow, min_eq_right hkn]
        gcongr
        · exact le_add_of_nonneg_right (abs_nonneg M)
        · exact hkn.trans hk
      have h13 : Real.exp (-g z) * Real.exp (-(1 / 8)) ≤ Real.exp (-potential κ P z) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [(abs_le.1 hgk).1]
      have h14 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 8)))
        (Real.exp_pos (-g z)).le
      have h15 := (h3 hP hm hn (abs_nonneg M) hD h0' h7).trans (mul_le_mul_of_nonneg_left h12 hC₂)
      linarith [Real.exp_pos (-g z)]
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ C₁ * 1 * 2 ^ m * (2 * (C₂ * ((1 + A) ^ m * (1 + D) ^ min k n))) := by
          gcongr
          refine h4.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
          rw [fderiv_id]
          exact ContinuousLinearMap.norm_id_le
      _ = _ := by ring
  have h10 := pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_cutoff_le z)).trans h8)) 2
  have h11 := pow_le_pow_left₀ (norm_nonneg _) h9 2
  rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 h7), Pi.one_apply]
  have h12 : 0 ≤ (C₀ * (1 + E ^ 2) + (B ^ 2 + (C₁ * 2 ^ m * 2 * C₂ * (1 + A) ^ m) ^ 2)) *
    ((1 + D) ^ min k n) ^ 2 * (1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2) := by positivity
  have h13 : 0 ≤ C₀ * (1 + E ^ 2) * ((1 + D) ^ min k n) ^ 2 := by positivity
  linarith

/-- The coefficients of a field are small if the field is. -/
theorem exists_norm_coefficientPart_le (hκ : 0 < κ) (m : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P : ℂ[X]} {g : ℂ → ℝ} {D : ℝ} {n k : ℕ} {x : ℂ → EuclideanSpace ℂ (Fin 2)}, P.Monic →
      P.natDegree = m → X ^ (m - n) ∣ P → 0 ≤ D → (∀ z, P.eval z = 0 → ‖z‖ ≤ M * D) →
        ContDiff ℝ ∞ g → (∀ z, |g z - potential κ P z| ≤ 1 / 8 ∧
          ‖fderiv ℝ (fun w => g w - potential κ P w) z‖ ≤ 1 / 8) → k ≤ m → MemLp x 2 →
            ‖coefficientPart κ P g (partCutoff P g n k) k x‖ ^ 2 ≤
              C * ((1 + D) ^ min k n) ^ 2 * ∫ z, ‖x z‖ ^ 2 := by
  obtain ⟨E, hE⟩ := exists_norm_fderiv_mul_exp_le hκ m
  obtain ⟨C, hC, h1⟩ := exists_norm_sq_integrand_le hκ m M E
  obtain ⟨A, hA, h2⟩ := exists_integral_one_sub_le hκ m
  refine ⟨(2 * κ + 4) * C * (A + volume.real (closedBall (0 : ℂ) 1)), by positivity,
    fun {P g D n k x} hP hm hn hD h0 hg hgk hk hx => ?_⟩
  have hg' := hg.differentiable (by simp)
  set χ := partCutoff P g n k
  set Q := P /ₘ X ^ (m - k)
  set v : ℂ → EuclideanSpace ℂ (Fin 2) := fun z =>
    !₂[(starRingEnd ℂ) ((1 - χ z) * Q.eval z * (I * √(2 * κ))), (starRingEnd ℂ) (-2 *
      (wirtingerBar (fun w => (χ w : ℂ)) z * (Q.eval z / P.eval z) * Real.exp (-g z)))] with hv
  have h3 (z : ℂ) : ‖v z‖ ^ 2 ≤ (2 * κ + 4) * C * ((1 + D) ^ min k n) ^ 2 *
      (1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2 + (closedBall (0 : ℂ) 1).indicator 1 z) := by
    have h3 := h1 (n := n) hP hm hn hD h0 (hg' z) (hgk z).1
      (hE hP hm (hg' z) (hgk z).1 (hgk z).2) hk
    have h4 : (√(2 * κ)) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(starRingEnd ℂ) _‖ ^ 2 + ‖(starRingEnd ℂ) _‖ ^ 2 ≤ _
    rw [RCLike.norm_conj, RCLike.norm_conj, norm_mul, mul_pow, norm_mul (-2), mul_pow]
    have h5 : ‖I * (√(2 * κ) : ℂ)‖ ^ 2 = 2 * κ := by
      rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, sq_abs, h4]
    have h6 : ‖(-2 : ℂ)‖ ^ 2 = 4 := by
      rw [norm_neg, norm_ofNat]
      norm_num
    rw [h5, h6]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * κ + 4)).trans_eq
      (by ring))
    rw [mul_add, mul_comm _ (2 * κ)]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hv1 := (potential_spec hκ hP).2.integrable
  have hI : Integrable ((closedBall (0 : ℂ) 1).indicator (1 : ℂ → ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall 0 1).measure_lt_top.ne)
  have h4 : Integrable fun z => (2 * κ + 4) * C * ((1 + D) ^ min k n) ^ 2 *
      (1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2 + (closedBall (0 : ℂ) 1).indicator 1 z) :=
    (hv1.add hI).const_mul _
  have h5 : MemLp v 2 := by
    have h5 : Measurable v := by
      have h5 := ofRealCLM.contDiff.comp (contDiff_partCutoff (P := P) (n := n) (k := k) hg)
      have h6 (R : ℂ[X]) : Measurable fun z => R.eval z := R.continuous.measurable
      refine (WithLp.measurable_toLp 2 (Fin 2 → ℂ)).comp (measurable_pi_lambda _
        (Fin.forall_fin_two.2 ⟨continuous_conj.measurable.comp ?_,
          continuous_conj.measurable.comp ?_⟩))
      · exact ((measurable_const.sub h5.continuous.measurable).mul (h6 Q)).mul_const _
      · exact (((contDiff_wirtinger h5).2.continuous.measurable.mul ((h6 Q).div (h6 P))).mul
          (ofRealCLM.continuous.comp hg.continuous.neg.rexp).measurable).const_mul _
    exact (memLp_two_iff_integrable_sq_norm h5.aestronglyMeasurable).2 (h4.mono'
      (h5.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h3 z))
  have h6 : coefficientPart κ P g χ k x = ∫ z, inner ℂ (v z) (x z) := by
    rw [coefficientPart, hm]
    refine integral_congr_ae (.of_forall fun z => ((PiLp.inner_apply _ _).trans ?_).symm)
    rw [Fin.sum_univ_two, hv, RCLike.inner_apply, RCLike.inner_apply]
    change _ * (starRingEnd ℂ) ((starRingEnd ℂ) _) + _ * (starRingEnd ℂ) ((starRingEnd ℂ) _) = _
    rw [conj_conj, conj_conj]
    ring
  rw [h6]
  refine (norm_integral_inner_sq_le h5 hx).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun z => sq_nonneg _))
  refine (integral_mono (h5.integrable_norm_pow two_ne_zero) h4 h3).trans ?_
  rw [integral_const_mul, integral_add hv1 hI, integral_indicator_one measurableSet_closedBall]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (h2 hP hm) _) (by positivity)).trans_eq
    (by ring)

end SeibergWitten.VortexEnd
