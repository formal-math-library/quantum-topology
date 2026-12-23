/-
Weights which decrease with the distance from a point, for the equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.SliceError
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticEstimate

/-!
# Weights which decrease with the distance

The size of a perturbation near a line of zeros changes slowly at the scale which it defines. So a
power of the distance from a point, at this scale, changes slowly too, and it can be used as a
weight in the estimates for the linearised equations.

## Main definition

* `SeibergWitten.ZeroLine.decayWeight`: the weight.

## Main results

* `SeibergWitten.ZeroLine.exists_norm_fderiv_decayWeight_le`: the derivative of the weight is small
  at the scale of the perturbation.
* `SeibergWitten.ZeroLine.exists_integral_decay_le`: the integral of the squares of the weight and
  of the size, which may grow with the distance from the point.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

section FieldSize

variable {c : ℝ → ℝ} {m : ℂ}

theorem fieldSize_le_add (hc : Differentiable ℝ c) (hcm : ∀ t, |deriv c t| ≤ ‖m‖) (p q : ℝ × ℂ) :
    fieldSize (c p.1) m p.2 ≤ fieldSize (c q.1) m q.2 + 2 * ‖m‖ * ‖p - q‖ := by
  have h1 : ‖c p.1 - c q.1‖ ≤ ‖m‖ * ‖p.1 - q.1‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ => hc t) (fun t _ => hcm t)
      (Set.mem_univ _) (Set.mem_univ _)
  have h2 : |c p.1| ≤ |c q.1| + ‖c p.1 - c q.1‖ := by
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (c p.1) (c q.1)]
  have h3 := mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) (norm_nonneg m)
  have h4 := mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub' p.2 q.2).trans
    (add_le_add_right (norm_snd_le (p - q)) _)) (norm_nonneg m)
  rw [Prod.fst_sub] at h3
  unfold fieldSize
  linarith

/-- The size of the perturbation changes slowly at the scale which it defines. -/
theorem fieldSize_le_mul (hc : Differentiable ℝ c) (hcm : ∀ t, |deriv c t| ≤ ‖m‖) (p q : ℝ × ℂ) :
    fieldSize (c p.1) m p.2 ≤
      fieldSize (c q.1) m q.2 * (1 + 2 * (√(fieldSize (c q.1) m q.2) * ‖p - q‖)) := by
  have h1 : fieldSize (c q.1) m 0 ≤ fieldSize (c q.1) m q.2 := by
    unfold fieldSize
    gcongr
    simp
  have h2 := (norm_le_fieldSize_mul_sqrt (c q.1) m q.2).trans
    (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
  linarith [fieldSize_le_add hc hcm p q, mul_le_mul_of_nonneg_right h2 (norm_nonneg (p - q))]

end FieldSize

section Weight

variable {a : ℝ} {N : ℕ} {p : ℝ × ℂ}

/-- A weight which decreases with the distance from the point `p`. -/
def decayWeight (a : ℝ) (N : ℕ) (p q : ℝ × ℂ) : ℝ :=
  ((1 + a ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2)) ^ N)⁻¹

theorem decayWeight_pos (a : ℝ) (N : ℕ) (p q : ℝ × ℂ) : 0 < decayWeight a N p q := by
  unfold decayWeight
  positivity

theorem contDiff_decayWeight (a : ℝ) (N : ℕ) (p : ℝ × ℂ) : ContDiff ℝ ∞ (decayWeight a N p) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => 1 + a ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_snd.sub contDiff_const).norm_sq ℝ)))
  exact (h1.pow N).inv fun q => by positivity

theorem decayWeight_neg (a : ℝ) (N : ℕ) (p q : ℝ × ℂ) :
    decayWeight a N p (q.1, -q.2) = decayWeight a N (p.1, -p.2) q := by
  rw [decayWeight, decayWeight, ← norm_neg (-q.2 - p.2), neg_sub', neg_neg]

/-- The norm of the product and the distance of Euclid. -/
theorem norm_sub_sq_le (p q : ℝ × ℂ) : ‖q - p‖ ^ 2 ≤ (q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2 := by
  rcases max_cases ‖(q - p).1‖ ‖(q - p).2‖ with ⟨h, -⟩ | ⟨h, -⟩
  · rw [Prod.norm_def, h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [Prod.norm_def, h]
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem norm_fderiv_decayWeight_le (q : ℝ × ℂ) : ‖fderiv ℝ (decayWeight a N p) q‖ ≤
    4 * N * (a ^ 2 * ‖q - p‖ / (1 + a ^ 2 * ‖q - p‖ ^ 2)) * decayWeight a N p q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => 1 + a ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2)) _ q :=
    ((((hasFDerivAt_fst (𝕜 := ℝ)).sub_const p.1).pow 2).add
      (((hasFDerivAt_snd (𝕜 := ℝ)).sub_const p.2).norm_sq)).const_mul (a ^ 2) |>.const_add 1
  set u := 1 + a ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2) with hu
  have h2 : HasDerivAt (fun x : ℝ => (x ^ N)⁻¹) _ u := (hasDerivAt_pow N u).fun_inv (by positivity)
  have h3 : HasFDerivAt (decayWeight a N p) _ q :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => (x ^ N)⁻¹) q h2 h1
  have h4 : ‖a ^ 2 • ((2 • (q.1 - p.1) ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℂ +
      2 • (innerSL ℝ (q.2 - p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))‖ ≤
        4 * (a ^ 2 * ‖q - p‖) := by
    have h5 : ‖(2 • (q.1 - p.1) ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℂ‖ ≤ 2 * ‖q - p‖ := by
      rw [norm_smul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul (by simp) (norm_fst_le (q - p)) (norm_nonneg _) two_pos.le)
        (ContinuousLinearMap.norm_fst_le ℝ ℝ ℂ) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _)
    have h6 : ‖2 • (innerSL ℝ (q.2 - p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)‖ ≤
        2 * ‖q - p‖ := by
      refine (norm_nsmul_le.trans_eq (by rw [Nat.cast_ofNat])).trans
        (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact (mul_le_mul (norm_snd_le (q - p)) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg a)]
    linarith [mul_le_mul_of_nonneg_left (norm_add_le_of_le h5 h6) (sq_nonneg a)]
  have h5 : 1 + a ^ 2 * ‖q - p‖ ^ 2 ≤ u := by
    rw [hu]
    gcongr
    exact norm_sub_sq_le p q
  have h6 : 0 < 1 + a ^ 2 * ‖q - p‖ ^ 2 := by positivity
  have h7 : 0 < u := h6.trans_le h5
  have h8 : ‖-(N * u ^ (N - 1)) / (u ^ N) ^ 2‖ ≤ N * (u⁻¹ * decayWeight a N p q) := by
    rcases N with _ | N
    · simp
    · rw [decayWeight, ← hu, norm_div, norm_neg, norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      refine le_of_eq ?_
      rw [Nat.add_sub_cancel]
      field_simp
      ring
  have hw := decayWeight_pos a N p q
  rw [h3.fderiv, norm_smul]
  refine (mul_le_mul h8 h4 (norm_nonneg _) (by positivity)).trans ?_
  have h9 := mul_le_mul_of_nonneg_right (inv_anti₀ h6 h5)
    (show 0 ≤ 4 * N * (a ^ 2 * ‖q - p‖) * decayWeight a N p q by positivity)
  rw [div_eq_mul_inv]
  linarith

private theorem rate_le {N η ε r l d : ℝ} (hN : 0 ≤ N) (hη : 0 < η) (hε : 0 < ε) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (h : r ^ 2 ≤ l ^ 2 * (1 + 2 * (l * d)))
    (h' : 2 * N * ε * (1 + 2 * (4 * N / η)) ≤ η) :
    4 * N * ((ε * r) ^ 2 * d / (1 + (ε * r) ^ 2 * d ^ 2)) ≤ η * l := by
  have h0 : 0 < 1 + (ε * r) ^ 2 * d ^ 2 := by positivity
  rcases le_total (4 * N / η) (l * d) with h1 | h1
  · have h2 : 4 * N ≤ η * l * d := by rwa [div_le_iff₀' hη, ← mul_assoc] at h1
    rw [mul_div_assoc', div_le_iff₀ h0]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (ε * r) ^ 2 * d by positivity)
    have h4 : 0 ≤ η * l := by positivity
    linarith
  · have h2 : r ≤ l * (1 + 2 * (4 * N / η)) := by
      refine abs_le_of_sq_le_sq' (h.trans ?_) (by positivity) |>.2
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
      have h3 : 0 ≤ 4 * N / η := by positivity
      nlinarith
    have h3 : (ε * r) ^ 2 * d / (1 + (ε * r) ^ 2 * d ^ 2) ≤ ε * r / 2 := by
      rw [div_le_iff₀ h0]
      have h4 : 0 ≤ ε * r := by positivity
      nlinarith [mul_nonneg h4 (sq_nonneg (ε * r * d - 1))]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * N by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * N * ε by positivity)
    have h6 := mul_le_mul_of_nonneg_right h' hl
    linarith

/-- The weight changes slowly at the scale of the perturbation. -/
theorem exists_norm_fderiv_decayWeight_le (N : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ {c : ℝ → ℝ} {m : ℂ}, Differentiable ℝ c → (∀ t, |deriv c t| ≤ ‖m‖) → ∀ (p q : ℝ × ℂ) {r : ℝ},
      0 ≤ r → r ^ 2 = fieldSize (c p.1) m p.2 → ‖fderiv ℝ (decayWeight (ε * r) N p) q‖ ≤
        η * √(fieldSize (c q.1) m q.2) * decayWeight (ε * r) N p q := by
  have h1 : 0 < 2 * N * (1 + 2 * (4 * N / η)) + η := by positivity
  refine ⟨η / (2 * N * (1 + 2 * (4 * N / η)) + η), by positivity,
    div_le_one_of_le₀ (le_add_of_nonneg_left (by positivity)) h1.le,
    fun {c m} hc hcm p q r hr0 hr => (norm_fderiv_decayWeight_le q).trans
      (mul_le_mul_of_nonneg_right (rate_le (Nat.cast_nonneg N) hη (by positivity) hr0
        (Real.sqrt_nonneg _) (norm_nonneg _) ?_ ?_) (decayWeight_pos _ _ _ _).le)⟩
  · rw [hr, Real.sq_sqrt (by unfold fieldSize; positivity), norm_sub_rev]
    exact fieldSize_le_mul hc hcm p q
  · rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ h1]
    linarith [mul_self_nonneg η]

end Weight

theorem isAddHaarMeasure_volume : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddHaarMeasure

private theorem finrank_prod : Module.finrank ℝ (ℝ × ℂ) = 3 := by
  simp

/-- The integral of a power of the distance, scaled. -/
private theorem integral_one_add_le : ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ × ℂ) {r : ℝ}, 0 < r →
    Integrable (fun q => (1 + r * ‖q - p‖) ^ (-4 : ℝ)) ∧
      ∫ q, (1 + r * ‖q - p‖) ^ (-4 : ℝ) = C * (r ^ 3)⁻¹ := by
  have := isAddHaarMeasure_volume
  have h1 : Integrable fun q : ℝ × ℂ => (1 + ‖q‖) ^ (-4 : ℝ) :=
    integrable_one_add_norm (by rw [finrank_prod]; norm_num)
  refine ⟨∫ q : ℝ × ℂ, (1 + ‖q‖) ^ (-4 : ℝ), ?_, fun p {r} hr => ?_⟩
  · refine (integral_pos_iff_support_of_nonneg (fun q => by positivity) h1).2 ?_
    rw [Function.support_eq_univ fun q => (by positivity : (0:ℝ) < _).ne']
    simp
  · have h2 (q : ℝ × ℂ) : 1 + r * ‖q‖ = 1 + ‖r • q‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h3 : Integrable fun q : ℝ × ℂ => (1 + r * ‖q‖) ^ (-4 : ℝ) := by
      simp only [h2]
      exact h1.comp_smul hr.ne'
    refine ⟨h3.comp_sub_right p, ?_⟩
    rw [integral_sub_right_eq_self (fun q : ℝ × ℂ => (1 + r * ‖q‖) ^ (-4 : ℝ)) p]
    simp only [h2]
    rw [Measure.integral_comp_smul volume (fun q : ℝ × ℂ => (1 + ‖q‖) ^ (-4 : ℝ)) r, finrank_prod,
      abs_of_pos (by positivity), smul_eq_mul, mul_comm]

/-- The weight is bounded by a power of the distance. -/
theorem decayWeight_le {ε r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 ≤ r) (N : ℕ) (p q : ℝ × ℂ) :
    decayWeight (ε * r) N p q ≤ (2 / ε ^ 2) ^ N * ((1 + r * ‖q - p‖) ^ (2 * N))⁻¹ := by
  have h1 := mul_le_mul_of_nonneg_left (norm_sub_sq_le p q) (sq_nonneg r)
  have h2 : (1 + r * ‖q - p‖) ^ 2 ≤
      2 / ε ^ 2 * (1 + (ε * r) ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2)) := by
    have h3 : (1 + r * ‖q - p‖) ^ 2 ≤ 2 * (1 + r ^ 2 * ‖q - p‖ ^ 2) := by
      nlinarith [sq_nonneg (1 - r * ‖q - p‖)]
    have h4 : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_one₀ hε.le hε1
    have h5 : 2 / ε ^ 2 * (1 + (ε * r) ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2)) =
        2 * (1 / ε ^ 2) + 2 * (r ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2)) := by
      field_simp
    rw [h5]
    linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 N
  rw [← pow_mul, mul_pow] at h3
  rwa [decayWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
    mul_comm _ ((2 / ε ^ 2) ^ N)]

/-- The integral of the squares of the weight and of the size of the perturbation, times a power of
the distance. -/
theorem exists_integral_decay_le (K : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ → ℝ} {m : ℂ}, m ≠ 0 → Differentiable ℝ c →
      (∀ t, |deriv c t| ≤ ‖m‖) → ∀ (p : ℝ × ℂ) {r : ℝ}, 0 < r → r ^ 2 = fieldSize (c p.1) m p.2 →
        Integrable (fun q => (decayWeight (ε * r) (K + 2) p q *
          ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2)) ^ 2) ∧
          ∫ q, (decayWeight (ε * r) (K + 2) p q *
            ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2)) ^ 2 ≤ C * r := by
  obtain ⟨C, hC, h1⟩ := integral_one_add_le
  refine ⟨((2 / ε ^ 2) ^ (K + 2) * 2) ^ 2 * C, by positivity, fun {c m} hm hc hcm p r hr0 hr => ?_⟩
  obtain ⟨h2, h3⟩ := h1 p hr0
  have h4 (q : ℝ × ℂ) : (decayWeight (ε * r) (K + 2) p q *
      ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2)) ^ 2 ≤
        ((2 / ε ^ 2) ^ (K + 2) * 2) ^ 2 * r ^ 4 * (1 + r * ‖q - p‖) ^ (-4 : ℝ) := by
    have h5 := decayWeight_le hε hε1 hr0.le (K + 2) p q
    have h6 := fieldSize_le_mul hc hcm q p
    rw [← hr, Real.sqrt_sq hr0.le] at h6
    have h7 : 0 ≤ r * ‖q - p‖ := by positivity
    have h8 : decayWeight (ε * r) (K + 2) p q *
        ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2) ≤
          (2 / ε ^ 2) ^ (K + 2) * 2 * r ^ 2 * ((1 + r * ‖q - p‖) ^ 2)⁻¹ := by
      have h9 : fieldSize (c q.1) m q.2 ≤ r ^ 2 * (2 * (1 + r * ‖q - p‖)) :=
        h6.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r))
      refine (mul_le_mul h5 (mul_le_mul_of_nonneg_left h9 (by positivity))
        (mul_nonneg (by positivity) (fieldSize_pos hm _ _).le) (by positivity)).trans ?_
      have h10 : 1 ≤ 1 + r * ‖q - p‖ := by linarith
      generalize 1 + r * ‖q - p‖ = s at h10
      have h11 : (s ^ (2 * (K + 2)))⁻¹ * (s ^ K * s) ≤ (s ^ 2)⁻¹ := by
        rw [← pow_succ, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,
          le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ h10 (by omega)
      linarith [mul_le_mul_of_nonneg_left h11
        (show 0 ≤ (2 / ε ^ 2) ^ (K + 2) * 2 * r ^ 2 by positivity)]
    refine (pow_le_pow_left₀ (mul_nonneg (decayWeight_pos _ _ _ _).le (mul_nonneg (by positivity)
      (fieldSize_pos hm _ _).le)) h8 2).trans_eq ?_
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    generalize 1 + r * ‖q - p‖ = s
    ring
  have h5 : Continuous fun q => (decayWeight (ε * r) (K + 2) p q *
      ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2)) ^ 2 :=
    ((contDiff_decayWeight _ _ _).continuous.mul (((continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).norm)).pow K).mul (continuous_fieldSize.comp
        ((hc.continuous.comp continuous_fst).prodMk continuous_snd)))).pow 2
  have h6 := h2.const_mul (((2 / ε ^ 2) ^ (K + 2) * 2) ^ 2 * r ^ 4)
  have h7 : Integrable fun q => (decayWeight (ε * r) (K + 2) p q *
      ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2)) ^ 2 :=
    h6.mono' h5.aestronglyMeasurable (.of_forall fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h4 q)
  refine ⟨h7, (integral_mono h7 h6 h4).trans_eq ?_⟩
  rw [integral_const_mul, h3]
  field_simp

end SeibergWitten.ZeroLine
