/-
The distance from a line of zeros as a weight near the ray of vortices.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.DistanceWeight
import Canon.Lemmas.SeibergWitten.ZeroLine.NearEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.SliceError

/-!
# The part `β` near the ray of vortices

Near the ray of vortices the part `β` of the solutions along a line of zeros is bounded by the size
of the perturbation times the distance from the line. So the estimate with this distance as a weight
bounds the terms with `β` in the linearised equations.

## Main result

* `SeibergWitten.ZeroLine.exists_integral_weights_le`: both bounds.
-/

open Complex MeasureTheory SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

/-- The part `β` of the solutions near the ray of vortices. -/
private theorem exists_norm_betaSection_sq_mul_le (hκ : 0 < κ) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {c l : ℝ} {m z : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → 0 < l → ‖z‖ ≤ K * l →
      ‖m‖ * l ≤ K * (c + ‖m‖ ^ (2 / 3 : ℝ)) →
        ‖betaSection m g z‖ ^ 2 * l ^ 2 ≤ C * (1 + fieldSize c m z * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sections_sq_le hκ
  refine ⟨C * (2 + 2 * K ^ 2) * (4 * K ^ 2) + 8 * K ^ 2 * (4 / κ + 1) + 1, by positivity,
    fun {c l m z g} hm hg hl hz hK => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  set a : ℝ := ‖m‖ ^ (2 / 3 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha3 : a ^ 3 = ‖m‖ ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
  have hF : fieldSize c m z = |c| + ‖m‖ * ‖z‖ + a := rfl
  have hF0 := fieldSize_pos hm c z
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg z).trans hz) hl
  have h1 : 0 ≤ fieldSize c m z * ‖z‖ ^ 2 := by positivity
  have h0 : 0 ≤ 8 * K ^ 2 * (4 / κ + 1) := by positivity
  rcases le_or_gt c a with hc | hc
  · have h2 : |c| ≤ a := by
      refine abs_le.2 ⟨?_, hc⟩
      have h4 := lt_of_mul_lt_mul_left
        ((mul_zero K).trans_lt ((mul_pos hm0 hl).trans_le hK)) hK0
      linarith
    have h3 : a * l ^ 2 ≤ 4 * K ^ 2 := by
      have h4 : ‖m‖ * l ≤ K * (2 * a) := hK.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
      have h5 := pow_le_pow_left₀ (by positivity) h4 2
      refine le_of_mul_le_mul_left ?_ (pow_pos ha0 2)
      calc a ^ 2 * (a * l ^ 2) = (‖m‖ * l) ^ 2 := by rw [mul_pow, ← ha3]; ring
        _ ≤ _ := h5.trans_eq (by ring)
    have h4 : ‖m‖ * ‖z‖ ≤ 2 * K ^ 2 * a := by
      calc ‖m‖ * ‖z‖ ≤ ‖m‖ * (K * l) := mul_le_mul_of_nonneg_left hz hm0.le
        _ = K * (‖m‖ * l) := by ring
        _ ≤ K * (K * (2 * a)) := mul_le_mul_of_nonneg_left
          (hK.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)) hK0
        _ = _ := by ring
    have h5 : ‖betaSection m g z‖ ^ 2 ≤ C * (2 + 2 * K ^ 2) * a := by
      refine (h hm hg z).2.1.trans ?_
      rw [mul_assoc, hF]
      exact mul_le_mul_of_nonneg_left (by linarith) hC.le
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg l)
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C * (2 + 2 * K ^ 2) by positivity)
    have h9 : 0 ≤ C * (2 + 2 * K ^ 2) * (4 * K ^ 2) := by positivity
    linarith [mul_nonneg (add_nonneg (add_nonneg h9 h0) zero_le_one) h1]
  · have hc0 := ha0.trans hc
    have h2 := hg.le_exp hκ hm hc0 z
    have h3 : ‖betaSection m g z‖ ^ 2 * c ≤ ‖m‖ ^ 2 * (2 * (4 / (κ * c) + ‖z‖ ^ 2)) := by
      have h4 : c / (2 * (4 / (κ * c) + ‖z‖ ^ 2)) ≤ Real.exp (2 * g z) :=
        (div_le_div_of_nonneg_right (le_growth c m z) (by positivity)).trans h2
      rw [div_le_iff₀ (by positivity)] at h4
      rw [(norm_sections_sq m g z).2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rwa [inv_mul_le_iff₀ (Real.exp_pos _)]
    have h4 : (‖m‖ * l) ^ 2 ≤ (K * (2 * c)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hK.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)) 2
    have h5 : ‖betaSection m g z‖ ^ 2 * l ^ 2 ≤ 8 * K ^ 2 * (4 / κ + c * ‖z‖ ^ 2) := by
      refine le_of_mul_le_mul_right ?_ hc0
      calc ‖betaSection m g z‖ ^ 2 * l ^ 2 * c = ‖betaSection m g z‖ ^ 2 * c * l ^ 2 := by ring
        _ ≤ ‖m‖ ^ 2 * (2 * (4 / (κ * c) + ‖z‖ ^ 2)) * l ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg l)
        _ = (‖m‖ * l) ^ 2 * (2 * (4 / (κ * c) + ‖z‖ ^ 2)) := by ring
        _ ≤ (K * (2 * c)) ^ 2 * (2 * (4 / (κ * c) + ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by field_simp; ring
    have h6 : c * ‖z‖ ^ 2 ≤ fieldSize c m z * ‖z‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hF, abs_of_pos hc0]
      linarith [mul_nonneg hm0.le (norm_nonneg z)]
    refine h5.trans ?_
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 8 * K ^ 2 by positivity)
    have h9 := mul_nonneg (show 0 ≤ 8 * K ^ 2 * (4 / κ) by positivity) h1
    have h10 := mul_nonneg (show 0 ≤ C * (2 + 2 * K ^ 2) * (4 * K ^ 2) by positivity)
      (add_nonneg zero_le_one h1)
    have h11 : 0 ≤ 8 * K ^ 2 := by positivity
    linarith

/-- Functions with compact support and their derivatives are integrable with a weight. -/
theorem integrable_mul_parts {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℂ → ℂ → V}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) {f : ℂ × ℂ → ℝ} (hf : Continuous f) :
    (Integrable fun p : ℂ × ℂ => f p * ‖x p.1 p.2‖ ^ 2) ∧
      (Integrable fun p : ℂ × ℂ => f p * ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2) ∧
        Integrable fun p : ℂ × ℂ => f p * ‖fderiv ℝ (x p.1) p.2‖ ^ 2 := by
  refine ⟨integrable_of_eq_zero hxc hxc (hf.mul (hx.continuous.norm.pow 2)) fun p hp _ => ?_,
    integrable_of_eq_zero hxc hxc (hf.mul ((continuous_fderiv_parts hx).1.norm.pow 2)) fun p hp _ =>
      ?_, integrable_of_eq_zero hxc hxc (hf.mul ((continuous_fderiv_parts hx).2.norm.pow 2))
        fun p hp _ => ?_⟩ <;> simp [fderiv_parts_eq_zero hx hp]

variable {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
  {T : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}

/-- Solutions up to terms of order zero vanish off the support of the pair. -/
theorem eq_zero_of_norm_sub_le (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2) {f : ℂ → ℂ → ℝ}
    (h : ∀ b z, ‖T b z - baseHessian κ m g x y b z‖ ≤ f b z * (‖x b z‖ + ‖y b z‖)) {p : ℂ × ℂ}
    (hp : p ∉ tsupport fun p : ℂ × ℂ => x p.1 p.2) (hq : p ∉ tsupport fun p : ℂ × ℂ => y p.1 p.2) :
    T p.1 p.2 = 0 := by
  have h1 := h p.1 p.2
  rw [(baseHessian_eq_zero hx hy hp hq).2, (fderiv_parts_eq_zero hx hp).1,
    (fderiv_parts_eq_zero hy hq).1, norm_zero, add_zero, mul_zero, sub_zero] at h1
  exact norm_le_zero_iff.1 h1

/-- The weights in the estimate. -/
theorem integrable_weights (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) (hc : Continuous c) :
    Integrable fun p : ℂ × ℂ => ‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 *
      (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) + ‖fderiv ℝ (x p.1) p.2‖ ^ 2 +
        ‖fderiv ℝ (y p.1) p.2‖ ^ 2) := by
  have h1 : Continuous fun p : ℂ × ℂ => fieldSize (c p.1) m p.2 :=
    continuous_fieldSize.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  refine integrable_of_eq_zero hxc hyc ((continuous_snd.norm.pow 2).mul (((h1.mul
    ((hx.continuous.norm.pow 2).add (hy.continuous.norm.pow 2))).add
      ((continuous_fderiv_parts hx).2.norm.pow 2)).add
        ((continuous_fderiv_parts hy).2.norm.pow 2))) fun p hp hq => ?_
  simp [(fderiv_parts_eq_zero hx hp).1, (fderiv_parts_eq_zero hy hq).1,
    (fderiv_parts_eq_zero hx hp).2.2, (fderiv_parts_eq_zero hy hq).2.2]

/-- **The part `β` near the ray of vortices** and the distance from the line of zeros as weights. -/
theorem exists_integral_weights_le (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {l R : ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) → (∀ b, IsPotential κ (c b) m (g b)) → 0 < l →
      ∀ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
        (T : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → Continuous (fun p : ℂ × ℂ => T p.1 p.2) →
        (∀ b z, ‖T b z - baseHessian κ m g x y b z‖ ≤
          ε * √(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖)) →
        (∀ b z, x b z ≠ 0 ∨ y b z ≠ 0 →
          ‖z‖ ≤ K * l ∧ ‖m‖ * l ≤ K * (c b + ‖m‖ ^ (2 / 3 : ℝ))) →
        ∫ p : ℂ × ℂ, (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ≤ (l * R) ^ 2 →
        ∫ p : ℂ × ℂ, ‖T p.1 p.2‖ ^ 2 ≤ R ^ 2 →
        ∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) +
            ‖fderiv ℝ (x p.1) p.2‖ ^ 2 + ‖fderiv ℝ (y p.1) p.2‖ ^ 2) ≤ C * (l * R) ^ 2 ∧
          ∫ p : ℂ × ℂ, ‖betaSection m (g p.1) p.2‖ ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ≤
            C * R ^ 2 := by
  obtain ⟨ε, C₁, hε, hC₁, h⟩ := exists_integral_norm_sq_mul_le hκ
  refine ⟨ε, hε, fun K => ?_⟩
  obtain ⟨C₂, hC₂, h'⟩ := exists_norm_betaSection_sq_mul_le hκ K
  refine ⟨C₁ * (K ^ 2 + 1) + C₂ * (1 + C₁ * (K ^ 2 + 1)), by positivity,
    fun {m c g l R} hm hc hcm hg hl x y T hx hy hxc hyc hT hTS hK hxy hTR => ?_⟩
  have hβ : Continuous fun p : ℂ × ℂ => betaSection m (g p.1) p.2 := continuous_const.mul
    (continuous_ofReal.comp (contDiff_potential hκ hm hc hg).continuous.neg.rexp)
  have hT0 {p : ℂ × ℂ} := eq_zero_of_norm_sub_le hx hy hTS (p := p)
  have hTz (p : ℂ × ℂ) (hp : T p.1 p.2 ≠ 0) : ‖p.2‖ ≤ K * l := by
    have h1 : IsClosed {p : ℂ × ℂ | ‖p.2‖ ≤ K * l} :=
      isClosed_le continuous_snd.norm continuous_const
    by_contra h2
    exact hp (hT0 (fun h3 => h2 (closure_minimal (fun q hq => (hK q.1 q.2 (.inl hq)).1) h1 h3))
      fun h3 => h2 (closure_minimal (fun q hq => (hK q.1 q.2 (.inr hq)).1) h1 h3))
  have hi1 : Integrable fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2 :=
    (integrable_norm_sq hx.continuous hxc).add (integrable_norm_sq hy.continuous hyc)
  have hiT : Integrable fun p : ℂ × ℂ => ‖T p.1 p.2‖ ^ 2 :=
    integrable_of_eq_zero hxc hyc (hT.norm.pow 2) fun p hp hq => by simp [hT0 hp hq]
  have hi2 := integrable_weights (m := m) hx hy hxc hyc hc.continuous
  have hi3 : Integrable fun p : ℂ × ℂ =>
      ‖p.2‖ ^ 2 * ‖T p.1 p.2‖ ^ 2 + ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2 := by
    simp only [add_assoc]
    exact (integrable_of_eq_zero hxc hyc ((continuous_snd.norm.pow 2).mul (hT.norm.pow 2))
      fun p hp hq => by simp [hT0 hp hq]).add hi1
  have h2 : ∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 *
      (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) + ‖fderiv ℝ (x p.1) p.2‖ ^ 2 +
        ‖fderiv ℝ (y p.1) p.2‖ ^ 2) ≤ C₁ * (K ^ 2 + 1) * (l * R) ^ 2 := by
    refine (integral_prod _ hi2).trans_le ((h hm hc hcm hg x y T hx hy hxc hyc hT hTS).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((integral_prod _ hi3).symm.trans_le ?_) hC₁.le
    have h3 := integral_mono (g := fun p : ℂ × ℂ => (K * l) ^ 2 * ‖T p.1 p.2‖ ^ 2 +
      (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2)) hi3 ((hiT.const_mul _).fun_add hi1) fun p => ?_
    · rw [integral_add (hiT.const_mul _) hi1, integral_const_mul] at h3
      refine h3.trans ?_
      linarith [mul_le_mul_of_nonneg_left hTR (sq_nonneg (K * l))]
    · dsimp only
      rw [add_assoc]
      refine add_le_add_left ?_ _
      rcases eq_or_ne (T p.1 p.2) 0 with h4 | h4
      · simp [h4]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hTz p h4) 2)
          (sq_nonneg _)
  refine ⟨h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (sq_nonneg _)), ?_⟩
  have hi4 : Integrable fun p : ℂ × ℂ => ‖betaSection m (g p.1) p.2‖ ^ 2 *
      (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) := by
    simp only [mul_add]
    exact (integrable_mul_parts hx hxc (hβ.norm.pow 2)).1.add
      (integrable_mul_parts hy hyc (hβ.norm.pow 2)).1
  have h3 := integral_mono (hi4.const_mul (l ^ 2)) ((hi1.fun_add hi2).const_mul C₂) fun p => ?_
  · rw [integral_const_mul, integral_const_mul, integral_add hi1 hi2] at h3
    refine le_of_mul_le_mul_left (h3.trans ((mul_le_mul_of_nonneg_left (add_le_add hxy h2)
      hC₂.le).trans ?_)) (pow_pos hl 2)
    have h5 : 0 ≤ C₁ * (K ^ 2 + 1) * (l * R) ^ 2 := by positivity
    linarith
  · have hF0 := fieldSize_pos hm (c p.1) p.2
    dsimp only
    rcases eq_or_ne (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) 0 with h4 | h4
    · rw [h4, mul_zero, mul_zero]
      positivity
    · have h5 : x p.1 p.2 ≠ 0 ∨ y p.1 p.2 ≠ 0 := by
        by_contra h6
        obtain ⟨h7, h8⟩ := not_or.1 h6
        exact h4 (by simp [not_not.1 h7, not_not.1 h8])
      have h6 := mul_le_mul_of_nonneg_right
        (h' hm (hg p.1) hl (hK p.1 p.2 h5).1 (hK p.1 p.2 h5).2)
        (add_nonneg (sq_nonneg ‖x p.1 p.2‖) (sq_nonneg ‖y p.1 p.2‖))
      have h8 : 0 ≤ C₂ * (‖p.2‖ ^ 2 * (‖fderiv ℝ (x p.1) p.2‖ ^ 2 +
        ‖fderiv ℝ (y p.1) p.2‖ ^ 2)) := by positivity
      linarith

end SeibergWitten.ZeroLine
