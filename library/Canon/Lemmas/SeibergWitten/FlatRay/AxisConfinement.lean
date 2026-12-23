/-
The zeros of a solution along a flat ray are near the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AlongZeros
import Canon.Lemmas.SeibergWitten.FlatRay.RayPart
import Canon.Lemmas.SeibergWitten.MovingField.Confinement

/-!
# Confinement near a flat ray

Consider a solution over a large disc, for the field near a ray on which it points forward, whose
zeros are at most at the distance one from the ray. If the field is nearly constant along the ray,
then the zeros are as near to the ray as we like.

## Main result

* `SeibergWitten.FlatRay.exists_norm_snd_le`
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The distance of the zeros from the ray after `j` steps. -/
private theorem exists_norm_snd_lt_pow (δ : ℝ) (j : ℕ) : ∀ R : ℝ, ∃ M θ : ℝ, R ≤ M ∧ 0 < θ ∧
    ∀ D, ∃ K : ℝ, ∀ {m : ℕ} {κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ},
      K ≤ κ → ContDiff ℝ ∞ k → (∀ t, |t| < M → 0 < k t ∧ k t ≤ δ ∧ |deriv k t| ≤ θ ∧
        |iteratedDeriv 2 k t| ≤ θ) → IsAxisSolution m D M κ k A α β →
      ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) 2, ‖rayPart k α β p‖ ^ 2 < 3 / 4 →
        ‖p.2‖ < (1 / 4) ^ j := by
  induction j with
  | zero =>
    refine fun R => ⟨R, 1, le_rfl, one_pos, fun D => ⟨0, fun _ _ _ h p hp h1 => ?_⟩⟩
    by_contra! h2
    exact (h.le_norm_sq p hp (by simpa using h2)).not_gt h1
  | succ j ih =>
    intro R
    set l : ℝ := (1 / 4) ^ j with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨δ₁, L, hδ₁, hL, hc⟩ := exists_confinement δ (m := l * -(I / 2)) (by simp [hl0.ne'])
    obtain ⟨M, θ, hM, hθ, h1⟩ := ih (R + L)
    refine ⟨M, min θ (δ₁ / 2), by linarith, by positivity, fun D => ?_⟩
    obtain ⟨D', hD'⟩ := exists_isThickSolution_comp_turn D hl0
    obtain ⟨K₁, hK₁, hc⟩ := hc D'
    obtain ⟨K₂, h1⟩ := h1 D
    refine ⟨max K₂ (K₁ / l ^ 2), fun {m κ k A α β} hκ hk hk1 h p hp hp1 => ?_⟩
    replace h1 := h1 ((le_max_left _ _).trans hκ) hk (fun t ht => (hk1 t ht).imp_right
      (And.imp_right fun h => ⟨h.1.trans (min_le_left _ _), h.2.trans (min_le_left _ _)⟩)) h
    have hp2 : ‖p.2‖ < l := h1 p ⟨ball_subset_ball (by linarith) hp.1, hp.2⟩ hp1
    by_contra! h3
    -- the solution at the scale `l` near `p`
    set φ : ℂ × ℂ → ℂ × ℂ := fun q => (p.1, 0) + l • q with hφ
    have hφ2 (q : ℂ × ℂ) : (φ q).2 = l * q.2 := by simp [hφ]
    have hφ1 (q : ℂ × ℂ) (hq : ‖q.1‖ < L) : ‖(φ q).1‖ < R + L := by
      have h4 : (φ q).1 = p.1 + l * q.1 := by simp [hφ]
      have h5 := norm_add_le p.1 (l * q.1)
      have h6 := mem_ball_zero_iff.1 hp.1
      rw [norm_mul, norm_real, Real.norm_of_nonneg hl0.le] at h5
      rw [h4]
      nlinarith [norm_nonneg q.1]
    have hl2 (q : ℂ × ℂ) : ‖(φ q).2‖ = l * ‖q.2‖ := by
      rw [hφ2, norm_mul, norm_real, Real.norm_of_nonneg hl0.le]
    have ht : turn 1 0 = .id ℝ (ℂ × ℂ) := by
      ext <;> simp [turn_apply]
    have hT := hD' (a := 1) (b := 0) (p.1, 0) (by simp) h.isThickSolution
    simp only [ht, map_one, one_mul, map_zero, zero_mul, add_zero, sub_zero,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id] at hT
    set U : Set (ℂ × ℂ) := {q | ‖q.1‖ < L ∧ 1 / 8 < ‖q.2‖ ∧ ‖q.2‖ < 2}
    have hUo : IsOpen U := (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const))
    have hUM (q : ℂ × ℂ) (hq : q ∈ U) : φ q ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.2 ((hφ1 q hq.1).trans_le hM), mem_ball_zero_iff.2 (by
        rw [hl2]
        nlinarith [hq.2.2, norm_nonneg q.2])⟩
    have hk2 (q : ℂ × ℂ) (hq : q ∈ U) :=
      hk1 (φ q).1.im ((abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 (hUM q hq).1))
    have hv (q : ℂ × ℂ) (hq : q ∈ U) := norm_sq_rayVacuum (k := k) (p := φ q)
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hk2 q hq).1)
    have h4 := hc (κ := l ^ 2 * κ) (by
        rw [← div_le_iff₀' (by positivity)]
        exact (le_max_right _ _).trans hκ)
      ⟨hT.isVacuumOn.subset hUo hUM, hT.isSolutionOn.mono hUM,
        fun Q hQ hQU => hT.integral_defect_le Q hQ (hQU.trans hUM),
        fun Q hQ hQU => hT.integral_curvature_le Q hQ (hQU.trans hUM)⟩
      (fun q hq => ?_) (fun q hq hq1 => ?_) (0, (l⁻¹ : ℝ) * p.2) (by simp) ?_ ?_
    · have h5 : φ (0, (l⁻¹ : ℝ) * p.2) = p := by
        ext1
        · simp [hφ]
        · simp [hφ2, hl0.ne']
      have h6 : 3 / 4 ≤ ‖rayPart k α β (φ (0, (l⁻¹ : ℝ) * p.2))‖ ^ 2 := h4
      rw [h5] at h6
      exact h6.not_gt hp1
    · have h5 : HasFDerivAt φ (l • .id ℝ (ℂ × ℂ)) q :=
        ((ContinuousLinearMap.id ℝ (ℂ × ℂ)).hasFDerivAt.const_smul l).const_add _
      have h6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ × ℂ → E}
          (hg : ContDiff ℝ ∞ g) (hfg : ∀ q ∈ U, f q = g (φ q)) (x : ℂ × ℂ) :
          fderiv ℝ f q x = l • fderiv ℝ g (φ q) x := by
        have h7 : HasFDerivAt (fun q => g (φ q)) _ q :=
          ((hg.differentiable (by simp)) (φ q)).hasFDerivAt.comp q h5
        rw [(Filter.eventuallyEq_of_mem (hUo.mem_nhds hq) hfg).fderiv_eq, h7.fderiv]
        simp
      obtain ⟨k1, k2, k3, k4⟩ := hk2 q hq
      have hq2 : ‖(φ q).2‖ ≤ 2 := (mem_ball_zero_iff.1 (hUM q hq).2).le
      have h7 := (le_min_iff.1 k3).2
      have h8 := (le_min_iff.1 k4).2
      have h9 (z : ℂ) : l * -(I / 2) * conj z = -(I / 2) * conj (l * z) := by
        rw [map_mul, conj_ofReal]
        ring
      refine ⟨?_, ?_, fun x => ⟨?_, ?_⟩⟩
      · exact (congrArg abs (hv q hq).1).trans_le ((abs_of_pos k1).trans_le k2)
      · refine (congrArg (fun z => ‖z - _‖) (hv q hq).2).trans_le ?_
        rw [h9, ← hφ2, norm_raySnd_sub, abs_mul]
        have := mul_le_mul h7 ((abs_re_le_norm _).trans hq2) (abs_nonneg _) (by positivity)
        linarith
      · rw [h6 (contDiff_rayFst hk) fun q hq => (hv q hq).1]
        have h10 (p : ℂ × ℂ) : fderiv ℝ (rayFst k) p x = deriv k p.1.im * x.1.im := by
          have h11 : HasFDerivAt (rayFst k) (deriv k p.1.im • imCLM ∘L .fst ℝ ℂ ℂ) p :=
            (hk.differentiable (by simp) p.1.im).hasDerivAt.comp_hasFDerivAt p
              (imCLM ∘L .fst ℝ ℂ ℂ).hasFDerivAt
          rw [h11.fderiv]
          rfl
        have h11 := mul_le_mul h7 ((abs_im_le_norm _).trans (norm_fst_le x)) (abs_nonneg _)
          (by positivity)
        rw [h10, smul_eq_mul, abs_mul, abs_of_pos hl0, abs_mul]
        refine (mul_le_of_le_one_left (by positivity) hl1).trans (h11.trans ?_)
        gcongr
        linarith
      · rw [h6 (contDiff_raySnd hk) fun q hq => (hv q hq).2, mul_assoc, real_smul, ← mul_sub,
          norm_mul, norm_real, Real.norm_of_nonneg hl0.le]
        refine (mul_le_of_le_one_left (norm_nonneg _) hl1).trans
          ((norm_fderiv_raySnd_sub_le hk _ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)))
        have := mul_le_mul h8 ((abs_re_le_norm _).trans hq2) (abs_nonneg _) (by positivity)
        linarith
    · exact not_lt.1 fun h5 => ((h1 (φ q) ⟨mem_ball_zero_iff.2 (hφ1 q hq.1), (hUM q hq).2⟩
        h5).trans_le (by rw [hl2]; nlinarith)).false
    · rw [pow_succ', ← hl] at h3
      simpa [abs_of_pos hl0, inv_mul_eq_div, le_div_iff₀ hl0] using h3
    · simpa [abs_of_pos hl0, inv_mul_eq_div, div_lt_one hl0] using hp2

/-- **Confinement**: the zeros are near the ray. -/
theorem exists_norm_snd_le (δ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ M θ : ℝ, 2 ≤ M ∧ 0 < θ ∧ ∀ D, ∃ K : ℝ,
    ∀ {m : ℕ} {κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, K ≤ κ →
      ContDiff ℝ ∞ k → (∀ t, |t| < M → 0 < k t ∧ k t ≤ δ ∧ |deriv k t| ≤ θ ∧
        |iteratedDeriv 2 k t| ≤ θ) → IsAxisSolution m D M κ k A α β →
      ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2, ‖rayPart k α β p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ η := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨M, θ, hM, hθ, h1⟩ := exists_norm_snd_lt_pow δ j 2
  refine ⟨M, θ, hM, hθ, fun D => ?_⟩
  obtain ⟨K, h1⟩ := h1 D
  exact ⟨K, fun hκ hk hk1 h p hp hp1 => (h1 hκ hk hk1 h p hp hp1).le.trans hj.le⟩

end SeibergWitten.FlatRay
