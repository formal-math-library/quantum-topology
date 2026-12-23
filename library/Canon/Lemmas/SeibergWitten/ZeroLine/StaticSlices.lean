/-
Exact static solutions near the solutions on the planes across a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BetaBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticNear

/-!
# Exact solutions near the solutions on the planes

The spinor of the solutions on the planes across a line of zeros has a part `β` which is small near
the line where the component of the perturbation along it is positive. A pair which is near these
solutions compared with `β`, and whose error is not larger than theirs, is near an exact solution
in the same sense.

## Main results

* `SeibergWitten.ZeroLine.error_le_fieldSize`: the error is bounded by the size of the perturbation.
* `SeibergWitten.ZeroLine.exists_static_near_slices`: the exact solution.
-/

open Complex SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ} {c : ℝ → ℝ}

/-- Near a point the size of the perturbation is not much smaller than at the point. -/
private theorem fieldSize_le_add_mul (hc : Differentiable ℝ c) (hcm : ∀ t, |deriv c t| ≤ ‖m‖)
    (p q : ℝ × ℂ) : fieldSize (c p.1) m p.2 ≤
      (1 + 2 * (√(fieldSize (c p.1) m p.2) * ‖p - q‖)) * fieldSize (c q.1) m q.2 := by
  have h0 : 0 ≤ fieldSize (c q.1) m q.2 := by
    unfold fieldSize
    positivity
  rcases le_total (fieldSize (c p.1) m p.2) (fieldSize (c q.1) m q.2) with h1 | h1
  · exact h1.trans (le_mul_of_one_le_left h0 (le_add_of_nonneg_right (by positivity)))
  · refine (fieldSize_le_mul hc hcm p q).trans ?_
    rw [mul_comm]
    gcongr

/-- The error is bounded by the size of the perturbation. -/
theorem error_le_fieldSize (hm : m ≠ 0) (c : ℝ) (z : ℂ) :
    ‖m‖ * (‖z‖ + (√(fieldSize c m z))⁻¹) + max (-c) 0 ≤ 3 * fieldSize c m z := by
  have h0 := fieldSize_pos hm c z
  have h1 : fieldSize c m 0 ≤ fieldSize c m z := by
    unfold fieldSize
    gcongr
    simp
  have h2 : ‖m‖ * (√(fieldSize c m z))⁻¹ ≤ fieldSize c m z := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 h0)]
    exact (norm_le_fieldSize_mul_sqrt c m z).trans (by gcongr)
  have h3 : ‖m‖ * ‖z‖ + |c| ≤ fieldSize c m z := by
    unfold fieldSize
    have h4 : 0 ≤ ‖m‖ ^ (2 / 3 : ℝ) := by positivity
    linarith
  have h4 : max (-c) 0 ≤ |c| := max_le (neg_le_abs c) (abs_nonneg c)
  linarith

/-- Where the component `c` is positive, the error at nearby points is not much larger. -/
private theorem error_le (hm : m ≠ 0) (hc : Differentiable ℝ c) (hcm : ∀ t, |deriv c t| ≤ ‖m‖)
    {p : ℝ × ℂ} (hp : 0 ≤ c p.1) (q : ℝ × ℂ) {Λ : ℝ} (hΛ : Λ = √(fieldSize (c p.1) m p.2)) :
    ‖m‖ * (‖q.2‖ + (√(fieldSize (c q.1) m q.2))⁻¹) + max (-c q.1) 0 ≤
      8 * (‖m‖ * (‖p.2‖ + Λ⁻¹)) / fieldSize (c p.1) m p.2 * (1 + Λ * ‖p - q‖) ^ 3 *
        fieldSize (c q.1) m q.2 := by
  have hm0 := norm_pos_iff.2 hm
  have hp0 := fieldSize_pos hm (c p.1) p.2
  have hq0 := fieldSize_pos hm (c q.1) q.2
  have h1 := fieldSize_le_add_mul hc hcm p q
  have hΛ0 : 0 < Λ := hΛ ▸ Real.sqrt_pos.2 hp0
  rw [← hΛ] at h1
  obtain ⟨x, hx⟩ : ∃ x, x = Λ * ‖p - q‖ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ by positivity
  have hd : ‖p - q‖ = x * Λ⁻¹ := by
    rw [hx]
    field_simp
  rw [← hx] at h1 ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = √(fieldSize (c q.1) m q.2) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 hq0
  have h2 : r⁻¹ ≤ (1 + 2 * x) * Λ⁻¹ := by
    have h3 : Λ ≤ (1 + 2 * x) * r := by
      rw [hΛ]
      refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
      rw [mul_pow, hr, Real.sq_sqrt hq0.le]
      gcongr
      nlinarith
    rw [← div_eq_mul_inv, le_div_iff₀ hΛ0, inv_mul_le_iff₀ hr0, mul_comm r]
    exact h3
  have h3 : ‖q.2‖ ≤ ‖p.2‖ + x * Λ⁻¹ := by
    rw [← hd]
    have h4 := norm_snd_le (p - q)
    have h5 := norm_le_norm_add_norm_sub' q.2 p.2
    rw [norm_sub_rev] at h5
    exact h5.trans (add_le_add le_rfl h4)
  have h4 : max (-c q.1) 0 ≤ ‖m‖ * (x * Λ⁻¹) := by
    refine max_le ?_ (by positivity)
    have h5 := Convex.norm_image_sub_le_of_norm_deriv_le (f := c) (fun x _ => hc x)
      (fun x _ => hcm x) convex_univ (Set.mem_univ q.1) (Set.mem_univ p.1)
    rw [← hd]
    have h6 := mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) hm0.le
    rw [Real.norm_eq_abs] at h5
    have h7 := h5.trans h6
    linarith [le_abs_self (c p.1 - c q.1)]
  have h5 : ‖m‖ * (‖q.2‖ + r⁻¹) + max (-c q.1) 0 ≤ 4 * (1 + x) * (‖m‖ * (‖p.2‖ + Λ⁻¹)) := by
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) hm0.le
    have h7 : 0 ≤ (3 + 4 * x) * (‖m‖ * ‖p.2‖) := by positivity
    have h8 : 0 ≤ 3 * (‖m‖ * Λ⁻¹) := by positivity
    linarith
  rw [← hr]
  refine h5.trans ?_
  have h6 : 1 ≤ 2 * (1 + x) * fieldSize (c q.1) m q.2 / fieldSize (c p.1) m p.2 := by
    rw [le_div_iff₀ hp0]
    linarith
  have hX : 0 ≤ ‖m‖ * (‖p.2‖ + Λ⁻¹) := by positivity
  calc 4 * (1 + x) * (‖m‖ * (‖p.2‖ + Λ⁻¹))
      ≤ 4 * (1 + x) * (‖m‖ * (‖p.2‖ + Λ⁻¹)) *
        (2 * (1 + x) * fieldSize (c q.1) m q.2 / fieldSize (c p.1) m p.2) :=
        le_mul_of_one_le_right (by positivity) h6
    _ = 8 * (‖m‖ * (‖p.2‖ + Λ⁻¹)) / fieldSize (c p.1) m p.2 * (1 + x) ^ 2 *
        fieldSize (c q.1) m q.2 := by ring
    _ ≤ _ := by
      gcongr
      · linarith
      · norm_num

/-- **Exact static solutions** near a pair that is as near to the solutions on the planes as their
part `β` is large, and whose error is that of these solutions. -/
theorem exists_static_near_slices (hκ : 0 < κ) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {m : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ} {ε : ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, IsPotential κ (c t) m (g t)) →
    ε ≤ ε₀ → (∀ t, |deriv c t| ≤ ε * ‖m‖) → ∀ {w : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ w →
    (∀ t z, w (t, -z) = -w (t, z)) →
    ∀ {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))},
      ContDiff ℝ ∞ U → IsEquivariant U →
      (∀ p, ‖U p - planePair κ m g p‖ ≤ ε * ‖betaSection m (g p.1) p.2‖) →
      (∀ p, ‖staticValue κ c w U p‖ ≤
        ε * (‖m‖ * (‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹) + max (-c p.1) 0)) →
      ∃ V, ContDiff ℝ ∞ V ∧ (∀ p, staticValue κ c w (fun q => U q + V q) p = 0) ∧
        (∀ p, ‖V p‖ ≤ C * ε * ‖betaSection m (g p.1) p.2‖) ∧
        ∀ p η, (∀ q, ‖staticValue κ c w U q‖ ≤
          η * (1 + √(fieldSize (c p.1) m p.2) * ‖p - q‖) ^ 3 * fieldSize (c q.1) m q.2) →
            ‖V p‖ ≤ C * η * √(fieldSize (c p.1) m p.2) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h5⟩ := exists_static_near hκ 3
  obtain ⟨B, hB, hβ⟩ := exists_norm_betaSection_bounds hκ
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_sections_sq_le hκ
  obtain ⟨N, hN, hN1⟩ : ∃ N, N = √C₀ + 3 ∧ 1 ≤ N := ⟨_, rfl, by linarith [Real.sqrt_nonneg C₀]⟩
  refine ⟨min 1 (ε₁ / N), C₁ + C₁ * N * B + 8 * C₁ * B, by positivity, by positivity,
    fun {m c g ε} hm hc hg hε hcm {w} hw hwt {U} hU hUt h1 h2 => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hcm 0)) hm0
  have hε1 : N * ε ≤ ε₁ := by
    have h3 := hε.trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at h3
  have hf (q : ℝ × ℂ) := fieldSize_pos hm (c q.1) q.2
  obtain ⟨V, hV, -, hV0, hV1, hV2⟩ := h5 hm hc hg (fun t => (hcm t).trans (by
    gcongr
    exact (le_mul_of_one_le_left hε0 hN1).trans hε1)) hw hwt hU hUt hε1 (fun p => by
      refine (h1 p).trans ?_
      have h3 : ‖betaSection m (g p.1) p.2‖ ≤ √C₀ * √(fieldSize (c p.1) m p.2) := by
        rw [← Real.sqrt_mul hC₀.le]
        exact Real.le_sqrt_of_sq_le (h0 hm (hg p.1) p.2).2.1
      have h4 := mul_le_mul_of_nonneg_left h3 hε0
      have h6 : 0 ≤ 3 * ε * √(fieldSize (c p.1) m p.2) := by positivity
      rw [hN]
      linarith) fun p => by
        have h3 := mul_le_mul_of_nonneg_left (error_le_fieldSize hm (c p.1) p.2) hε0
        have h4 : 0 ≤ √C₀ * ε * fieldSize (c p.1) m p.2 := mul_nonneg (by positivity) (hf p).le
        rw [hN]
        linarith [h2 p]
  refine ⟨V, hV, hV0, fun p => ?_, fun p η hη => (hV2 p η hη).trans ?_⟩
  · have hb := norm_nonneg (betaSection m (g p.1) p.2)
    have hr := Real.sqrt_pos.2 (hf p)
    have k1 : 0 ≤ C₁ * (ε * ‖betaSection m (g p.1) p.2‖) := by positivity
    have k2 : 0 ≤ C₁ * N * B * (ε * ‖betaSection m (g p.1) p.2‖) := by positivity
    have k3 : 0 ≤ 8 * C₁ * B * (ε * ‖betaSection m (g p.1) p.2‖) := by positivity
    rcases le_total (c p.1) 0 with h3 | h3
    · have h4 := mul_le_mul_of_nonneg_left ((hβ hm (hg p.1) p.2).1 h3)
        (show 0 ≤ C₁ * (N * ε) by positivity)
      linarith [hV1 p]
    · have h4 := hV2 p (ε * (8 * (‖m‖ * (‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹)) /
        fieldSize (c p.1) m p.2)) fun q => by
          refine (h2 q).trans ((mul_le_mul_of_nonneg_left (error_le hm (hc.differentiable (by simp))
            (fun t => (hcm t).trans (mul_le_of_le_one_left hm0.le (hε.trans (min_le_left _ _))))
              h3 q rfl) hε0).trans_eq (by ring))
      have h6 := ((hβ hm (hg p.1) p.2).2 h3).1
      have h7 : ‖m‖ * (‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹) / √(fieldSize (c p.1) m p.2) ≤
          B * ‖betaSection m (g p.1) p.2‖ := by
        rwa [div_le_iff₀ hr, mul_assoc]
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 8 * C₁ * ε by positivity)
      have h9 {r S X : ℝ} (hr : 0 < r) (hS : r ^ 2 = S) :
          C₁ * (ε * (8 * X / S)) * r = 8 * C₁ * ε * (X / r) := by
        subst hS
        field_simp
      rw [h9 hr (Real.sq_sqrt (hf p).le)] at h4
      linarith
  · have h3 := (norm_nonneg _).trans (hη p)
    rw [mul_assoc] at h3
    have h4 : 0 ≤ η := nonneg_of_mul_nonneg_left h3 (mul_pos (by positivity) (hf p))
    gcongr
    have h5 : 0 ≤ C₁ * N * B + 8 * C₁ * B := by positivity
    linarith

end SeibergWitten.ZeroLine
