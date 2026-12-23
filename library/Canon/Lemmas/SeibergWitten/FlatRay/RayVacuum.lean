/-
The field near a flat ray is the square of a spinor away from the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Field
import Canon.Lemmas.SeibergWitten.MovingField.UniformVacuum

/-!
# The vacuum of the field near a flat ray

Away from the ray the field is the square of a spinor without zeros, with bounds that depend on the
distance from the ray only. A solution whose zeros are near the ray is near multiples of this
spinor.

## Main results

* `SeibergWitten.FlatRay.exists_isVacuumOn_ray`: the vacuum.
* `SeibergWitten.FlatRay.IsFlatProfile.le_norm_firstPart_sq`,
  `SeibergWitten.FlatRay.IsRaySolution.le_norm_firstPart_sq`: the part of a solution along the
  vacuum.
-/

open Complex Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L δ κ η : ℝ} {k : ℝ → ℝ} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The component of the field along the ray is small. -/
theorem IsFlatProfile.abs_rayFst_le (h : IsFlatProfile δ L k) (hp : ‖p.1‖ < L) :
    |rayFst k p| ≤ δ := by
  have h1 := h.abs_iteratedDeriv_le _ ((abs_im_le_norm _).trans_lt hp) 0 (by norm_num)
  rwa [iteratedDeriv_zero] at h1

/-- The length of a vacuum is that of the field. -/
theorem norm_sq_add_norm_sq_eq_rayLength (hc : ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p)
    (hw : conj (s p) * t p = raySnd k p) : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 = rayLength k p := by
  rw [rayLength, ← hc, ← hw, norm_mul, norm_conj, ← Real.sqrt_sq (by positivity :
    0 ≤ ‖s p‖ ^ 2 + ‖t p‖ ^ 2)]
  congr 1
  ring

/-- **The vacuum of the field near a ray**, away from the ray. -/
theorem exists_isVacuumOn_ray (hη : 0 < η) : ∃ D' : ℝ, ∀ {L : ℝ} {k : ℝ → ℝ},
    IsFlatProfile (1 / 100) L k → ∃ s t : ℂ × ℂ → ℂ,
      IsVacuumOn D' {p ∈ ball 0 L ×ˢ ball 0 2 | η < ‖p.2‖} s t ∧
        ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2, η < ‖p.2‖ →
          ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p ∧ conj (s p) * t p = raySnd k p := by
  obtain ⟨D', hD'⟩ := exists_isVacuumOn_of_bounds (10 + 4 / η ^ 2)
  refine ⟨D', fun {L k} hk => ?_⟩
  have hU : IsOpen {p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 | η < ‖p.2‖} :=
    (isOpen_ball.prod isOpen_ball).inter (isOpen_lt continuous_const continuous_snd.norm)
  have hη2 : 0 < 4 / η ^ 2 := by positivity
  have h1 (p : ℂ × ℂ) (hp : p ∈ {p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 | η < ‖p.2‖}) :
      3 / 4 * η ^ 2 ≤ 4 * ‖raySnd k p‖ ^ 2 ∧ 1 ≤ (10 + 4 / η ^ 2) *
        (√(rayFst k p ^ 2 + 4 * ‖raySnd k p‖ ^ 2) + rayFst k p) := by
    have hp1 : ‖p.1‖ < L := mem_ball_zero_iff.1 hp.1.1
    have hp2 : ‖p.2‖ < 2 := mem_ball_zero_iff.1 hp.1.2
    have hp3 : η < ‖p.2‖ := hp.2
    have h1 := hk.norm_raySnd_bounds hp1
    have h2 := abs_le.1 (hk.abs_rayFst_le hp1)
    have h3 : 3 / 4 * η ^ 2 ≤ 4 * ‖raySnd k p‖ ^ 2 := by
      nlinarith
    have h4 : 4 * ‖raySnd k p‖ ^ 2 ≤ 5 := by
      nlinarith [norm_nonneg (raySnd k p)]
    refine ⟨h3, ?_⟩
    generalize rayFst k p = c at *
    set m := √(c ^ 2 + 4 * ‖raySnd k p‖ ^ 2)
    have h5 : m ^ 2 = c ^ 2 + 4 * ‖raySnd k p‖ ^ 2 := Real.sq_sqrt (by positivity)
    have h6 : 0 ≤ m := Real.sqrt_nonneg _
    have h7 : m ≤ 5 / 2 := by nlinarith
    have h8 : |c| < m := abs_lt_of_sq_lt_sq (by nlinarith) h6
    have h9 := abs_lt.1 h8
    have h10 : (m + c) * (m - c) = 4 * ‖raySnd k p‖ ^ 2 := by linear_combination h5
    have h11 : 3 / 4 * η ^ 2 ≤ 3 * (m + c) := by nlinarith
    have h12 : 1 ≤ 4 / η ^ 2 * (m + c) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      linarith
    linarith
  obtain ⟨s, t, h2, h3⟩ := hD' hU (contDiff_rayFst hk.contDiff).contDiffOn
    (contDiff_raySnd hk.contDiff).contDiffOn (fun p hp => by
      refine ⟨?_, fun n hn => ?_⟩
      · have h2 : 1 ≤ 4 / η ^ 2 * (4 * ‖raySnd k p‖ ^ 2) := by
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          linarith [(h1 p hp).1, sq_nonneg η]
        have h3 : 0 ≤ 4 / η ^ 2 * rayFst k p ^ 2 := by positivity
        linarith [sq_nonneg (rayFst k p), sq_nonneg ‖raySnd k p‖]
      · have h2 := hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 hp.1.1)
          (mem_ball_zero_iff.1 hp.1.2) hn
        exact ⟨by linarith, by linarith⟩)
    (.inl fun p hp => (h1 p hp).2)
  exact ⟨s, t, h2, fun p hp hpη => h3 p ⟨hp, hpη⟩⟩

/-- **The part along the vacuum** of a spinor whose square is near the field. -/
theorem IsFlatProfile.le_norm_firstPart_sq (hk : IsFlatProfile (1 / 100) L k) (hp : ‖p.1‖ < L)
    (h1 : 1 / 2 ≤ ‖p.2‖) (h : ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16)
    (hc : ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p) (hw : conj (s p) * t p = raySnd k p) :
    3 / 4 ≤ ‖firstPart s t α β p‖ ^ 2 := by
  have h2 := hk.norm_raySnd_bounds hp
  have h3 := abs_le.1 (hk.abs_rayFst_le hp)
  have h5 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2 = rayFst k p ^ 2 + 4 * ‖raySnd k p‖ ^ 2 := by
    rw [← hc, ← hw, norm_mul, norm_conj]
    ring
  have h6 : ‖conj (s p) * α p + conj (t p) * β p‖ ^ 2 = (‖s p‖ * ‖α p‖) ^ 2 +
      (‖t p‖ * ‖β p‖) ^ 2 + 2 * (conj (raySnd k p) * (conj (α p) * β p)).re := by
    rw [← hw]
    simp only [mul_pow, Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
      conj_im]
    ring
  have h7 : 2 * (‖raySnd k p‖ * ‖conj (α p) * β p‖) ≤
      (‖s p‖ * ‖α p‖) ^ 2 + (‖t p‖ * ‖β p‖) ^ 2 := by
    rw [← hw, norm_mul, norm_mul, norm_conj, norm_conj]
    linarith [sq_nonneg (‖s p‖ * ‖α p‖ - ‖t p‖ * ‖β p‖)]
  have h8 : ‖raySnd k p‖ ^ 2 - ‖raySnd k p‖ * (‖p.2‖ / 16) ≤
      (conj (raySnd k p) * (conj (α p) * β p)).re := by
    have h9 : (conj (raySnd k p) * (conj (α p) * β p)).re = ‖raySnd k p‖ ^ 2 +
        (conj (raySnd k p) * (conj (α p) * β p - raySnd k p)).re := by
      rw [mul_sub, sub_re, conj_mul', ← ofReal_pow, ofReal_re]
      ring
    have h10 := (abs_le.1 (abs_re_le_norm (conj (raySnd k p) *
      (conj (α p) * β p - raySnd k p)))).1
    rw [norm_mul, norm_conj] at h10
    have h11 := mul_le_mul_of_nonneg_left h (norm_nonneg (raySnd k p))
    linarith
  have h9 : ‖raySnd k p‖ - ‖p.2‖ / 16 ≤ ‖conj (α p) * β p‖ := by
    have := norm_sub_norm_le (raySnd k p) (conj (α p) * β p)
    rw [norm_sub_rev] at this
    linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (norm_nonneg (raySnd k p))
  have h11 : 0 < (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2 := by nlinarith
  rw [firstPart, norm_div, norm_real, div_pow, Real.norm_eq_abs, sq_abs, le_div_iff₀ h11, h5, h6]
  nlinarith

/-- The same for a solution whose zeros are near the ray. -/
theorem IsRaySolution.le_norm_firstPart_sq (hk : IsFlatProfile (1 / 100) L k)
    (h : IsRaySolution D L κ k A α β) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2)
    (h1 : 1 ≤ ‖p.2‖) (hc : ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p)
    (hw : conj (s p) * t p = raySnd k p) : 3 / 4 ≤ ‖firstPart s t α β p‖ ^ 2 :=
  hk.le_norm_firstPart_sq (mem_ball_zero_iff.1 hp.1) (by linarith) (h.le_norm_sq p hp h1).1 hc hw

end SeibergWitten.FlatRay
