/-
The second part of the spinor near a line of zeros has no zeros.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies

/-!
# The second part of the spinor near a line of zeros

On a disc let the product of `ᾱ` and `β` be near a multiple of `z̄`, and let `α` wind once round the
boundary. If `β` is small at a point, then it is small near it, so the point is near the origin, and
`α` is large on a small circle round the origin. So `α` does not wind round this circle. But it has
no zeros between the two circles.

## Main result

* `SeibergWitten.ZeroLine.exists_le_norm_second`
-/

open Complex EmbeddedContact.Ends Metric Set
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.ZeroLine

/-- **The second part has no zeros** in the plane if the product of the parts is near `m z̄` and the
first part winds once. -/
theorem exists_le_norm_second {m : ℂ} {K : ℝ} (hm : m ≠ 0) (hK : 0 < K) :
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ ∀ (α β : ℂ → ℂ) (ξ : ℂ → ℝ),
      (∀ x ∈ closedBall (0 : ℂ) K, ‖α x‖ ≤ K ∧ ‖conj (α x) * β x - m * conj x‖ ≤ ε ∧
        ∀ y ∈ closedBall (0 : ℂ) K,
          ‖α x - α y‖ ≤ K * ‖x - y‖ ∧ ‖β x - β y‖ ≤ K * ‖x - y‖) →
      ContinuousOn ξ (sphere 0 K) → (∀ x ∈ sphere (0 : ℂ) K, α x * K = ‖α x‖ * x * exp (I * ξ x)) →
        ∀ x ∈ closedBall (0 : ℂ) K, δ₀ ≤ ‖β x‖ := by
  have hM : 0 < ‖m‖ := norm_pos_iff.2 hm
  obtain ⟨ρ, hρ, hρK, hρm⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ K ∧ 32 * K ^ 2 * ρ ≤ ‖m‖ :=
    ⟨min K (‖m‖ / (32 * K ^ 2)), by positivity, min_le_left _ _, by
      have h := min_le_right K (‖m‖ / (32 * K ^ 2))
      rw [le_div_iff₀ (by positivity)] at h
      linarith⟩
  refine ⟨‖m‖ * ρ / 4, min (2 * K * ρ) (‖m‖ * ρ / (4 * K)), by positivity, by positivity,
    fun α β ξ h hξ hα x hx => not_lt.1 fun hβ => ?_⟩
  have hprod : ∀ y ∈ closedBall (0 : ℂ) K, ‖m‖ * ‖y‖ - ‖m‖ * ρ / 4 ≤ ‖α y‖ * ‖β y‖ := fun y hy => by
    have h1 := norm_sub_norm_le (m * conj y) (conj (α y) * β y)
    rw [norm_sub_rev, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj] at h1
    linarith [(h y hy).2.1]
  have hx' : ‖x‖ < ρ := not_le.1 fun hρx => by
    have h1 := mul_le_mul (h x hx).1 (hβ.le.trans (min_le_right _ _)) (norm_nonneg _) hK.le
    have h2 : K * (‖m‖ * ρ / (4 * K)) = ‖m‖ * ρ / 4 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hρx hM.le
    linarith [hprod x hx, mul_pos hM hρ]
  set F : ℝ × ℝ → ℂ := fun q => α (q.1 * exp (2 * Real.pi * q.2 * I)) with hF
  have hn : ∀ s t : ℝ, ‖(s : ℂ) * exp (2 * Real.pi * t * I)‖ = |s| := fun s t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : (2 * Real.pi * t * I : ℂ) = (2 * Real.pi * t : ℝ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hb : ∀ s ∈ Icc ρ K, ∀ t : ℝ, (s : ℂ) * exp (2 * Real.pi * t * I) ∈ closedBall (0 : ℂ) K :=
    fun s hs t => by
      rw [mem_closedBall_zero_iff, hn, abs_of_pos (hρ.trans_le hs.1)]
      exact hs.2
  have hF0 : ∀ s ∈ Icc ρ K, ∀ t, F (s, t) ≠ 0 := fun s hs t h0 => by
    have h1 := hprod _ (hb s hs t)
    rw [show α (s * exp (2 * Real.pi * t * I)) = 0 from h0, norm_zero, zero_mul, hn,
      abs_of_pos (hρ.trans_le hs.1)] at h1
    have h3 := mul_le_mul_of_nonneg_left hs.1 hM.le
    linarith [mul_pos hM hρ]
  have hαc : ContinuousOn α (closedBall 0 K) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨K, hK.le⟩) fun y hy z hz => by
      rw [dist_eq_norm, dist_eq_norm]
      exact ((h y hy).2.2 z hz).1).continuousOn
  have hFc : ContinuousOn F (Icc ρ K ×ˢ univ) :=
    hαc.comp (by fun_prop) fun q hq => hb q.1 hq.1 q.2
  have hper : ∀ s ∈ Icc ρ K, ∀ t, F (s, t + 1) = F (s, t) := fun s _ t => by
    have : (2 * Real.pi * (t + 1 : ℝ) * I : ℂ) = 2 * Real.pi * t * I + 2 * Real.pi * I := by
      push_cast
      ring
    simp only [hF]
    rw [this, exp_add, exp_two_pi_mul_I, mul_one]
  have hK' : K ∈ Icc ρ K := right_mem_Icc.2 hρK
  have hρ' : ρ ∈ Icc ρ K := left_mem_Icc.2 hρK
  have hKw : HasWinding (fun t => F (K, t)) 1 1 := by
    have hs : ∀ t : ℝ, (K : ℂ) * exp (2 * Real.pi * t * I) ∈ sphere (0 : ℂ) K := fun t => by
      rw [mem_sphere_zero_iff_norm, hn, abs_of_pos hK]
    refine ⟨hF0 K hK', fun t => t + ξ (K * exp (2 * Real.pi * t * I)) / (2 * Real.pi),
      continuous_id.add ((hξ.comp_continuous (by fun_prop) hs).div_const _), fun t => ?_, ?_⟩
    · have h1 := hα _ (hs t)
      have h2 : (2 * Real.pi * (t + ξ (K * exp (2 * Real.pi * t * I)) / (2 * Real.pi) : ℝ) * I :
          ℂ) = 2 * Real.pi * t * I + I * ξ (K * exp (2 * Real.pi * t * I)) := by
        push_cast
        field_simp
      rw [h2, exp_add]
      refine mul_right_cancel₀ (ofReal_ne_zero.2 hK.ne') (h1.trans ?_)
      simp only [hF]
      ring
    · simp
  have hρw : HasWinding (fun t => F (ρ, t)) 1 0 := by
    have h0 := hF0 ρ hρ' 0
    have hc : Continuous fun t => F (ρ, t) :=
      hFc.comp_continuous (by fun_prop) fun t => ⟨hρ', mem_univ t⟩
    have hg : HasWinding (fun _ => F (ρ, 0)) 1 0 := by
      refine ⟨fun _ => h0, fun _ => arg (F (ρ, 0)) / (2 * Real.pi), continuous_const, fun _ => ?_,
        by simp⟩
      have h1 : (2 * Real.pi * (arg (F (ρ, 0)) / (2 * Real.pi) : ℝ) : ℂ) = arg (F (ρ, 0)) := by
        push_cast
        field_simp
      rw [h1, norm_mul_exp_arg_mul_I]
    refine hg.of_norm_sub_lt continuous_const rfl hc (by simpa using hper ρ hρ' 0) (r := 1)
      fun t => ?_
    have hy := hb ρ hρ'
    have hyn : ∀ t : ℝ, ‖(ρ : ℂ) * exp (2 * Real.pi * t * I)‖ = ρ := fun t => by
      rw [hn, abs_of_pos hρ]
    have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq
      (congrArg₂ (· + ·) (hyn t) (hyn 0))) hK.le
    have h2 := ((h _ (hy t)).2.2 _ (hy 0)).1.trans h1
    have h3 := mul_le_mul_of_nonneg_left ((norm_sub_le _ x).trans
      (add_le_add (hyn 0).le hx'.le)) hK.le
    have h4 := (norm_le_norm_add_norm_sub' _ (β x)).trans (add_le_add
      (hβ.le.trans (min_le_left _ _)) (((h _ (hy 0)).2.2 x hx).2.trans h3))
    have h5 := (hprod _ (hy 0)).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    rw [hyn] at h5
    have h6 : 6 * (K * ρ) ≤ ‖F (ρ, 0)‖ := by
      refine le_of_mul_le_mul_right ?_ (show 0 < 4 * K * ρ by positivity)
      have h7 := mul_le_mul_of_nonneg_right hρm hρ.le
      simp only [hF]
      linarith
    rw [ofReal_one, one_mul, one_mul]
    refine lt_of_le_of_lt h2 (lt_of_lt_of_le ?_ h6)
    linarith [mul_pos hK hρ]
  have h1 := hKw.of_isPreconnected isPreconnected_Icc hFc hF0 one_pos hper hK' hρ'
  exact absurd (h1.unique hρw) one_ne_zero

end SeibergWitten.ZeroLine
