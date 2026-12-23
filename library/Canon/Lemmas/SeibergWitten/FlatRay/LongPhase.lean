/-
The phase of solutions that are nearly as long as the field off a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.LongOffRay
import Canon.Lemmas.SeibergWitten.FlatRay.RayVacuum
import Canon.Lemmas.SeibergWitten.FlatRay.Winding
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureNearZeros
import Canon.Lemmas.SeibergWitten.MovingField.LongSpinor

/-!
# The phase of long solutions

Where a solution is nearly as long as the field, it is near a multiple of the vacuum. For the
solutions that we consider this holds off the half of a flat ray. So their first part winds once
round the ray.

## Main results

* `SeibergWitten.FlatRay.exists_norm_sub_le_of_isLongOffRay`,
  `SeibergWitten.FlatRay.exists_norm_sub_le_of_im_le`: such a solution is near the field.
* `SeibergWitten.FlatRay.exists_phase_of_isLongOffRay`: the phase.
-/

open Complex Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L κ ε : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- A weaker bound for the length. -/
theorem IsLongOffRay.mono {ε' : ℝ} (h : IsLongOffRay D ε L κ k A α β) (hε : ε ≤ ε') :
    IsLongOffRay D ε' L κ k A α β where
  isSolutionOn := h.isSolutionOn
  integral_le := h.integral_le
  rayLength_le p hp hp' := (h.rayLength_le p hp (hp'.imp hε.trans fun h => by linarith)).trans
    (by gcongr)

/-- Where a solution is nearly as long as the field, it is near the field. -/
private theorem exists_norm_sub_le_of_isVacuumOn (D : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {s t α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)} {p : ℂ × ℂ}, K ≤ κ → IsVacuumOn D U s t →
        (∀ p ∈ U, ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p ∧ conj (s p) * t p = raySnd k p) →
        IsSolutionOn κ (rayFst k) (raySnd k) U A α β → closedBall p r ⊆ U →
        rayLength k p ≤ ‖α p‖ ^ 2 + ‖β p‖ ^ 2 + ε →
          |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p| ≤ δ ∧ ‖conj (α p) * β p - raySnd k p‖ ≤ δ := by
  obtain ⟨ε, K, hε, hK, H⟩ := exists_norm_sub_le D hr hδ
  refine ⟨ε, K, hε, hK, fun {κ k s t α β A U p} hκ hst hf h hp hε' => ?_⟩
  obtain ⟨hc, hw⟩ := hf p (hp (mem_closedBall_self hr.le))
  rw [← hc, ← hw]
  refine H κ hκ hst (h.congr (fun q hq => (hf q hq).1) fun q hq => (hf q hq).2) hp ?_
  rw [defect, norm_sq_add_norm_sq_eq_rayLength hc hw]
  linarith

/-- Points near a point of the domain. -/
private theorem mem_of_mem_closedBall {η : ℝ} (hη : 0 < η) (hp1 : ‖p.1‖ ≤ L - η)
    (hp2 : ‖p.2‖ ≤ 2 - η) {q : ℂ × ℂ} (hq : q ∈ closedBall p (η / 4)) :
    q ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 ∧ ‖q.1 - p.1‖ ≤ η / 4 ∧ ‖q.2 - p.2‖ ≤ η / 4 := by
  rw [mem_closedBall, dist_eq_norm] at hq
  have h1 : ‖q.1 - p.1‖ ≤ η / 4 := (norm_fst_le (q - p)).trans hq
  have h2 : ‖q.2 - p.2‖ ≤ η / 4 := (norm_snd_le (q - p)).trans hq
  refine ⟨⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩, h1, h2⟩
  · linarith [norm_le_norm_add_norm_sub' q.1 p.1]
  · linarith [norm_le_norm_add_norm_sub' q.2 p.2]

/-- **Off the ray** a long solution is near the field. -/
theorem exists_norm_sub_le_of_isLongOffRay {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, K ≤ κ → IsFlatProfile (1 / 100) L k →
        IsLongOffRay D ε L κ k A α β → ‖p.1‖ ≤ L - η → ‖p.2‖ ≤ 2 - η → η ≤ ‖p.2‖ →
          |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p| ≤ δ ∧ ‖conj (α p) * β p - raySnd k p‖ ≤ δ := by
  obtain ⟨D', H₁⟩ := exists_isVacuumOn_ray (half_pos hη)
  obtain ⟨ε, K, hε, hK, H₂⟩ := exists_norm_sub_le_of_isVacuumOn D' (r := η / 4) (by positivity) hδ
  refine ⟨min ε η, K, lt_min hε hη, hK, fun {D L κ k α β A p} hκ hk h hp1 hp2 hp3 => ?_⟩
  obtain ⟨s, t, hst, hf⟩ := H₁ hk
  have hp {q} (hq : q ∈ closedBall p (η / 4)) := mem_of_mem_closedBall hη hp1 hp2 hq
  refine H₂ hκ hst (fun p hp => hf p hp.1 hp.2) (h.isSolutionOn.subset fun p hp => hp.1)
    (fun q hq => ⟨(hp hq).1, ?_⟩) ((h.rayLength_le p (hp (mem_closedBall_self (by positivity))).1
      (.inl ((min_le_right _ _).trans hp3))).trans (by gcongr; exact min_le_left _ _))
  linarith [(hp hq).2.2, norm_le_norm_add_norm_sub q.2 p.2]

/-- **The vacuum near the ray**, where the component of the field along the ray is not small. -/
theorem exists_isVacuumOn_of_le {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ D' : ℝ, ∀ {L : ℝ} {k : ℝ → ℝ}
    {V : Set (ℂ × ℂ)}, IsFlatProfile (1 / 100) L k → IsOpen V → V ⊆ ball 0 L ×ˢ ball 0 2 →
      (∀ p ∈ V, k₁ ≤ rayFst k p) ∨ (∀ p ∈ V, rayFst k p ≤ -k₁) → ∃ s t : ℂ × ℂ → ℂ,
        IsVacuumOn D' V s t ∧
          ∀ p ∈ V, ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p ∧ conj (s p) * t p = raySnd k p := by
  obtain ⟨D', H⟩ := exists_isVacuumOn_of_bounds (10 + 1 / k₁ ^ 2 + 1 / k₁)
  refine ⟨D', fun {L k V} hk hV hVL h => ?_⟩
  have h1 {x : ℝ} (hx : k₁ ≤ x) (w : ℂ) : 1 ≤ (10 + 1 / k₁ ^ 2 + 1 / k₁) *
      (√(x ^ 2 + 4 * ‖w‖ ^ 2) + x) := by
    have h2 : 1 ≤ 1 / k₁ * x := by rwa [div_mul_eq_mul_div, one_mul, one_le_div hk₁]
    have h3 : 0 ≤ √(x ^ 2 + 4 * ‖w‖ ^ 2) := Real.sqrt_nonneg _
    have h4 : 0 < 1 / k₁ ^ 2 := by positivity
    have h5 : 0 < 1 / k₁ := by positivity
    nlinarith [mul_nonneg (by positivity : 0 ≤ 10 + 1 / k₁ ^ 2 + 1 / k₁) h3]
  refine H hV (contDiff_rayFst hk.contDiff).contDiffOn (contDiff_raySnd hk.contDiff).contDiffOn
    (fun p hp => ⟨?_, fun n hn => ?_⟩) (h.imp (fun h p hp => h1 (h p hp) _) fun h p hp => ?_)
  · have h2 : k₁ ^ 2 ≤ rayFst k p ^ 2 := by
      rw [← sq_abs (rayFst k p)]
      exact pow_le_pow_left₀ hk₁.le (le_abs'.2 (h.symm.imp (fun h => h p hp) fun h => h p hp)) 2
    have h3 : 1 ≤ 1 / k₁ ^ 2 * rayFst k p ^ 2 := by
      rwa [div_mul_eq_mul_div, one_mul, one_le_div (by positivity)]
    have h4 : 0 ≤ (10 + 1 / k₁) * rayFst k p ^ 2 := by positivity
    have h5 : 0 ≤ (10 + 1 / k₁ ^ 2 + 1 / k₁) * (4 * ‖raySnd k p‖ ^ 2) := by positivity
    linarith
  · have h2 := hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 (hVL hp).1)
      (mem_ball_zero_iff.1 (hVL hp).2) hn
    have h4 : 0 < 1 / k₁ ^ 2 := by positivity
    have h5 : 0 < 1 / k₁ := by positivity
    exact ⟨by linarith, by linarith⟩
  · have h2 := h1 (x := -rayFst k p) (by linarith [h p hp]) (raySnd k p)
    rwa [neg_sq, ← sub_eq_add_neg] at h2

/-- **Before the zero of the field** a long solution is near the field everywhere. -/
theorem exists_norm_sub_le_of_im_le {τ k₁ η δ : ℝ} (hτ : 0 ≤ τ) (hk₁ : 0 < k₁) (hη : 0 < η)
    (hδ : 0 < δ) : ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, K ≤ κ → IsFlatProfile (1 / 100) L k →
        (∀ t, τ ≤ t → t < L → k (-t) ≤ -k₁) → IsLongOffRay D ε L κ k A α β →
        ‖p.1‖ ≤ L - η → ‖p.2‖ ≤ 2 - η → p.1.im ≤ -(τ + η) →
          |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p| ≤ δ ∧ ‖conj (α p) * β p - raySnd k p‖ ≤ δ := by
  obtain ⟨D', H₁⟩ := exists_isVacuumOn_of_le hk₁
  obtain ⟨ε, K, hε, hK, H₂⟩ := exists_norm_sub_le_of_isVacuumOn D' (r := η / 4) (by positivity) hδ
  refine ⟨min ε η, K, lt_min hε hη, hK, fun {D L κ k α β A p} hκ hk hk' h hp1 hp2 hp3 => ?_⟩
  have hU : IsOpen {p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 | p.1.im < -τ} :=
    (isOpen_ball.prod isOpen_ball).inter
      (isOpen_lt (continuous_im.comp continuous_fst) continuous_const)
  obtain ⟨s, t, hst, hf⟩ := H₁ hk hU (fun p hp => hp.1) (.inr fun p hp => by
    have h1 := hk' (-p.1.im) (by linarith [hp.2]) ((neg_le_abs _).trans_lt
      ((abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hp.1.1)))
    rwa [neg_neg] at h1)
  have hp {q} (hq : q ∈ closedBall p (η / 4)) := mem_of_mem_closedBall hη hp1 hp2 hq
  refine H₂ hκ hst hf (h.isSolutionOn.subset fun p hp => hp.1) (fun q hq => ⟨(hp hq).1, ?_⟩)
    ((h.rayLength_le p (hp (mem_closedBall_self (by positivity))).1 (.inr ?_)).trans
      (by gcongr; exact min_le_left _ _))
  · have h4 := (le_abs_self _).trans ((abs_im_le_norm (q.1 - p.1)).trans (hp hq).2.1)
    rw [sub_im] at h4
    linarith
  · linarith [min_le_right ε η]

/-- **The phase** of a long solution: it winds once round the ray. -/
theorem exists_phase_of_isLongOffRay {k₁ r : ℝ} (hk₁ : 0 < k₁) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, 1 ≤ L → K ≤ κ → IsFlatProfile (1 / 100) L k →
        (∀ t, 1 / 4 ≤ t → t < L → k (-t) ≤ -k₁) → IsLongOffRay D ε L κ k A α β →
          ∃ ξ : ℂ × ℂ → ℝ,
            ContDiffOn ℝ ∞ ξ {p ∈ ball 0 (L - r) ×ˢ ball 0 (2 - r) | 1 / 2 < ‖p.2‖} ∧
            ∀ p ∈ ball (0 : ℂ) (L - r) ×ˢ ball (0 : ℂ) (2 - r), 1 / 2 < ‖p.2‖ →
              α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p) := by
  obtain ⟨ε₁, K₁, hε₁, hK₁, H₁⟩ := exists_norm_sub_le_of_isLongOffRay (δ := 1 / 32) hr (by norm_num)
  obtain ⟨ε₂, K₂, hε₂, hK₂, H₂⟩ := exists_norm_sub_le_of_im_le (τ := 1 / 4) (η := r) (δ := k₁ / 2)
    (by norm_num) hk₁ hr (by positivity)
  refine ⟨min ε₁ ε₂, max K₁ K₂, lt_min hε₁ hε₂, lt_max_of_lt_left hK₁,
    fun {D L κ k α β A} hL hκ hk hk' h => ?_⟩
  have hx : ‖-(1 / 2) * I‖ = 1 / 2 := by simp
  have hx' : (-(1 / 2) * I).im = -(1 / 2) := by simp
  have hLr : ball (0 : ℂ) (L - r) ×ˢ ball (0 : ℂ) (2 - r) ⊆ ball 0 L ×ˢ ball 0 2 :=
    Set.prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  refine exists_phase_of_snd_ne_zero (x₀ := -(1 / 2) * I) (k := k) ⟨hk.contDiff, fun t ht =>
    hk.abs_iteratedDeriv_le t (by linarith)⟩ (h.isSolutionOn.contDiffOn_first.mono hLr)
    (h.isSolutionOn.contDiffOn_second.mono hLr) (fun p hp hp' => ?_)
    (mem_ball_zero_iff.2 (by linarith)) fun z hz h0 => ?_
  · have h1 := (H₁ ((le_max_left _ _).trans hκ) hk (h.mono (min_le_left _ _))
      (mem_ball_zero_iff.1 hp.1).le (mem_ball_zero_iff.1 hp.2).le (by linarith)).2
    linarith
  · have h1 := (H₂ (p := (-(1 / 2) * I, z)) ((le_max_right _ _).trans hκ) hk hk'
      (h.mono (min_le_right _ _)) (by linarith) (mem_ball_zero_iff.1 hz).le (by linarith)).1
    have h2 := hk' (1 / 2) (by norm_num) (by linarith)
    have h3 : rayFst k (-(1 / 2) * I, z) = k (-(1 / 2)) := congrArg k hx'
    rw [h0, norm_zero, h3] at h1
    linarith [le_abs_self (‖α (-(1 / 2) * I, z)‖ ^ 2 - 0 ^ 2 - k (-(1 / 2))),
      sq_nonneg ‖α (-(1 / 2) * I, z)‖]

end SeibergWitten.FlatRay
