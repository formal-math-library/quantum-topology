/-
Two solutions with zeros near the end of a flat ray differ by a phase near its start.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.CriticalPhase
import Canon.Lemmas.SeibergWitten.FlatRay.PhaseAlong
import Canon.Lemmas.SeibergWitten.FlatRay.PhaseBefore
import Canon.Lemmas.SeibergWitten.FlatRay.PhaseOffRay
import Canon.Lemmas.SeibergWitten.FlatRay.PositionsAlong

/-!
# Two solutions with zeros near the end of a ray

For the field `(k, (1 - k') y, -z)` with `k t = c t ^ 3` and `c` small, two solutions whose zeros
lie near the ray far from its start are near each other everywhere near the start, up to a phase.
The unit of length at a point is its distance from the start, measured by the length of the field,
and `κ ^ (-1 / 3)` where this is smaller.

## Main result

* `SeibergWitten.FlatRay.exists_hasPhase_near_start`: **phases near the start of the ray**.
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.FlatRay

/-- The length of the field near a ray is at least about the distance from the start of the ray. -/
private theorem le_rayLength_cube {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2) {p : ℂ × ℂ}
    (hp : |p.1.im| ≤ 1 / 2) : |c * p.1.im ^ 3| ≤ rayLength (fun t => c * t ^ 3) p ∧
      ‖p.2‖ / 2 ≤ rayLength (fun t => c * t ^ 3) p := by
  refine ⟨Real.abs_le_sqrt ?_, Real.le_sqrt_of_sq_le ?_⟩
  · simp only [rayFst]
    nlinarith [sq_nonneg ‖raySnd (fun t => c * t ^ 3) p‖]
  · have h1 : deriv (fun t : ℝ => c * t ^ 3) p.1.im = 3 * c * p.1.im ^ 2 := by
      simp
      ring
    have h2 : |deriv (fun t : ℝ => c * t ^ 3) p.1.im * p.2.re| ≤ 1 / 2 * ‖p.2‖ := by
      rw [h1, abs_mul]
      refine mul_le_mul ?_ (abs_re_le_norm p.2) (abs_nonneg _) (by norm_num)
      rw [abs_mul, abs_of_pos (by positivity), abs_pow]
      nlinarith [abs_nonneg p.1.im]
    have h3 : ‖raySnd (fun t => c * t ^ 3) p‖ =
        1 / 2 * ‖conj p.2 - (deriv (fun t : ℝ => c * t ^ 3) p.1.im * p.2.re : ℝ)‖ := by
      rw [raySnd, norm_mul]
      simp
    have h4 := norm_sub_norm_le (conj p.2)
      (deriv (fun t : ℝ => c * t ^ 3) p.1.im * p.2.re : ℝ)
    rw [norm_conj, norm_real, Real.norm_eq_abs] at h4
    nlinarith [norm_nonneg p.2, sq_nonneg (rayFst (fun t => c * t ^ 3) p)]

/-- **Two solutions with zeros near the end of the ray** are near each other everywhere near the
start of the ray, up to a phase. -/
theorem exists_hasPhase_near_start : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ c₀ : ℝ,
    0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ ε R, 0 < ε → 0 < R → ∃ η K : ℝ, 0 < η ∧ ∀ {κ : ℝ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ}, K ≤ κ →
      (∀ i, IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) (A i) (α i) (β i)) →
      (∀ i, ∀ p : ℂ × ℂ, 1 / 2 ≤ p.1.im → p.1.im ≤ 1 → ‖p.2‖ < 2 →
        rayPart (fun t => c * t ^ 3) (α i) (β i) p = 0 → ‖p.2‖ ≤ η / √κ) →
      ∀ p : ℂ × ℂ, |p.1.im| ≤ 1 / 2 → ‖p.2‖ ≤ 1 →
        HasPhase ε R κ (rayLength (fun t => c * t ^ 3) p + κ ^ (-(1 / 3) : ℝ)) A α β p := by
  obtain ⟨D₁, h14⟩ := exists_hasPhase_off_ray
  obtain ⟨D₂, h15⟩ := exists_hasPhase_before
  obtain ⟨D₃, h16⟩ := exists_hasPhase_along
  obtain ⟨D₄, h17⟩ := exists_hasPhase_critical
  obtain ⟨D₅, h18⟩ := exists_norm_snd_le_along_ray
  refine ⟨max D₁ (max D₂ (max D₃ (max D₄ D₅))), fun D hD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨L₁, h14⟩ := h14 D hD.1
  obtain ⟨L₂, h15⟩ := h15 D hD.2.1
  obtain ⟨L₃, h16⟩ := h16 D hD.2.2.1
  obtain ⟨L₄, h17⟩ := h17 D hD.2.2.2.1
  obtain ⟨L₅, h18⟩ := h18 D hD.2.2.2.2
  refine ⟨max L₁ (max L₂ (max L₃ (max L₄ L₅))), fun L hL => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨c₁, δ₁, hc₁, hδ₁, h14⟩ := h14 L hL.1
  obtain ⟨δ₂, hδ₂, h15⟩ := h15 L hL.2.1
  obtain ⟨δ₃, hδ₃, h16⟩ := h16 L hL.2.2.1
  obtain ⟨c₄, hc₄, h17⟩ := h17 L hL.2.2.2.1
  obtain ⟨c₅, hc₅, h18⟩ := h18 L hL.2.2.2.2
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ :=
    ⟨min δ₁ (min δ₂ δ₃), by positivity, by simp⟩
  obtain ⟨c₂, hc₂, h15⟩ := h15 δ hδ hδ'.2.1
  obtain ⟨c₃, hc₃, h16⟩ := h16 δ hδ hδ'.2.2
  refine ⟨min (1 / 2) (min c₁ (min c₂ (min c₃ (min c₄ c₅)))), by positivity,
    fun c hc hcc ε R hε hR => ?_⟩
  simp only [le_min_iff] at hcc
  have hε2 := half_pos hε
  have hR2 := mul_pos two_pos hR
  obtain ⟨K₁, hK₁, h14⟩ := h14 c hc hcc.2.1 (ε / 2) (2 * R) hε2 hR2
  obtain ⟨K₂, hK₂, h15⟩ := h15 c hc hcc.2.2.1 (ε / 2) (2 * R) hε2 hR2
  obtain ⟨η, K₃, hη, hK₃, h16⟩ := h16 c hc hcc.2.2.2.1 (ε / 2) (2 * R) hε2 hR2
  let a := max 1 (max K₁ (max K₂ K₃))
  have ha : 1 ≤ a := le_max_left _ _
  let N := a * (1 + δ + 1 / δ)
  obtain ⟨K₄, h17⟩ := h17 c hc hcc.2.2.2.2.1 N (ε / 2) (2 * R) hε2 hR2
  obtain ⟨K₅, hK₅, h18⟩ := h18 c hc hcc.2.2.2.2.2 (η / 2) (half_pos hη)
  refine ⟨min (η / 2) (1 / K₅), max 1 (max K₄ K₅), by positivity,
    fun {κ A α β} hκ h hz p hp1 hp2 => ?_⟩
  simp only [max_le_iff] at hκ
  have hκ0 : 0 < κ := by linarith [hκ.1]
  set m := κ ^ (-(1 / 3) : ℝ)
  have hm : 0 < m := Real.rpow_pos_of_pos hκ0 _
  have hm3 : κ * m ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hκ0.ne']
  obtain ⟨hk, hz2⟩ := le_rayLength_cube hc hcc.1 hp1
  -- the bounds do not become worse if the unit of length grows
  have hunit {l : ℝ} (hl : 0 < l) (hll : l / 4 ≤ rayLength (fun t => c * t ^ 3) p + m)
      (h : HasPhase (ε / 2) (2 * R) κ l A α β p) :
      HasPhase ε R κ (rayLength (fun t => c * t ^ 3) p + m) A α β p :=
    hasPhase_of_le h hκ0 hl one_half_pos hR.le (by linarith) (by linarith) (by linarith)
  have hsmall {x K : ℝ} (hK : K ≤ a) (h : κ * x ^ 3 < K) : x ≤ a * m := by
    by_contra! hx
    have h1 : (a * m) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx.le 3
    have h2 : a ^ 3 ≤ κ * x ^ 3 := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hκ0.le)
      linear_combination -(a ^ 3) * hm3
    linarith [le_self_pow₀ ha three_ne_zero]
  have hcrit (h1 : |c * p.1.im ^ 3| ≤ N * m) (h2 : ‖p.2‖ ≤ N * m) :
      HasPhase ε R κ (rayLength (fun t => c * t ^ 3) p + m) A α β p :=
    hunit hm (by linarith [norm_nonneg p.2]) (h17 hκ.2.1 h h1 h2)
  have ham : 0 < a * m := by positivity
  have hN : N * m = a * m + δ * (a * m) + a * m / δ := by
    simp only [N]
    ring
  -- the zeros are near the ray
  have hzeros (i) (q : ℂ × ℂ) (h0 : 0 < q.1.im) (h1 : q.1.im ≤ 1)
      (_ : 1 ≤ κ * (c * q.1.im ^ 3) ^ 3) (h3 : ‖q.2‖ < 2)
      (h4 : rayPart (fun t => c * t ^ 3) (α i) (β i) q = 0) :
      ‖q.2‖ ≤ η / √(κ * (c * q.1.im ^ 3)) := by
    have h5 : 0 < √(κ * (c * q.1.im ^ 3)) := by positivity
    have h6 : √(κ * (c * q.1.im ^ 3)) ≤ √κ := by
      refine Real.sqrt_le_sqrt (mul_le_of_le_one_right hκ0.le ?_)
      nlinarith [pow_le_one₀ (n := 3) h0.le h1, hcc.1, pow_pos h0 3]
    have h7 : min (η / 2) (1 / K₅) / √κ ≤ η / 2 / √(κ * (c * q.1.im ^ 3)) :=
      div_le_div₀ (by positivity) (min_le_left _ _) h5 h6
    have h8 : η / √(κ * (c * q.1.im ^ 3)) = η / 2 / √(κ * (c * q.1.im ^ 3)) +
        η / 2 / √(κ * (c * q.1.im ^ 3)) := by ring
    have h9 : 0 < η / 2 / √(κ * (c * q.1.im ^ 3)) := by positivity
    rcases le_total (1 / 2) q.1.im with h10 | h10
    · linarith [hz i q h10 h1 h3 h4]
    · have h11 := h18 hκ.2.2 (H := min (η / 2) (1 / K₅) / √κ) (by positivity) ?_ (h i) (hz i) q h0
        h10 h3 h4
      · linarith
      · have h12 : 1 ≤ √κ := Real.one_le_sqrt.2 hκ.1
        rw [mul_div_assoc', div_le_one (by positivity)]
        refine le_trans ?_ h12
        have h13 := mul_le_mul_of_nonneg_left (min_le_right (η / 2) (1 / K₅)) hK₅.le
        rwa [mul_one_div_cancel hK₅.ne'] at h13
  by_cases h1 : |c * p.1.im ^ 3| ≤ δ * ‖p.2‖
  · by_cases h2 : K₁ ≤ κ * ‖p.2‖ ^ 3
    · have h3 : 0 < ‖p.2‖ := (norm_nonneg _).lt_of_ne' fun h => by
        rw [h] at h2
        norm_num at h2
        linarith
      exact hunit h3 (by linarith) (h14 h hp1 hp2 (h1.trans (by gcongr; exact hδ'.1)) h2)
    · have h3 := hsmall (by simp [a]) (not_le.1 h2)
      have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
      have h5 : 0 < a * m / δ := by positivity
      exact hcrit (by linarith) (by linarith [mul_pos hδ ham])
  · rw [not_le] at h1
    have h0 : 0 < |c * p.1.im ^ 3| := (by positivity : 0 ≤ δ * ‖p.2‖).trans_lt h1
    by_cases h2 : max K₂ K₃ ≤ κ * |c * p.1.im ^ 3| ^ 3
    · rw [max_le_iff] at h2
      rcases lt_trichotomy p.1.im 0 with h3 | h3 | h3
      · exact hunit h0 (by linarith) (h15 h (abs_le.1 hp1).1 h3 h2.1 h1.le)
      · simp [h3] at h0
      · rw [abs_of_pos (by positivity)] at h0 h1 h2 hk
        exact hunit h0 (by linarith) (h16 h hzeros h3 (abs_le.1 hp1).2 h2.2 h1.le)
    · have h3 := hsmall (by simp [a]) (not_le.1 h2)
      have h4 : ‖p.2‖ ≤ a * m / δ := (le_div_iff₀ hδ).2 (by linarith)
      have h5 : 0 < a * m / δ := by positivity
      exact hcrit (by linarith [mul_pos hδ ham]) (by linarith [mul_pos hδ ham])

end SeibergWitten.FlatRay
