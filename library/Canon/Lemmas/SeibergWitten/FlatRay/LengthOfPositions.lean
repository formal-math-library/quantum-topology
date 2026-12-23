/-
The length of solutions along a flat ray is determined by their zeros.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.NearAxis
import Canon.Lemmas.SeibergWitten.MovingField.FarLength
import Canon.Lemmas.SeibergWitten.VortexLine.Profile

/-!
# Lengths from positions

Two solutions along a flat ray on which the field does not vanish have nearly the same length over
the ray, if their zeros are near the ray in lengths `1 / √κ`: it is the length of the radial vortex
at the distance from the ray.

## Main result

* `SeibergWitten.FlatRay.exists_abs_norm_rayPart_sub_le`
-/

open Complex Filter Metric SeibergWitten.MovingField
open SeibergWitten.VortexLine SeibergWitten.VortexPosition
open scoped Topology

noncomputable section

namespace SeibergWitten.FlatRay

/-- The least length of vectors with a given second coordinate, on the ray. -/
private theorem isLeast_fieldFrame {k : ℝ → ℝ} (h : 0 < k 0) (c : ℂ) :
    IsLeast {s | ∃ x : ℂ × ℂ, (fieldFrame (rayVacuumFst k) (rayVacuumSnd k) (0, 0) x).2 = c ∧
      s = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2} ((√(k 0) * ‖c‖) ^ 2) := by
  have h1 : raySnd k (0, 0) = 0 := by simp [raySnd]
  have h2 : rayVacuumFst k (0, 0) = (√(k 0) : ℝ) := by
    rw [rayVacuumFst, rayLength, h1, norm_zero, rayFst]
    simp [Real.sqrt_sq h.le]
  have h3 : √(k 0) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h4 (x : ℂ × ℂ) : (fieldFrame (rayVacuumFst k) (rayVacuumSnd k) (0, 0) x).2 =
      (√(k 0) : ℂ)⁻¹ * x.2 := by
    rw [fieldFrame, h2, rayVacuumSnd, h1, turn]
    simp
    field_simp
  have h5 : (√(k 0) : ℂ) ≠ 0 := ofReal_ne_zero.2 h3
  refine ⟨⟨(0, √(k 0) * c), ?_, ?_⟩, ?_⟩
  · rw [h4, inv_mul_cancel_left₀ h5]
  · simp [mul_pow]
  · rintro - ⟨x, hx, rfl⟩
    rw [h4] at hx
    rw [← hx, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_inv_cancel_left₀ h3]
    linarith [sq_nonneg ‖x.1‖]

/-- **The length of solutions** whose zeros are near a ray is that of the radial vortex. -/
private theorem exists_tendsto_norm_rayPart_sub {δ l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hl : 0 < l) (hlδ : 800 * l ≤ δ) (D : ℝ) {f : ℂ → ℝ} (hf : IsProfile 1 f) :
    ∃ η₁ K' : ℝ, 0 < η₁ ∧ ∀ {κ d : ℕ → ℝ} {k : ℕ → ℝ → ℝ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {α β : ℕ → ℂ × ℂ → ℂ} {z : ℕ → ℂ}, (∀ n, K' ≤ κ n) → Tendsto κ atTop atTop →
      (∀ n, 0 ≤ d n) → Tendsto (fun n => √(κ n) * d n) atTop (𝓝 0) →
      (∀ n, IsFlatProfile δ 2 (k n)) → (∀ n t, |t| < 2 → δ / 4 ≤ k n t) →
      (∀ n, IsAxisSolution 1 D 2 (κ n) (k n) (A n) (α n) (β n)) →
      (∀ n, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2, ‖rayPart (k n) (α n) (β n) p‖ ^ 2 < 3 / 4 →
        ‖p.2‖ ≤ η₁) → (∀ n, ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2,
          rayPart (k n) (α n) (β n) p = 0 → ‖p.2‖ ≤ d n) → (∀ n, ‖z n‖ ≤ l) →
        Tendsto (fun n => ‖rayPart (k n) (α n) (β n) (0, z n)‖ -
          √(κ n * k n 0) * ‖z n‖ * Real.exp (f (√(κ n * k n 0) * ‖z n‖ : ℝ))) atTop (𝓝 0) := by
  obtain ⟨η₁, K, K', C, hη₁, hK, hK', hC, hKC, hnear⟩ := exists_isNearAxis_zoom hδ1 hl hlδ D
  refine ⟨η₁, K', hη₁, fun {κ d k A α β z} hκ hκt hd0 hd hk hkδ hA hη hz0 hz => ?_⟩
  have hκ0 (n : ℕ) : 0 < κ n := hK'.trans_le (hκ n)
  have hnear' (n : ℕ) := hnear (hκ n) (hk n) (hkδ n) (hA n) (hη n) (hz0 n)
  have hρ : Tendsto (fun n => √(l ^ 3 * κ n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hκt.const_mul_atTop (by positivity))
  have hr (n : ℕ) : 2 * (l ^ 3 * κ n) = 2 * 1 * √(l ^ 3 * κ n) ^ 2 := by
    rw [Real.sq_sqrt (by have := hκ0 n; positivity), mul_one]
  have hk0 (n : ℕ) : 0 < k n 0 := (by positivity : 0 < δ / 4).trans_le (hkδ n 0 (by norm_num))
  have hkl (n : ℕ) : 0 < zoomProfile 0 l (k n) 0 := by
    rw [zoomProfile, mul_zero, zero_add]
    exact div_pos (hk0 n) hl
  have hd' : Tendsto d atTop (𝓝 0) := by
    have h2 := hd.mul (Real.tendsto_sqrt_atTop.comp hκt).inv_tendsto_atTop
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    have h3 : √(κ n) ≠ 0 := (Real.sqrt_pos.2 (hκ0 n)).ne'
    simp only [Pi.inv_apply, Function.comp_apply]
    field_simp
  have hδ' : Tendsto (fun n => d n / l + C / √(l ^ 3 * κ n)) atTop (𝓝 0) := by
    simpa using (hd'.div_const l).add (hρ.const_div_atTop C)
  have h1 := tendsto_norm_sub_of_zeros (K := K) one_pos hρ (fun n => (hnear' n).1)
    (fun n ζ x _ => fieldFrame_rayVacuum _ ζ x) (fun n => by rw [← hr]; exact (hnear' n).2.2)
    (fun n => by rw [← hr]; exact (hnear' n).2.1) hδ' (fun n => ?_) hf (ζ := fun _ => 0)
    (z := fun n => (l⁻¹ : ℝ) • z n) (fun n => ⟨by norm_num, ?_⟩) (fun η hη => ?_)
    fun n => ⟨by positivity, isLeast_fieldFrame (hkl n) _⟩
  · refine h1.congr fun n => ?_
    have h2 : l • ((0 : ℂ), (l⁻¹ : ℝ) • z n) = (0, z n) := by
      rw [Prod.smul_mk, smul_zero, smul_inv_smul₀ hl.ne']
    have h3 : √(zoomProfile 0 l (k n) 0) * ‖(√(l ^ 3 * κ n) : ℂ) * (l⁻¹ : ℝ) • z n‖ =
        √(κ n * k n 0) * ‖z n‖ := by
      have h4 : zoomProfile 0 l (k n) 0 * (l ^ 3 * κ n) = l ^ 2 * (κ n * k n 0) := by
        rw [zoomProfile, mul_zero, zero_add]
        field_simp
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_smul, norm_inv,
        Real.norm_of_nonneg hl.le, ← mul_assoc, ← Real.sqrt_mul (hkl n).le, h4,
        Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
      field_simp
    rw [h2, h3]
  · have h2 : 0 < √(l ^ 3 * κ n) := Real.sqrt_pos.2 (by have := hκ0 n; positivity)
    have h3 : K * (d n / l + C / √(l ^ 3 * κ n)) * √(l ^ 3 * κ n) =
        K * C + K * (d n / l) * √(l ^ 3 * κ n) := by
      field_simp
      ring
    have h4 := hd0 n
    rw [h3]
    exact hKC.trans (le_add_of_nonneg_right (by positivity))
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_one₀ hl]
    exact hz n
  · obtain ⟨C₀, hC₀, hzero⟩ := exists_exists_eq_zero K
    have h3 : Tendsto (fun n => √(l ^ 3) / l * (√(κ n) * d n)) atTop (𝓝 0) := by
      simpa using hd.const_mul (√(l ^ 3) / l)
    have h4 : Tendsto (fun n => C₀ * (d n / l + C / √(l ^ 3 * κ n))) atTop (𝓝 0) := by
      simpa using hδ'.const_mul C₀
    filter_upwards [h3.eventually_le_const hη, h4.eventually_le_const one_pos,
      (hκt.const_mul_atTop (by positivity : 0 < 2 * l ^ 3)).eventually_ge_atTop C₀] with n e1 e2 e3
    obtain ⟨x, hx, hx0⟩ := hzero _ _ _ _ _ (by linarith) e2 (hnear' n).1 (hnear' n).2.2 0
      (mem_ball_self one_pos)
    have hx1 : ‖l • x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hl.le]
      exact mul_lt_one_of_nonneg_of_lt_one_left hl.le (by linarith) (mem_ball_zero_iff.1 hx).le
    have h5 := hz0 n _ ⟨by simp, mem_ball_zero_iff.2 (hx1.trans one_lt_two)⟩ hx0
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl.le, ← le_div_iff₀' hl] at h5
    refine ⟨x, hx0, le_trans ?_ e1⟩
    rw [Real.sqrt_mul (by positivity), div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc, mul_assoc]
    gcongr

/-- **Solutions with the same zeros** along a ray have the same length. -/
theorem exists_abs_norm_rayPart_sub_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (D : ℝ) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ ε, 0 < ε → ∃ η K : ℝ, 0 < η ∧ ∀ {κ : ℝ} {k : ℝ → ℝ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ}, K ≤ κ → IsFlatProfile δ 2 k →
      (∀ t, |t| < 2 → δ / 4 ≤ k t) → (∀ i, IsAxisSolution 1 D 2 κ k (A i) (α i) (β i)) →
      (∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2, ‖rayPart k (α i) (β i) p‖ ^ 2 < 3 / 4 →
        ‖p.2‖ ≤ η₁) → (∀ i, ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2, rayPart k (α i) (β i) p = 0 →
          ‖p.2‖ ≤ η / √κ) → ∀ z : ℂ, ‖z‖ ≤ 3 / 2 →
            |‖rayPart k (α 0) (β 0) (0, z)‖ - ‖rayPart k (α 1) (β 1) (0, z)‖| ≤ ε := by
  obtain ⟨f, hf⟩ := exists_isProfile one_pos
  obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ δ = 800 * l := ⟨δ / 800, by positivity, by ring⟩
  obtain ⟨η₁, K', hη₁, hlim⟩ := exists_tendsto_norm_rayPart_sub hδ hδ1 hl le_rfl D hf
  refine ⟨min η₁ (l / 2), by positivity, fun ε hε => ?_⟩
  obtain ⟨K₁, hK₁, hfar⟩ := MovingField.exists_abs_norm_firstPart_sub_one_le D
    (show 0 < l / 4 by positivity) (half_pos hε)
  by_contra! H
  choose κ k A α β hκ hk hkδ hA hη hz0 z hz hlt using fun n : ℕ =>
    H (1 / (n + 1)) (max K' (max K₁ n)) (by positivity)
  simp only [sup_le_iff] at hκ
  have hzl (n : ℕ) : ‖z n‖ ≤ l := by
    by_contra! hzn
    have h0 (q : ℂ × ℂ) (hq : q ∈ closedBall (0, z n) (l / 4)) :
        ‖q.1‖ ≤ l / 4 ∧ ‖q.2 - z n‖ ≤ l / 4 := by
      have h1 := mem_closedBall_iff_norm.1 hq
      exact ⟨by simpa using (norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩
    have hb : closedBall (0, z n) (l / 4) ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2 := fun q hq => by
      obtain ⟨h1, h2⟩ := h0 q hq
      exact ⟨mem_ball_zero_iff.2 (by linarith),
        mem_ball_zero_iff.2 (by linarith [hz n, norm_sub_norm_le q.2 (z n)])⟩
    have h1 (i : Fin 2) : |‖rayPart (k n) (α n i) (β n i) (0, z n)‖ - 1| ≤ ε / 2 := by
      refine hfar _ (hκ n).2.1 (hA n i).isThickSolution hb fun q hq => ?_
      by_contra! hq1
      have h2 := (hη n i q (hb hq) hq1).trans (min_le_right _ _)
      have h3 := norm_sub_norm_le (z n) q.2
      rw [norm_sub_rev] at h3
      linarith [(h0 q hq).2]
    refine (hlt n).not_ge ?_
    have h2 := abs_sub_le ‖rayPart (k n) (α n 0) (β n 0) (0, z n)‖ 1
      ‖rayPart (k n) (α n 1) (β n 1) (0, z n)‖
    rw [abs_sub_comm 1] at h2
    linarith [h1 0, h1 1]
  have hκt : Tendsto κ atTop atTop :=
    tendsto_atTop_mono (fun n => (hκ n).2.2) tendsto_natCast_atTop_atTop
  have key (i : Fin 2) := hlim (d := fun n => 1 / (n + 1) / √(κ n)) (fun n => (hκ n).1) hκt
    (fun n => by positivity) ?_ hk hkδ (fun n => hA n i)
    (fun n p hp hw => (hη n i p hp hw).trans (min_le_left _ _)) (fun n => hz0 n i) hzl
  · have h1 := ((key 0).sub (key 1)).abs
    simp only [sub_sub_sub_cancel_right, sub_self, abs_zero] at h1
    obtain ⟨n, hn⟩ := (h1.eventually_lt_const hε).exists
    exact (hlt n).not_gt hn
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    have h1 : √(κ n) ≠ 0 := (Real.sqrt_pos.2 (hK₁.trans_le (hκ n).2.1)).ne'
    field_simp

end SeibergWitten.FlatRay

end
