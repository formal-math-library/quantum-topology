/-
Solutions along an axis whose spinors have nearly the same length differ by a phase.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.RayPart
import Canon.Lemmas.SeibergWitten.MovingField.FarLength
import Canon.Lemmas.SeibergWitten.MovingField.PhaseOfLength

/-!
# Phases for solutions along an axis

Two solutions of the equations with a moving field which are solutions along an axis at some scale,
and whose parts along the field have nearly the same length there, differ by a phase.  This holds,
in particular, where neither of them has zeros.

## Main results

* `SeibergWitten.FlatRay.hasPhase_of_zoom_one`: phases at a point, from those at another scale.
* `SeibergWitten.FlatRay.exists_hasPhase_of_isAxisSolution`: **phases from lengths**.
* `SeibergWitten.FlatRay.exists_hasPhase_of_le_norm_rayPart_sq`: phases where there are no zeros.
-/

open Complex Metric SeibergWitten.MovingField

namespace SeibergWitten.FlatRay

/-- A point in coordinates of another scale. -/
theorem mk_add_smul_inv_smul {b z : ℂ} {l : ℝ} (hl : l ≠ 0) :
    ((b, 0) : ℂ × ℂ) + l • (0, l⁻¹ • z) = (b, z) := by
  simp [hl]

/-- Phases at a point of the ray in coordinates of another scale. -/
theorem hasPhase_of_zoom_one {ε R κ l l' q : ℝ} {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    {α β : Fin 2 → ℂ × ℂ → ℂ} {b z : ℂ} (hκ : 0 < κ) (hl : 0 < l) (hq : 0 < q) (hR : 0 ≤ R)
    (hll : q ^ 2 * l ≤ l') (h : HasPhase (q * ε) (R / q) (l ^ 3 * κ) 1
      (fun i => zoomForm b l (A i)) (fun i => zoomSection b l (α i))
      (fun i => zoomSection b l (β i)) (0, l⁻¹ • z)) : HasPhase ε R κ l' A α β (b, z) := by
  have h1 := hasPhase_of_zoom hl h
  rw [mul_one, mk_add_smul_inv_smul hl.ne'] at h1
  exact hasPhase_of_le h1 hκ hl hq hR hll le_rfl (mul_div_cancel₀ R hq.ne').ge

/-- Points near a point, in coordinates of another scale. -/
private theorem add_smul_mem_closedBall {b z : ℂ} {l r : ℝ} {p : ℂ × ℂ} (hl : 0 < l)
    (hp : p ∈ closedBall (0, l⁻¹ • z) r) : (b, 0) + l • p ∈ closedBall (b, z) (l * r) := by
  rw [mem_closedBall, ← mk_add_smul_inv_smul (b := b) (z := z) hl.ne', dist_add_left, dist_smul₀,
    Real.norm_of_nonneg hl.le]
  exact mul_le_mul_of_nonneg_left hp hl.le

/-- Points near a point, in the region of a solution along an axis. -/
private theorem closedBall_subset {z : ℂ} {l r : ℝ} (hl : 0 < l) (hz : ‖z‖ ≤ l) (hr : r < 1) :
    closedBall (0, l⁻¹ • z) r ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2 := by
  intro p hp
  have h1 : ‖l⁻¹ • z‖ ≤ 1 := by
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_one₀ hl]
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_eq_norm] at hp
  have h2 := norm_le_norm_add_norm_sub' p.2 (l⁻¹ • z)
  exact ⟨mem_ball_zero_iff.2 (by linarith [hp.1]), mem_ball_zero_iff.2 (by linarith [hp.2])⟩

/-- **Phases from lengths** for two solutions along an axis. -/
theorem exists_hasPhase_of_isAxisSolution (D : ℝ) {q ε R : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hR : 0 ≤ R) : ∃ K : ℝ, 0 < K ∧ ∀ {m : ℕ} {κ l l' : ℝ} {k : ℝ → ℝ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ} {b z : ℂ}, 0 < κ → 0 < l →
      K ≤ l ^ 3 * κ → q ^ 2 * l ≤ l' → ‖z‖ ≤ l →
      (∀ i, IsAxisSolution m D 2 (l ^ 3 * κ) (zoomProfile b.im l k) (zoomForm b l (A i))
        (zoomSection b l (α i)) (zoomSection b l (β i))) →
      (∀ p ∈ closedBall (b, z) (l / 8),
        |‖rayPart k (α 0) (β 0) p‖ - ‖rayPart k (α 1) (β 1) p‖| ≤ 1 / K) →
        HasPhase ε R κ l' A α β (b, z) := by
  obtain ⟨K, hK, h⟩ := exists_hasPhase_of_norm_firstPart D (R / q)
    (show (0 : ℝ) < 1 / 8 by norm_num) (mul_pos hq hε)
  refine ⟨K, hK, fun {m κ l l' k A α β b z} hκ hl hKκ hll hz hA h1 => ?_⟩
  refine hasPhase_of_zoom_one hκ hl hq hR hll (h _ hKκ (fun i => (hA i).isThickSolution)
    (closedBall_subset hl hz (by norm_num)) fun p hp => ?_)
  have h2 := h1 _ (mul_one_div l 8 ▸ add_smul_mem_closedBall hl hp)
  rw [← rayPart_zoom hl, ← rayPart_zoom hl] at h2
  exact h2

/-- **Phases where there are no zeros**, for two solutions along an axis. -/
theorem exists_hasPhase_of_le_norm_rayPart_sq (D : ℝ) {q ε R : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hR : 0 ≤ R) : ∃ K : ℝ, 0 < K ∧ ∀ {m : ℕ} {κ l l' : ℝ} {k : ℝ → ℝ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ} {b z : ℂ}, 0 < κ → 0 < l →
      K ≤ l ^ 3 * κ → q ^ 2 * l ≤ l' → ‖z‖ ≤ l →
      (∀ i, IsAxisSolution m D 2 (l ^ 3 * κ) (zoomProfile b.im l k) (zoomForm b l (A i))
        (zoomSection b l (α i)) (zoomSection b l (β i))) →
      (∀ i, ∀ p ∈ closedBall (b, z) (l / 4), 3 / 4 ≤ ‖rayPart k (α i) (β i) p‖ ^ 2) →
        HasPhase ε R κ l' A α β (b, z) := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_hasPhase_of_norm_firstPart D (R / q)
    (show (0 : ℝ) < 1 / 8 by norm_num) (mul_pos hq hε)
  obtain ⟨K₂, hK₂, h2⟩ := exists_abs_norm_firstPart_sub_one_le D
    (show (0 : ℝ) < 1 / 8 by norm_num) (show 0 < 1 / K₁ / 2 by positivity)
  refine ⟨max K₁ K₂, by positivity, fun {m κ l l' k A α β b z} hκ hl hK hll hz hA h => ?_⟩
  obtain ⟨hκ₁, hκ₂⟩ := max_le_iff.1 hK
  refine hasPhase_of_zoom_one hκ hl hq hR hll (h1 _ hκ₁ (fun i => (hA i).isThickSolution)
    (closedBall_subset hl hz (by norm_num)) fun p hp => ?_)
  have h3 : closedBall p (1 / 8) ⊆ closedBall ((0 : ℂ), l⁻¹ • z) (1 / 4) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hp])
  have h4 (i) := h2 _ hκ₂ (hA i).isThickSolution
    (h3.trans (closedBall_subset hl hz (by norm_num))) fun p hp => by
      have h5 := h i _ (mul_one_div l 4 ▸ add_smul_mem_closedBall hl (h3 hp))
      rw [← rayPart_zoom hl] at h5
      exact h5
  refine (abs_sub_le _ 1 _).trans ?_
  rw [abs_sub_comm 1]
  linarith [h4 0, h4 1]

/-- The scales at points near a point of the ray. -/
theorem le_cube_of_mem_closedBall {c κ K l : ℝ} {b z : ℂ} {p : ℂ × ℂ} (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hb : 0 < b.im) (hb' : b.im ≤ 1 / 2) (hl : l ≤ 1 / 48 * b.im)
    (h : 8 * K ≤ κ * (c * b.im ^ 3) ^ 3) (hp : p ∈ closedBall (b, z) (l / 4)) :
    0 < p.1.im ∧ p.1.im ≤ 3 / 4 ∧ K ≤ κ * (c * p.1.im ^ 3) ^ 3 ∧
      c * b.im ^ 3 ≤ 2 * (c * p.1.im ^ 3) := by
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm] at hp
  have h1 := abs_le.1 ((abs_im_le_norm (p.1 - b)).trans hp.1)
  rw [sub_im] at h1
  have h2 : b.im ^ 3 ≤ 2 * p.1.im ^ 3 := by
    have h3 := pow_le_pow_left₀ (by positivity) (show 9 / 10 * b.im ≤ p.1.im by linarith) 3
    rw [mul_pow] at h3
    linarith [pow_pos hb 3]
  have h3 : c * b.im ^ 3 ≤ 2 * (c * p.1.im ^ 3) :=
    (mul_le_mul_of_nonneg_left h2 hc).trans_eq (mul_left_comm _ _ _)
  refine ⟨by linarith, by linarith, ?_, h3⟩
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 3) hκ
  rw [mul_pow] at h4
  linarith

end SeibergWitten.FlatRay
