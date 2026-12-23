/-
Two solutions along a flat ray with zeros near it differ by a phase near the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AxisPhase
import Canon.Lemmas.SeibergWitten.FlatRay.AxisWindow
import Canon.Lemmas.SeibergWitten.FlatRay.LengthOfPositions

/-!
# Phases along a flat ray

The length of the field along a flat ray is `c t ^ 3`, with a small number `c`.  Where `t` is
positive, the zeros of a solution wind once round the ray.  If the zeros of two solutions are near
the ray, in the natural unit of length, then the two differ by a phase near the ray.

## Main result

* `SeibergWitten.FlatRay.exists_hasPhase_along`: **phases along the ray**.
-/

open Complex Metric SeibergWitten.MovingField

namespace SeibergWitten.FlatRay

/-- A bound in coordinates of another scale. -/
private theorem le_div_sqrt_of_mul_le {κ l e η x y : ℝ} (hκ : 0 < κ) (hl : 0 < l) (he : 0 < e)
    (hx : e * l ≤ x) (hy : 0 ≤ y) (h : l * y ≤ η * √e / √(κ * x)) : y ≤ η / √(l ^ 3 * κ) := by
  have hx0 : 0 < x := (mul_pos he hl).trans_le hx
  have h1 : √(l ^ 3 * κ) = l * √(κ * l) := by
    rw [show l ^ 3 * κ = l ^ 2 * (κ * l) by ring, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
  have h2 : √e * √(κ * l) ≤ √(κ * x) := by
    rw [← Real.sqrt_mul he.le]
    exact Real.sqrt_le_sqrt ((mul_left_comm e κ l).trans_le (mul_le_mul_of_nonneg_left hx hκ.le))
  rw [h1, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))] at h
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 he)
  calc y * (l * √(κ * l)) * √e = l * y * (√e * √(κ * l)) := by ring
    _ ≤ l * y * √(κ * x) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ η * √e := h

/-- **Lengths from positions** at one point of the ray, in coordinates of another scale. -/
private theorem exists_abs_norm_rayPart_sub_le_at {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (D : ℝ) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ ε, 0 < ε → ∃ η K : ℝ, 0 < η ∧ ∀ {κ c l : ℝ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ} {b z : ℂ}, 0 < κ → 0 < b.im →
      b.im ≤ 3 / 4 → 0 < l → l ≤ 1 / 48 * b.im → K ≤ l ^ 3 * κ → δ / 3 * l ≤ c * b.im ^ 3 →
      c * b.im ^ 3 ≤ 2 / 3 * δ * l →
      zoomProfile b.im l (fun t => c * t ^ 3) = slowCube (c * b.im ^ 3 / l) (l / b.im) →
      (∀ i, IsAxisSolution 1 D 2 (l ^ 3 * κ) (zoomProfile b.im l fun t => c * t ^ 3)
        (zoomForm b l (A i)) (zoomSection b l (α i)) (zoomSection b l (β i))) →
      (∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2,
        ‖rayPart (fun t => c * t ^ 3) (α i) (β i) ((b, 0) + l • p)‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ η₁) →
      (∀ i, ∀ p : ℂ × ℂ, 0 < p.1.im → p.1.im ≤ 1 → 1 ≤ κ * (c * p.1.im ^ 3) ^ 3 → ‖p.2‖ < 2 →
        rayPart (fun t => c * t ^ 3) (α i) (β i) p = 0 → ‖p.2‖ ≤ η / √(κ * (c * p.1.im ^ 3))) →
      ‖z‖ ≤ 3 / 2 * l → |‖rayPart (fun t => c * t ^ 3) (α 0) (β 0) (b, z)‖ -
        ‖rayPart (fun t => c * t ^ 3) (α 1) (β 1) (b, z)‖| ≤ ε := by
  obtain ⟨η₁, hη₁, h1⟩ := exists_abs_norm_rayPart_sub_le hδ hδ1 D
  refine ⟨η₁, hη₁, fun ε hε => ?_⟩
  obtain ⟨η, K, hη, h1⟩ := h1 ε hε
  refine ⟨η * √(δ / 4), max K ((4 / δ) ^ 3), by positivity,
    fun {κ c l A α β b z} hκ hb hb' hl hlb hKκ hl1 hl2 hk hA hn h0 hz => ?_⟩
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hKκ
  have ha : 0 ≤ c * b.im ^ 3 / l := div_nonneg (le_trans (by positivity) hl1) hl.le
  have ha1 : δ / 3 ≤ c * b.im ^ 3 / l := (le_div_iff₀ hl).2 hl1
  have ha2 : c * b.im ^ 3 / l ≤ 2 / 3 * δ := (div_le_iff₀ hl).2 hl2
  have hθ : |l / b.im| ≤ 1 / 48 := by
    rwa [abs_of_pos (by positivity), div_le_iff₀ hb]
  have hk1 (t : ℝ) (ht : |t| < 2) : δ / 4 ≤ zoomProfile b.im l (fun t => c * t ^ 3) t := by
    have h6 : |l / b.im * t| ≤ 1 / 48 * 2 :=
      (abs_mul _ _).trans_le (mul_le_mul hθ ht.le (abs_nonneg t) (by norm_num))
    rw [hk]
    linarith [(slowCube_bounds ha (h6.trans (by norm_num))).1]
  have h2 := h1 (k := zoomProfile b.im l fun t => c * t ^ 3) (A := fun i => zoomForm b l (A i))
    (α := fun i => zoomSection b l (α i)) (β := fun i => zoomSection b l (β i)) hκ1
    (hk ▸ isFlatProfile_slowCube ha (by linarith) (by linarith) (by linarith)) hk1 hA
    (fun i p hp hp' => hn i p hp (by rwa [rayPart_zoom hl] at hp')) (fun i p hp hp' => ?_)
    (l⁻¹ • z) ?_
  · rw [rayPart_zoom hl, rayPart_zoom hl, mk_add_smul_inv_smul hl.ne'] at h2
    exact h2
  · rw [rayPart_zoom hl] at hp'
    have hp1 := (abs_im_le_norm p.1).trans_lt (mem_ball_zero_iff.1 hp.1)
    have h3 : ((b, 0) + l • p).1.im = b.im + l * p.1.im := by simp
    have h4 : ‖((b, 0) + l • p).2‖ = l * ‖p.2‖ := by simp [abs_of_pos hl]
    have h5 : |l * p.1.im| ≤ l := by
      rw [abs_mul, abs_of_pos hl]
      exact mul_le_of_le_one_right hl.le hp1.le
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    have h8 : δ / 4 * l ≤ c * (b.im + l * p.1.im) ^ 3 :=
      (le_div_iff₀ hl).1 (hk1 p.1.im (by linarith))
    have h9 : 1 ≤ κ * (c * (b.im + l * p.1.im) ^ 3) ^ 3 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h8 3) hκ.le)
      calc 1 = (δ / 4) ^ 3 * (4 / δ) ^ 3 := by field_simp
        _ ≤ (δ / 4) ^ 3 * (l ^ 3 * κ) := mul_le_mul_of_nonneg_left hκ2 (by positivity)
        _ = κ * (δ / 4 * l) ^ 3 := by ring
    have h10 := h0 i _ (h3 ▸ by linarith) (h3 ▸ by linarith) (h3 ▸ h9) (h4 ▸ by
      have := mem_ball_zero_iff.1 hp.2
      nlinarith) hp'
    rw [h3, h4] at h10
    exact le_div_sqrt_of_mul_le hκ hl (by positivity) h8 (norm_nonneg _) h10
  · rwa [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl, mul_comm]

/-- **Phases along the ray**, for two solutions with zeros near it. -/
theorem exists_hasPhase_along : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ δ₀ : ℝ,
    0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ ε R, 0 < ε → 0 < R →
      ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {κ : ℝ} {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
        {α β : Fin 2 → ℂ × ℂ → ℂ} {b z : ℂ},
        (∀ i, IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) (A i) (α i) (β i)) →
        (∀ i, ∀ p : ℂ × ℂ, 0 < p.1.im → p.1.im ≤ 1 → 1 ≤ κ * (c * p.1.im ^ 3) ^ 3 → ‖p.2‖ < 2 →
          rayPart (fun t => c * t ^ 3) (α i) (β i) p = 0 → ‖p.2‖ ≤ η / √(κ * (c * p.1.im ^ 3))) →
        0 < b.im → b.im ≤ 1 / 2 → K ≤ κ * (c * b.im ^ 3) ^ 3 → δ * ‖z‖ ≤ c * b.im ^ 3 →
          HasPhase ε R κ (c * b.im ^ 3) A α β (b, z) := by
  obtain ⟨D₀, h0⟩ := exists_axisWindow
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, h0⟩ := h0 D hD
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨δ₀, hδ₀, h0⟩ := h0 L hL
  refine ⟨min δ₀ (1 / 100), by positivity, fun δ hδ hδδ => ?_⟩
  obtain ⟨hδ₁, hδ₂⟩ := le_min_iff.1 hδδ
  have hd : 0 < δ / 4 := by positivity
  obtain ⟨D₂, h0⟩ := h0 (δ / 4) hd (by linarith)
  obtain ⟨η₁, hη₁, h1⟩ := exists_abs_norm_rayPart_sub_le_at hd (by linarith) D₂
  obtain ⟨c₀, hc₀, h0⟩ := h0 (1 / 48) η₁ (by norm_num) hη₁
  refine ⟨c₀, hc₀, fun c hc hcc ε R hε hR => ?_⟩
  obtain ⟨K₁, hK₁, h2⟩ := exists_hasPhase_of_isAxisSolution D₂ (q := δ / 12) (by positivity) hε
    hR.le
  obtain ⟨η₂, K₂, hη₂, h1⟩ := h1 (1 / K₁) (by positivity)
  obtain ⟨K₃, hK₃, h0⟩ := h0 c hc hcc (max K₁ K₂)
  refine ⟨η₂, 8 * K₃, hη₂, by positivity, fun {κ A α β b z} h hzero hb hb' hκ hz => ?_⟩
  have hkb : 0 < c * b.im ^ 3 := by positivity
  have hκ0 : 0 < κ := (pos_iff_pos_of_mul_pos (lt_of_lt_of_le (by positivity) hκ)).2 (by positivity)
  obtain ⟨l, hl, hlb, hKl, hl1, hl2, -, h3⟩ := h0 (κ := κ) hb (by linarith) (by linarith)
  have hzl : ‖z‖ ≤ l / 6 := le_of_mul_le_mul_left (hz.trans (hl2.trans_eq (by ring))) hδ
  refine h2 hκ0 hl ((le_max_left _ _).trans hKl) ?_ (by linarith) (fun i => (h3 (h i)).1)
    fun p hp => ?_
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hl.le) hl1
    exact (pow_le_of_le_one (by positivity) (by linarith) two_ne_zero).trans_eq (by ring)
  · obtain ⟨hp1, hp2, hκp, hkp⟩ := le_cube_of_mem_closedBall hκ0.le hc.le hb hb' hlb hκ
      (closedBall_subset_closedBall (by linarith) hp)
    obtain ⟨l', hl', hlp, hKl', hl1', hl2', hk', h3'⟩ := h0 (κ := κ) hp1 hp2 hκp
    have hll : l / 4 ≤ l' := le_of_mul_le_mul_left (by linarith) hδ
    refine h1 hκ0 hp1 hp2 hl' hlp ((le_max_right _ _).trans hKl') hl1' hl2' hk'
      (fun i => (h3' (h i)).1) (fun i => (h3' (h i)).2.1) hzero ?_
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at hp
    linarith [norm_le_norm_add_norm_sub' p.2 z, hp.2]

end SeibergWitten.FlatRay
