/-
Solutions of the Seiberg-Witten equations along a flat ray, in coordinates of the right scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AxisConfinement
import Canon.Lemmas.SeibergWitten.FlatRay.Forward
import Canon.Lemmas.SeibergWitten.FlatRay.SlowCube
import Canon.Lemmas.SeibergWitten.FlatRay.Window

/-!
# The scale of a flat ray

At a point of a flat ray there is a scale at which the field is nearly constant along the ray. In
coordinates of this scale solutions near the ray are solutions along an axis.

## Main result

* `SeibergWitten.FlatRay.exists_axisWindow`: **the scale** at a point of the ray.
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- **At each point of the ray** there is a scale at which solutions are solutions along an axis. -/
theorem exists_axisWindow : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ D₂ : ℝ, ∀ θ η : ℝ, 0 < θ → 0 < η → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c →
      c ≤ c₀ → ∀ N, ∃ K : ℝ, 0 < K ∧ ∀ {κ : ℝ} {b : ℂ}, 0 < b.im → b.im ≤ 3 / 4 →
        K ≤ κ * (c * b.im ^ 3) ^ 3 → ∃ l : ℝ, 0 < l ∧ l ≤ θ * b.im ∧ N ≤ l ^ 3 * κ ∧
          δ / 3 * l ≤ c * b.im ^ 3 ∧ c * b.im ^ 3 ≤ 2 / 3 * δ * l ∧
          zoomProfile b.im l (fun t => c * t ^ 3) = slowCube (c * b.im ^ 3 / l) (l / b.im) ∧
          ∀ {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ},
            IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β →
            IsAxisSolution 1 D₂ 2 (l ^ 3 * κ) (zoomProfile b.im l fun t => c * t ^ 3)
              (zoomForm b l A) (zoomSection b l α) (zoomSection b l β) ∧
            (∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2,
              ‖rayPart (fun t => c * t ^ 3) α β ((b, 0) + l • p)‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ η) ∧
            ∀ z : ℂ, l ≤ ‖z‖ → ‖z‖ < 2 →
              3 / 4 ≤ ‖rayPart (fun t => c * t ^ 3) α β (b, z)‖ ^ 2 := by
  obtain ⟨D₀, hD₀⟩ := exists_window
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hD₀ D hD
  refine ⟨max L₀ 4, fun L hL => ?_⟩
  obtain ⟨δ₀, hδ₀, hw⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨min δ₀ (1 / 100), by positivity, fun δ hδ hδ' => ?_⟩
  have hδ1 : δ ≤ 1 / 100 := hδ'.trans (min_le_right _ _)
  obtain ⟨D₂, hD₂⟩ := exists_isAxisSolution D 2 (by norm_num) (by positivity : 0 < δ / 4)
  refine ⟨D₂, fun θ η hθ hη => ?_⟩
  obtain ⟨M, θ₁, hM, hθ₁, hc⟩ := exists_norm_snd_le δ hη
  obtain ⟨D₃, hD₃⟩ := exists_isAxisSolution D M (by linarith) (by positivity : 0 < δ / 4)
  obtain ⟨K₁, hK₁⟩ := hc D₃
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  set θ' := min θ (min (1 / (12 * (M + L + 1))) θ₁) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  obtain ⟨c₀, hc₀, hw1⟩ := hw (2 / 3 * δ) M θ' (by positivity)
    (by linarith [hδ'.trans (min_le_left _ _)]) hθ'0
  refine ⟨c₀, hc₀, fun c hc0 hcc N => ?_⟩
  obtain ⟨K, hK, hw2⟩ := hw1 c hc0 hcc (max N (max K₁ 1))
  refine ⟨K, hK, fun {κ b} hb hb1 hκ => ?_⟩
  have hk : 0 < c * b.im ^ 3 := by positivity
  obtain ⟨l, hl, hlb, hNl, h1, h2, h3, h4⟩ := hw2 (by rw [abs_of_pos hb]; exact hb1)
    (by rw [abs_of_pos hk]; exact hκ)
  rw [abs_of_pos hk] at h1 h2
  rw [abs_of_pos hb] at hlb
  set k : ℝ → ℝ := fun t => c * t ^ 3 with hk'
  have ha : δ / 3 ≤ c * b.im ^ 3 / l := by
    rw [le_div_iff₀ hl]
    linarith
  have ha' : c * b.im ^ 3 / l ≤ 2 / 3 * δ := by
    rw [div_le_iff₀ hl]
    linarith
  have ha0 : 0 ≤ c * b.im ^ 3 / l := by positivity
  have hθb : l / b.im ≤ θ' := by
    rw [div_le_iff₀ hb]
    exact hlb
  have hθb0 : 0 ≤ l / b.im := by positivity
  have hML : l / b.im * (M + L + 1) ≤ 1 / 12 := by
    calc _ ≤ 1 / (12 * (M + L + 1)) * (M + L + 1) := mul_le_mul_of_nonneg_right
          (hθb.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
      _ = _ := by field_simp
  have hθ1 : l / b.im ≤ 1 / 12 := by nlinarith
  have hb2 {t : ℝ} (ht : |t| < M + 1) : |l / b.im * t| ≤ 1 / 12 := by
    rw [abs_mul, abs_of_nonneg hθb0]
    nlinarith
  have hflat {X : ℝ} (hX : X ≤ M) : IsFlatProfile (1 / 100) (X + L) (zoomProfile b.im l k) := by
    rw [h3]
    refine isFlatProfile_slowCube ha0 (by linarith) (by rwa [abs_of_nonneg hθb0]) ?_
    rw [abs_of_nonneg hθb0]
    nlinarith
  have hlow (t : ℝ) (ht : |t| < M + 1) : δ / 4 ≤ zoomProfile b.im l k t := by
    rw [h3]
    linarith [(slowCube_bounds ha0 (hb2 ht)).1]
  have hκ1 : 1 ≤ l ^ 3 * κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hNl
  refine ⟨l, hl, hlb.trans (by gcongr; exact min_le_left _ _), (le_max_left _ _).trans hNl,
    by linarith, h2, h3, fun h => ⟨?_, fun p hp hp1 => ?_, fun z hz hz2 => ?_⟩⟩
  · exact hD₂ hL4 hκ1 (hflat hM) (fun t ht => hlow t (by linarith))
      fun x hx => (h4 h).1 x (ball_subset_ball hM hx)
  · refine hK₁ (((le_max_left _ _).trans (le_max_right _ _)).trans hNl) (hflat le_rfl).contDiff
      (fun t ht => ?_) (hD₃ hL4 hκ1 (hflat le_rfl) hlow (h4 h).1) p hp ?_
    · have ht1 : |t| < M + 1 := by linarith
      have h6 := slowCube_bounds ha0 (hb2 ht1)
      have h7 : 4 * (c * b.im ^ 3 / l) * |l / b.im| ≤ θ₁ := by
        rw [abs_of_nonneg hθb0]
        have : l / b.im ≤ θ₁ := hθb.trans ((min_le_right _ _).trans (min_le_right _ _))
        nlinarith
      rw [h3]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · rw [← iteratedDeriv_one]
        exact (abs_iteratedDeriv_slowCube_le ha0 (hb2 ht1) (by rwa [abs_of_nonneg hθb0]) le_rfl
          (by norm_num)).trans h7
      · exact (abs_iteratedDeriv_slowCube_le ha0 (hb2 ht1) (by rwa [abs_of_nonneg hθb0])
          (by norm_num) (by norm_num)).trans h7
    · rwa [rayPart_zoom hl]
  · have h6 : 0 < rayLength k (b, z) + rayFst k (b, z) := add_pos_of_nonneg_of_pos
      (Real.sqrt_nonneg _) hk
    have h7 := norm_sq_rayVacuum h6
    exact (h4 h).2 _ _ z h7.1 h7.2 hz hz2

end SeibergWitten.FlatRay
