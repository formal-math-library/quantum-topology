/-
The mass of a solution from its energy.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorSizes
import Canon.Lemmas.SeibergWitten.MovingPath.PathParts

/-!
# The mass from the energy

Let `(a, φ)` be a solution with the perturbation `r l v` near a compact set, where the unit field
`v` and the length `l` change in time. If its energy over the set is bounded, then inside the set it
has a bounded mass: this is the integral of `r |l - |φ|²|`. For the proof the equation of the
Laplacian of `|φ|²` is multiplied by a cut-off function and integrated.

## Main result

* `SeibergWitten.MovingPath.exists_mass_le_of_energy`: the mass from the energy.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- The defect `d` of a solution is at most the density of its energy, up to the Laplacian `X` of
the square `P` of the length of the spinor. -/
theorem mul_abs_le_of_laplacian {D C κ r l d P b G X : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hκ : 1 ≤ κ)
    (hr : κ ≤ r) (hl : l ≤ D) (hDl : 1 ≤ D * l) (hd : d = l - P) (h0 : 0 ≤ d + κ / r)
    (hb : r * b ≤ κ * (d + κ / r)) (hP : 0 ≤ P)
    (hX : X - (2 * G - r * P * d + 2 * r * l * b) ≤ C * P) :
    r * |d| ≤ D * (2 * (G + r * d ^ 2) - X + (2 * D * κ * (D + 1) + C * (D + 1) + 2 * κ * D)) := by
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < l := pos_of_mul_pos_right (one_pos.trans_le hDl) (by linarith)
  have hx : κ / r ≤ 1 := (div_le_one hr0).2 hr
  have hx0 : 0 ≤ κ / r := by positivity
  have hrx : r * (κ / r) = κ := by field_simp
  have h1 : |d| ≤ d + 2 * (κ / r) := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : r * |d| ≤ r * d + 2 * κ := by
    linarith [mul_le_mul_of_nonneg_left h1 hr0.le]
  have h3 : r * b ≤ κ * (D + 1) := hb.trans (by gcongr; linarith)
  have h4 : P ≤ D + 1 := by linarith
  have h5 : l * (r * b) ≤ D * (κ * (D + 1)) :=
    (mul_le_mul_of_nonneg_left h3 hl0.le).trans (by gcongr)
  have h6 : l * (r * |d|) ≤ l * (r * d) + 2 * (κ * D) := by
    have := mul_le_mul_of_nonneg_left h2 hl0.le
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ κ)
    linarith
  have h7 : l * (r * d) = r * P * d + r * d ^ 2 := by rw [hd]; ring
  have h8 := mul_le_mul_of_nonneg_left h4 hC
  have h9 : 0 ≤ r * d ^ 2 := by positivity
  calc r * |d| ≤ D * l * (r * |d|) := le_mul_of_one_le_left (by positivity) hDl
    _ = D * (l * (r * |d|)) := by ring
    _ ≤ _ := by gcongr; linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A B : Set (ℝ × Y)}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The mass from the energy.** -/
theorem exists_mass_le_of_energy (D E : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2) →
      ∫ p in B, (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 +
        r * defect l z p.1 p.2 ^ 2) ∂(volume.prod (frameVolume e)) ≤ E →
      ∫ p in A, r * |defect l z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ C := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  by_cases hD : 1 ≤ D
  swap
  · refine ⟨1, le_rfl, fun l v r z _ h _ => ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · exact absurd (h p (interior_subset (hAB hp))).1.length_bounds.1 hD
  obtain ⟨B', hB', hAB', hBB'⟩ := exists_compact_between hA isOpen_interior hAB
  obtain ⟨κ, hκ, h₁⟩ := exists_sizes_inside (he := he) (u := u) hdir hn D hB hB' hBB'
  obtain ⟨C₁, hC₁, h₂⟩ := exists_abs_metricLaplacian_norm_sq_sub_le (he := he) (u := u) hdir hn
  obtain ⟨f, hf, hf01, hfA, L, -, hLB, hfL⟩ := exists_cutoff isOpen_interior hA hAB'
  obtain ⟨K, hK⟩ := hB'.exists_bound_of_continuousOn (continuous_metricLaplacian he hf).continuousOn
  have hf0 (p : ℝ × Y) (hp : p ∉ B') : f p.1 p.2 = 0 :=
    hfL p fun h => hp (interior_subset (hLB h))
  have hD0 : 0 < D := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * D * κ * (D + 1) + C₁ * (D + 1) + 2 * κ * D := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  set V := (volume.prod (frameVolume e)).real B'
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨κ + D * (2 * |E| + (M + (D + 1) * |K|) * V),
    by linarith [show 0 ≤ D * (2 * |E| + (M + (D + 1) * |K|) * V) by positivity],
    fun l v r z hr h hE => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp only [setIntegral_empty]
    positivity
  have hr' : κ ≤ r := (le_add_of_nonneg_right (by positivity)).trans hr
  obtain ⟨hv, hz⟩ := h p₀ (interior_subset (hAB hp₀))
  have hls := hv.smooth_length
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hN := isSmoothFunctionFamily_norm_sq hφ
  have hG : Continuous fun p : ℝ × Y =>
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 :=
    (isSmoothFunctionFamily_gradientNorm_sq hdir ha hφ).continuous
  have hd : Continuous fun p : ℝ × Y => defect l z p.1 p.2 := hls.continuous.sub hN.continuous
  obtain ⟨a, b, -, -, hI⟩ := exists_integral_eq (he := he) hB'
  set ε : ℝ × Y → ℝ := fun p =>
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 + r * defect l z p.1 p.2 ^ 2
  have hε : Continuous ε := hG.add (continuous_const.mul (hd.pow 2))
  have hr0 : 0 < r := by linarith
  have hε0 (p : ℝ × Y) : 0 ≤ ε p := add_nonneg (sq_nonneg _) (mul_nonneg hr0.le (sq_nonneg _))
  have h3 := (hI (fun p => f p.1 p.2 * ε p) (hf.continuous.mul hε) fun p hp => by
    simp [hf0 p hp]).1
  have h4 := (hI (fun p => f p.1 p.2 * metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2)
    (hf.continuous.mul (continuous_metricLaplacian he hN)) fun p hp => by simp [hf0 p hp]).1
  have h5 := (hI (fun p => f p.1 p.2 * M) (hf.continuous.mul continuous_const) fun p hp => by
    simp [hf0 p hp]).1
  have h6 := (hI (fun p => f p.1 p.2 * (r * |defect l z p.1 p.2|))
    (hf.continuous.mul (continuous_const.mul hd.abs)) fun p hp => by simp [hf0 p hp]).1
  have hP (p : ℝ × Y) (hp : p ∈ B') : ‖(z p.1).2 p.2‖ ^ 2 ≤ D + 1 := by
    have h7 := (h₁ l v r z hr' h p hp).1
    have h8 := (h p (interior_subset (hBB' hp))).1.length_bounds.2.2
    have h9 : κ / r ≤ 1 := (div_le_one hr0).2 hr'
    rw [defect] at h7
    linarith
  have h7 : ∫ p : ℝ × Y, f p.1 p.2 * ε p ∂(volume.prod (frameVolume e)) ≤ |E| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun p hp => by
      simp [hf0 p fun h => hp (interior_subset (hBB' h))]]
    exact (setIntegral_mono h3.integrableOn (hε.continuousOn.integrableOn_compact hB) fun p =>
      mul_le_of_le_one_left (hε0 p) (hf01 _ _).2).trans (hE.trans (le_abs_self E))
  have h8 : |∫ p : ℝ × Y, f p.1 p.2 * metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2
      ∂(volume.prod (frameVolume e))| ≤ (D + 1) * |K| * V := by
    rw [integral_mul_metricLaplacian hB' hf hN hf0]
    refine abs_integral_le (he := he) hB' (fun p hp => mul_eq_zero_of_right _
      (metricLaplacian_eq_zero hB'.isClosed hf0 hp)) fun p hp => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(z p.1).2 p.2‖)]
    exact mul_le_mul (hP p hp) ((hK p hp).trans (le_abs_self K)) (abs_nonneg _) (by positivity)
  have h9 : ∫ p : ℝ × Y, f p.1 p.2 * M ∂(volume.prod (frameVolume e)) ≤ M * V :=
    (le_abs_self _).trans (abs_integral_le (he := he) hB' (fun p hp => by simp [hf0 p hp])
      fun p _ => by
        rw [abs_of_nonneg (mul_nonneg (hf01 _ _).1 (by positivity))]
        exact mul_le_of_le_one_left (by positivity) (hf01 _ _).2)
  calc ∫ p in A, r * |defect l z p.1 p.2| ∂(volume.prod (frameVolume e))
      = ∫ p in A, f p.1 p.2 * (r * |defect l z p.1 p.2|) ∂(volume.prod (frameVolume e)) :=
        setIntegral_congr_fun hA.measurableSet fun p hp => by simp [hfA p hp]
    _ ≤ ∫ p : ℝ × Y, f p.1 p.2 * (r * |defect l z p.1 p.2|) ∂(volume.prod (frameVolume e)) :=
        setIntegral_le_integral h6 (.of_forall fun p => mul_nonneg (hf01 _ _).1 (by positivity))
    _ ≤ ∫ p : ℝ × Y, D * (2 * (f p.1 p.2 * ε p) - f p.1 p.2 *
          metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2 + f p.1 p.2 * M)
            ∂(volume.prod (frameVolume e)) := by
        refine integral_mono h6 ((((h3.const_mul 2).sub h4).add h5).const_mul D) fun p => ?_
        by_cases hp : p ∈ B'
        · obtain ⟨hvp, hzp⟩ := h p (interior_subset (hBB' hp))
          obtain ⟨h10, h11⟩ := h₁ l v r z hr' h p hp
          have h12 := (abs_le.1 (h₂ l v r z p.1 p.2 hzp
            hvp.eventually_dotProduct_self.self_of_nhds)).2
          have h13 := mul_le_mul_of_nonneg_left (mul_abs_le_of_laplacian
            (d := defect l z p.1 p.2) hD hC₁ hκ hr' hvp.length_bounds.2.2 hvp.one_le rfl h10 h11
              (sq_nonneg _) h12) (hf01 p.1 p.2).1
          rw [← hM] at h13
          exact h13.trans_eq (by simp only [ε]; ring)
        · simp [hf0 p hp]
    _ = D * (2 * ∫ p : ℝ × Y, f p.1 p.2 * ε p ∂(volume.prod (frameVolume e)) -
          ∫ p : ℝ × Y, f p.1 p.2 * metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2
            ∂(volume.prod (frameVolume e)) +
          ∫ p : ℝ × Y, f p.1 p.2 * M ∂(volume.prod (frameVolume e))) := by
        rw [integral_const_mul, integral_add (f := fun p : ℝ × Y => 2 * (f p.1 p.2 * ε p) -
          f p.1 p.2 * metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) p.1 p.2)
          ((h3.const_mul 2).sub h4) h5, integral_sub (h3.const_mul 2) h4, integral_const_mul]
    _ ≤ κ + D * (2 * |E| + (M + (D + 1) * |K|) * V) := by
        refine le_add_of_nonneg_of_le (by linarith) (mul_le_mul_of_nonneg_left ?_ (by linarith))
        linarith [(abs_le.1 h8).1]

end SeibergWitten.MovingPath
