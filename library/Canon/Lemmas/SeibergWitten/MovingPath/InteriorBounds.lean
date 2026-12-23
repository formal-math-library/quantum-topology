/-
Bounds of a solution inside a compact set, for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.GradientBounds
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorSizes

/-!
# Bounds inside a compact set for a moving field

A solution with the perturbation `r l v`, where the unit field `v` and the length `l` change in
time, has the expected size inside a compact set if its energy and its mass are bounded there and
`r` is large. The constant depends only on the bounds for the derivatives of the field.

## Main result

* `SeibergWitten.MovingPath.exists_isBoundedAt_inside`
-/

open Manifold MeasureTheory Quaternion FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A B : Set (ℝ × Y)}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **Bounds inside a compact set** for a solution with bounded energy and mass, near the points of
a larger set. -/
theorem exists_isBoundedAt_inside (D E : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2 ∧ ‖(z p.1).2 p.2‖ ≤ D) →
      ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 ∂(volume.prod (frameVolume e)) ≤
        E * r ^ 2 →
      ∫ p in B, r * |defect l z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ E →
        ∀ p ∈ A, IsBoundedAt he u l v κ r z p.1 p.2 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨B', hB', hAB', hBB'⟩ := exists_compact_between hA isOpen_interior hAB
  have hB'B := hBB'.trans interior_subset
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_sizes_inside (he := he) (u := u) hdir hn D hB hB' hBB'
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_excess_le_mul_inside (he := he) (u := u) hdir hn D E hB hB' hBB'
  obtain ⟨D', hD'⟩ : ∃ D', D' = |D| + κ₁ + κ₂ := ⟨_, rfl⟩
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_gradientNorm_inside (he := he) (u := u) hdir hn D' hB' hA hAB'
  obtain ⟨C, h₄⟩ := exists_isExcessAt (he := he) (u := u) hdir hn D (κ₁ + κ₂)
  obtain ⟨K, hK, h₅⟩ := exists_le_sqrt_of_le_metricLaplacian he hB' hA hAB' (max C E)
  refine ⟨κ₁ + κ₂ + κ₃ + K, by linarith, fun l v r z hr hz hI hm p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have h6 := h₁ l v r z (by linarith) fun p hp => ⟨(hz p hp).1, (hz p hp).2.1⟩
  have h7 := h₂ l v r z (by linarith) hz hI
  have hpB' := interior_subset (hAB' hp)
  obtain ⟨hf, hp', -⟩ := hz p (hB'B hpB')
  have hmono {a b : ℝ} (h : a ≤ b) : a / r ≤ b / r := div_le_div_of_nonneg_right h hr0.le
  have h8 := h₃ l v r z (by linarith) (fun q hq => by
    obtain ⟨h1, h2, -⟩ := hz q (hB'B hq)
    have h3 := h6 q hq
    have h4 := h7 q hq
    have h5 : κ₁ / r ≤ D' / r := hmono (by linarith [abs_nonneg D])
    refine ⟨h1.mono (by linarith [le_abs_self D]), h2, by linarith, h3.2.trans
      (mul_le_mul (by linarith [abs_nonneg D]) (by linarith) h3.1
        (by linarith [abs_nonneg D])), ?_⟩
    have h8 : ‖imQ (antiSelfDual he u (fun t => (z t).1) q.1 q.2)‖ ≤ smoothNorm
        (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) q.1 q.2 :=
      Real.le_sqrt_of_sq_le (by linarith)
    have h9 := mul_le_mul_of_nonneg_left (h1.length_bounds.2.2.trans (le_abs_self D)) hr0.le
    have h10 : 0 ≤ r * ‖(z q.1).2 q.2‖ ^ 2 := by positivity
    have h11 : 0 ≤ κ₁ * r := by positivity
    rw [excess, defect] at h4
    rw [hD']
    linarith) p hp
  have hE := isSmoothFunctionFamily_excess (he := he) (u := u) (r := r) hdir hf.smooth_length
    hp'.smooth
  have hd := isSmoothFunctionFamily_defect hf.smooth_length hp'.smooth
  have h9 := h₅ r (by linarith) _ _ (fun t y => ‖(z t).2 y‖ ^ 2) hE hd (fun q hq => ?_) ?_ p hp
  · have h10 := h6 p hpB'
    have h11 : κ₁ / r ≤ (κ₁ + κ₂ + κ₃ + K) / r := hmono (by linarith)
    have h12 : κ₃ / r ≤ (κ₁ + κ₂ + κ₃ + K) / r := hmono (by linarith)
    have h13 : 0 ≤ defect l z p.1 p.2 + (κ₁ + κ₂ + κ₃ + K) / r := by linarith
    refine ⟨hp', h13, h10.2.trans (mul_le_mul (by linarith) (by linarith) h10.1 (by linarith)),
      h8.1.trans ?_, h8.2.trans (by linarith), h9.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr0.le) h13)
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg r)
  · obtain ⟨h1, h2, h3⟩ := hz q (hB'B hq)
    refine (h₄ l v r z q.1 q.2 hr1 h1 h2 h3 ?_ ?_).mono (le_max_left _ _) hr0.le
    · have := hmono (by linarith : κ₁ ≤ κ₁ + κ₂)
      linarith [(h6 q hq).1]
    · exact (h7 q hq).trans (mul_le_mul_of_nonneg_right (by linarith) hr0.le)
  · have h1 : Continuous fun p : ℝ × Y => r * |defect l z p.1 p.2| :=
      continuous_const.mul hd.continuous.abs
    exact ((setIntegral_mono_set (h1.continuousOn.integrableOn_compact hB)
      (.of_forall fun p => by positivity) hB'B.eventuallyLE).trans hm).trans (le_max_right _ _)

end SeibergWitten.MovingPath
