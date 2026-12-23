/-
Solutions near the vacuum inside a compact set, for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.Decay
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorBounds

/-!
# The vacuum for a moving field

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time, and let `|φ|²` be at least `3 l / 4` near a compact set. If the energy is at
most a multiple of `r²`, the solution is near the vacuum there: its curvature is bounded, and `|φ|²`
is `l` up to a multiple of `1 / r`. No bound of the mass is needed.

## Main result

* `SeibergWitten.MovingPath.exists_vacuum_inside`
-/

open Manifold MeasureTheory MonopoleFloer Quaternion FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A B : Set (ℝ × Y)}

/-- A solution of the expected size is so for all larger constants. -/
theorem IsBoundedAt.mono {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {κ κ' r : ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y} (h : IsBoundedAt he u l v κ r z t y)
    (hκ : κ ≤ κ') (hr : 0 < r) : IsBoundedAt he u l v κ' r z t y := by
  have h0 := h.nonneg
  have h1 : defect l z t y + κ / r ≤ defect l z t y + κ' / r := by gcongr
  exact ⟨h.toIsPathAt, h.defect_nonneg.trans h1,
    h.norm_sq_betaField_le.trans (mul_le_mul hκ h1 h.defect_nonneg (h0.trans hκ)),
    h.gradientNorm_sq_le.trans (mul_le_mul (mul_le_mul_of_nonneg_right hκ hr.le) h1
      h.defect_nonneg (mul_nonneg (h0.trans hκ) hr.le)),
    h.gradientNorm_sq_betaField_le.trans hκ,
    h.excess_le.trans (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg r))⟩

variable [CompactSpace Y] [T2Space Y]

/-- **Barriers**: functions which are constant on a compact set, vanish off a neighbourhood of it
and have small derivatives. -/
theorem exists_barrier_of_isCompact
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {O : Set (ℝ × Y)}
    (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O) : ∃ c, 0 < c ∧ ∃ h : ℝ → Y → ℝ,
      IsSmoothFunctionFamily h ∧ (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) ∧
      (∀ t y, -1 ≤ pathLaplacian e h t y) ∧ (∀ p ∈ A, h p.1 p.2 = c) ∧
      ∀ t y, 0 < h t y → (t, y) ∈ O := by
  obtain ⟨ψ, hψ, -, hψA, L, hL, hLO, hψL⟩ := exists_cutoff hO hA hAO
  obtain ⟨T, hT⟩ := hL.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_le (he := fun _ : ℝ => he) (isFrameFamily_const he)
    (isCompact_singleton (x := (0 : ℝ))) hψ T
  have hψT : tsupport (fun p : ℝ × Y => ψ p.1 p.2) ⊆ L :=
    closure_minimal (fun p hp => by_contra fun h => hp (hψL p h)) hL.isClosed
  have h1 (t : ℝ) (y : Y) : (∀ i, |pathDeriv e i ψ t y| ≤ K) ∧ |pathLaplacian e ψ t y| ≤ K := by
    by_cases hp : (t, y) ∈ L
    · exact ⟨(h 0 rfl t (hT _ hp) y).1, (h 0 rfl t (hT _ hp) y).2.1⟩
    · obtain ⟨h2, h3⟩ := pathDeriv_eq_zero_of_notMem_tsupport he (f := ψ) fun h => hp (hψT h)
      have h4 (j : Fin 3) : frameDeriv e j (ψ t) y = 0 := h2 (some j)
      simp only [metricLaplacian, h4, mul_zero, Finset.sum_const_zero, add_zero] at h3
      simp [h2, h3, hK]
  refine ⟨(2 * K + 1)⁻¹, by positivity, fun t y => (2 * K + 1)⁻¹ * ψ t y, hψ.const_smul _,
    fun t y => ?_, fun t y => ?_, fun p hp => by simp [hψA p hp], fun t y hty => ?_⟩
  · simp only [pathDeriv_const_mul _ hψ, mul_pow, ← Finset.mul_sum]
    have h2 : ∑ i, pathDeriv e i ψ t y ^ 2 ≤ (2 * K) ^ 2 :=
      (Finset.sum_le_card_nsmul _ _ (K ^ 2) fun i _ => sq_le_sq' (abs_le.1 ((h1 t y).1 i)).1
        (abs_le.1 ((h1 t y).1 i)).2).trans_eq (by simp; ring)
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact h2.trans (by gcongr; linarith)
  · rw [pathLaplacian_const_mul he hψ, ← neg_le_neg_iff, neg_neg, ← mul_neg,
      inv_mul_le_iff₀ (by positivity)]
    linarith [(abs_le.1 (h1 t y).2).1]
  · by_contra h2
    simp [hψL (t, y) fun h3 => h2 (hLO h3)] at hty

variable [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- The excess is bounded where the spinor is not small. -/
private theorem exists_excess_le_inside {D : ℝ} (hD : 1 ≤ D) (E : ℝ) (hB : IsCompact B)
    (hA : IsCompact A) (hAB : A ⊆ interior B) : ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2 ∧
        4 * defect l z p.1 p.2 ≤ l p.1 p.2) →
      ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 ∂(volume.prod (frameVolume e)) ≤
        E * r ^ 2 → ∀ p ∈ A, 0 ≤ defect l z p.1 p.2 + κ / r ∧
          r * ‖betaField he u v z p.1 p.2‖ ^ 2 ≤ κ * (defect l z p.1 p.2 + κ / r) ∧
          excess he u l r z p.1 p.2 ≤ κ := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨B₁, hB₁, hAB₁, hBB₁⟩ := exists_compact_between hA isOpen_interior hAB
  obtain ⟨B₂, hB₂, hAB₂, hBB₂⟩ := exists_compact_between hA isOpen_interior hAB₁
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_sizes_inside (he := he) (u := u) hdir hn D hB hB₁ hBB₁
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_excess_le_mul_inside (he := he) (u := u) hdir hn (D + 1) E hB₁ hB₂
    hBB₂
  obtain ⟨K, hK, h₃⟩ := exists_le_metricLaplacian_excess (he := he) (u := u) hdir hn D
  obtain ⟨S, hS, h₄⟩ := exists_le_div_of_mul_le he hA hB₂ hAB₂
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * D * K * (D + 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * D * S * κ₂ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hDK : 0 ≤ 4 * D * K := by positivity
  refine ⟨κ₁ + κ₂ + 4 * D * K + P + Q, by linarith, fun l v r z hr hz hI p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hB₁B := hBB₁.trans interior_subset
  have hB₂B₁ := hBB₂.trans interior_subset
  have hpB₂ := interior_subset (hAB₂ hp)
  have h5 := h₁ l v r z (by linarith) fun p hp => ⟨(hz p hp).1, (hz p hp).2.1⟩
  have hφ {q : ℝ × Y} (hq : q ∈ B₁) : ‖(z q.1).2 q.2‖ ^ 2 ≤ D + 1 := by
    have h6 := (h5 q hq).1
    have h7 : κ₁ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    rw [defect] at h6
    linarith [(hz q (hB₁B hq)).1.length_bounds.2.2]
  obtain ⟨hf, hz', -⟩ := hz p (hB₁B (hB₂B₁ hpB₂))
  have h6 : ∀ q ∈ B₂, excess he u l r z q.1 q.2 ≤ κ₂ * r := by
    refine h₂ l v r z (by linarith) (fun q hq => ⟨(hz q (hB₁B hq)).1.mono (by linarith),
      (hz q (hB₁B hq)).2.1, ?_⟩) ?_
    · exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ((hφ hq).trans (by
        linarith [sq_nonneg D, sq (D + 1)]))
    · have h8 : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
        continuous_finsetSum _ fun k _ => ((show IsSmoothFunctionFamily fun t => (z t).1 from
          hz'.smooth.1).clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
            k)).deriv.continuous.pow 2
      exact (setIntegral_mono_set (h8.continuousOn.integrableOn_compact hB) (.of_forall fun p =>
        Finset.sum_nonneg fun k _ => sq_nonneg _) hB₁B.eventuallyLE).trans hI
  have h7 := h₄ (fun t y => excess he u l r z t y - P)
    ((isSmoothFunctionFamily_excess hdir hf.smooth_length hz'.smooth).sub contMDiff_const)
    (r / (2 * D)) (κ₂ * r) (by positivity) (by positivity) (fun q hq => by linarith [h6 q hq])
    (fun q hq h0 => ?_) p hp
  · have h8 : S * (κ₂ * r) / (r / (2 * D)) = Q := by
      rw [hQ]
      field_simp
    rw [h8] at h7
    have h9 := h5 p (hB₂B₁ hpB₂)
    have h10 : κ₁ / r ≤ (κ₁ + κ₂ + 4 * D * K + P + Q) / r := by gcongr; linarith
    refine ⟨by linarith, h9.2.trans (mul_le_mul (by linarith) (by linarith) h9.1 (by linarith)), ?_⟩
    linarith
  · obtain ⟨h1, h2, h3⟩ := hz q (hB₁B (hB₂B₁ hq))
    rw [metricLaplacian_sub he (isSmoothFunctionFamily_excess hdir h1.smooth_length h2.smooth)
      (show IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => P from contMDiff_const),
      metricLaplacian_const, sub_zero]
    refine le_trans ?_ (h₃ l v r z q.1 q.2 hr1 h1 h2)
    obtain ⟨X, hX⟩ : ∃ X, X = excess he u l r z q.1 q.2 := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = ‖(z q.1).2 q.2‖ ^ 2 := ⟨_, rfl⟩
    rw [← hX] at h0 ⊢
    rw [← hN, abs_of_pos (by linarith)]
    have hX0 : 0 < X := by linarith
    have h8 : N ≤ D + 1 := hN ▸ hφ (hB₂B₁ hq)
    have h9 : 3 ≤ 4 * D * N := by
      rw [defect, ← hN] at h3
      have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ D)
      linarith [h1.one_le]
    obtain ⟨m, hm⟩ : ∃ m, m = r / (2 * D) := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have hmr : r = 2 * D * m := by rw [hm]; field_simp
    have h10 : 2 * K ≤ m := by
      rw [hm, le_div_iff₀ (by positivity)]
      linarith
    have h11 := mul_le_mul_of_nonneg_right h9 (mul_pos hm0 hX0).le
    have h12 := mul_le_mul_of_nonneg_right h10 hX0.le
    have h13 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ K * (2 * D * m))
    rw [← hm, hP, hmr]
    linarith

/-- **The vacuum**: bounds inside a compact set near which the spinor is not small. -/
theorem exists_vacuum_inside (D E : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2 ∧
        4 * defect l z p.1 p.2 ≤ l p.1 p.2) →
      ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 ∂(volume.prod (frameVolume e)) ≤
        E * r ^ 2 → ∀ p ∈ A, IsBoundedAt he u l v κ r z p.1 p.2 ∧
          r * |defect l z p.1 p.2| ≤ κ ∧ r * ‖betaField he u v z p.1 p.2‖ ≤ κ ∧
          gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ≤ κ ∧
          ∀ k, |deriv (fun s => (z s).1 p.2 k) p.1| ≤ κ ∧
            |MonopoleFloer.starCurvature he u (z p.1).1 p.2 k| ≤ κ := by
  by_cases hD : 1 ≤ D
  swap
  · exact ⟨1, le_rfl, fun l v r z _ h _ p hp =>
      absurd (h p (interior_subset (hAB hp))).1.length_bounds.1 hD⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨B₁, hB₁, hAB₁, hBB₁⟩ := exists_compact_between hA isOpen_interior hAB
  obtain ⟨B₂, hB₂, hAB₂, hBB₂⟩ := exists_compact_between hA isOpen_interior hAB₁
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_excess_le_inside (he := he) (u := u) hdir hn hD E hB hB₁ hBB₁
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_gradientNorm_inside (he := he) (u := u) hdir hn (D + κ₁) hB₁ hB₂
    hBB₂
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = D + κ₁ + κ₂ := ⟨_, rfl⟩
  obtain ⟨C, hC, h₃⟩ := exists_one_sub_norm_sq_alphaField_le (he := he) (u := u) hdir hn D κ
  obtain ⟨S, hS, h₄⟩ := exists_point_bounds (e := e) (he := he) (u := u) hn D κ
  obtain ⟨c, hc, h, hh, hh1, hh2, hhA, hhB⟩ := exists_barrier_of_isCompact he isOpen_interior hA
    hAB₂
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * C ^ 3 / c ^ 2 + C := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have h5 : 0 ≤ 4 * D * (κ₁ * (D + 1)) := by positivity
  have h6 : 0 ≤ S * (N + S) := by positivity
  have h7 : 0 ≤ D * N := by positivity
  refine ⟨κ + D * N + S * (N + S) + C + S + 4 * D * (κ₁ * (D + 1)), by linarith,
    fun l v r z hr hz hI p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have h8 := h₁ l v r z (by linarith) hz hI
  have hB₁B := hBB₁.trans interior_subset
  have hB₂B₁ := hBB₂.trans interior_subset
  have hpB₂ := interior_subset (hAB₂ hp)
  have h9 := h₂ l v r z (by linarith) fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hz q (hB₁B hq)
    obtain ⟨h4, h5, h6⟩ := h8 q hq
    have h7 : κ₁ / r ≤ (D + κ₁) / r := by gcongr; linarith
    refine ⟨h1.mono (by linarith), h2, by linarith, h5.trans (mul_le_mul (by linarith)
      (by linarith) h4 (by linarith)), ?_⟩
    have h8 : ‖imQ (antiSelfDual he u (fun t => (z t).1) q.1 q.2)‖ ≤ smoothNorm
        (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) q.1 q.2 :=
      Real.le_sqrt_of_sq_le (by linarith)
    rw [excess] at h6
    have h9 := mul_le_mul_of_nonneg_left (show defect l z q.1 q.2 ≤ D by
      linarith [h1.length_bounds.2.2, h1.length_bounds.2.1]) hr0.le
    have h10 := mul_le_mul_of_nonneg_left hr1 (by linarith : 0 ≤ κ₁)
    linarith
  have h10 (q : ℝ × Y) (hq : q ∈ B₂) : IsFieldAt e D l v q.1 q.2 ∧
      IsBoundedAt he u l v κ r z q.1 q.2 ∧ l q.1 q.2 ≤ 2 * ‖alphaField he u v z q.1 q.2‖ ^ 2 := by
    obtain ⟨h1, h2, h3⟩ := hz q (hB₁B (hB₂B₁ hq))
    obtain ⟨h4, h5, h6⟩ := h8 q (hB₂B₁ hq)
    obtain ⟨h7, h8⟩ := h9 q hq
    have h9 : κ₁ / r ≤ κ / r := by gcongr; linarith
    have h10 : κ₂ / r ≤ κ / r := by gcongr; linarith
    refine ⟨h1, ⟨h2, by linarith, h5.trans (mul_le_mul (by linarith) (by linarith) h4
      (by linarith)), h7.trans ?_, h8.trans (by linarith), h6.trans ?_⟩, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr0.le)
          (by linarith))
    · exact (show κ₁ ≤ κ by linarith).trans
        (le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.2 hr1))
    · have h11 : ‖(z q.1).2 q.2‖ ^ 2 = ‖alphaField he u v z q.1 q.2‖ ^ 2 +
          ‖betaField he u v z q.1 q.2‖ ^ 2 :=
        norm_sq_eq h1.eventually_dotProduct_self.self_of_nhds (hn q.2)
      obtain ⟨-, hl, hlD⟩ := h1.length_bounds
      have h12 : κ₁ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
      have h13 := h5.trans (mul_le_mul_of_nonneg_left (show _ ≤ D + 1 by linarith)
        (by linarith : 0 ≤ κ₁))
      have h14 := mul_le_mul_of_nonneg_left h13 (by linarith : 0 ≤ 4 * D)
      have h15 : 4 * D * ‖betaField he u v z q.1 q.2‖ ^ 2 ≤ 1 :=
        le_of_mul_le_mul_left (by linarith) hr0
      have h16 : 4 * ‖betaField he u v z q.1 q.2‖ ^ 2 ≤ l q.1 q.2 :=
        le_of_mul_le_mul_left (by linarith [h1.one_le]) (by linarith : 0 < D)
      rw [defect, h11] at h3
      linarith
  obtain ⟨hf, hb, -⟩ := h10 p hpB₂
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - ‖alphaField he u v z p.1 p.2‖ ^ 2 / l p.1 p.2 := ⟨_, rfl⟩
  have h11 : r * s ≤ N := by
    have h12 := h₃ r (by linarith) l v z hf.smooth_length hf.smooth_direction hb.smooth h hh hh1
      (fun t y => le_trans (by simpa using hr1) (hh2 t y)) B₂ hB₂
      (fun t y hty => interior_subset (hhB t y hty)) h10 p.1 p.2 (by rw [hhA p hp]; exact hc)
    rw [← hs, hhA p hp] at h12
    obtain ⟨x, hx⟩ : ∃ x, x = √r * c / C := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; positivity
    have hx2 : x ^ 2 = r * c ^ 2 / C ^ 2 := by rw [hx, div_pow, mul_pow, Real.sq_sqrt hr0.le]
    have h13 : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, ← inv_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.quadratic_le_exp_of_nonneg hx0.le])
    calc r * s ≤ r * (C * (2 / x ^ 2) + C / r) := by
          rw [← hx] at h12
          exact mul_le_mul_of_nonneg_left (h12.trans (by gcongr)) hr0.le
      _ = N := by
          rw [hx2, hN]
          field_simp
  obtain ⟨-, -, h12, -, -, -, h13, -⟩ := h₄ r (by linarith) l v z p.1 p.2 hf hb _ s rfl hs
  obtain ⟨-, hl, hlD⟩ := hf.length_bounds
  have h14 : r * (l p.1 p.2 * s) ≤ D * N := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h11 hl.le).trans (mul_le_mul_of_nonneg_right hlD hN0.le)
  have h15 : defect l z p.1 p.2 ≤ l p.1 p.2 * s := by
    have h16 : ‖(z p.1).2 p.2‖ ^ 2 = ‖alphaField he u v z p.1 p.2‖ ^ 2 +
        ‖betaField he u v z p.1 p.2‖ ^ 2 :=
      norm_sq_eq hf.eventually_dotProduct_self.self_of_nhds (hn p.2)
    rw [hs, mul_sub, mul_div_cancel₀ _ hl.ne', mul_one, defect, h16]
    linarith [sq_nonneg ‖betaField he u v z p.1 p.2‖]
  have h16 : r * (defect l z p.1 p.2 + κ / r) = r * defect l z p.1 p.2 + κ := by field_simp
  have h17 := mul_nonneg hr0.le hb.defect_nonneg
  have h18 := (mul_le_mul_of_nonneg_left h15 hr0.le).trans h14
  have h19 : κ * (r * (defect l z p.1 p.2 + κ / r)) ≤ (κ + D * N) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) h17 (by linarith)
  have h20 (k : Fin 3) := abs_le.1 ((abs_apply_le_norm_imQ _ k).trans h12)
  have h21 (k : Fin 3) := abs_le.1 ((abs_apply_le_norm_imQ _ k).trans h13)
  have h22 : S * (r * s + S) ≤ S * (N + S) := by gcongr
  have h23 := (h8 p (hB₂B₁ hpB₂)).2.2
  simp only [antiSelfDual] at h21
  refine ⟨hb.mono (by linarith) hr0, ?_, ?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · refine (le_of_eq ?_).trans (abs_le.2 ⟨?_, ?_⟩ : |r * defect l z p.1 p.2| ≤ _)
    · rw [abs_mul, abs_of_pos hr0]
    · linarith
    · linarith
  · refine (abs_le_of_sq_le_sq' (b := κ + D * N) ?_ (by linarith)).2.trans (by linarith)
    refine le_trans ?_ h19
    have := mul_le_mul_of_nonneg_left hb.norm_sq_betaField_le hr0.le
    linarith
  · refine (abs_le_of_sq_le_sq' (b := κ + D * N) ?_ (by linarith)).2.trans (by linarith)
    exact hb.gradientNorm_sq_le.trans (by linarith)
  · rw [abs_le]
    constructor <;> linarith [(h20 k).1, (h20 k).2, (h21 k).1, (h21 k).2]
  · rw [abs_le]
    constructor <;> linarith [(h20 k).1, (h20 k).2, (h21 k).1, (h21 k).2]

end SeibergWitten.MovingPath
