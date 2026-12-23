/-
The sizes of the parts of the spinor inside a compact set, for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CutOffMaximum
import Canon.Lemmas.SeibergWitten.MovingPath.Excess
import Canon.Lemmas.SeibergWitten.MovingPath.PartLaplacian
import Canon.Lemmas.SeibergWitten.MovingPath.PointBounds

/-!
# The size of the spinor inside a compact set

Let `(a, φ)` be a solution with the perturbation `r l v` near a compact set, where the unit field
`v` and the length `l` change in time. Inside the set `|φ|²` is at most `l`, up to a multiple of
`1 / r`, and `r |β|²` is at most a multiple of `l - |φ|²`, in the same sense.

## Main results

* `SeibergWitten.MovingPath.exists_defect_nonneg_inside`: the bound of the spinor.
* `SeibergWitten.MovingPath.exists_sizes_inside`: the bound of the part across the vacuum.
-/

open Manifold Quaternion FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- The Laplacian `r X - M Y` of `g = r b² - M (l - n² + N / r)`, where `X` is that of `b²` and `Y`
that of `l - n²`. -/
theorem mul_add_mul_le_of_parts {D C K Q M N r l n b a c g X Y : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hl : 1 ≤ D * l) (hM : 8 * D * K ^ 2 + 1 ≤ M) (hN : 0 ≤ N) (hr : 0 < r)
    (hrQ : 72 * D * Q ^ 2 ≤ r) (hrN : 4 * D * N ≤ r)
    (h0 : 0 ≤ l - n ^ 2 + (N + C + 1) / r)
    (hg : g = r * b ^ 2 - M * (l - n ^ 2 + (N + C + 1) / r)) (hg0 : 0 < g)
    (hX : 2 * a ^ 2 + r * (n ^ 2 + l) * b ^ 2 - 2 * K * b * (n + c) - 6 * Q * b * a ≤ X)
    (hY : Y ≤ N / D - (2 * c ^ 2 - r * n ^ 2 * (l - n ^ 2) + 2 * r * l * b ^ 2 - C * n ^ 2)) :
    r * n ^ 2 * g + r / (2 * D) * g ≤ r * X - M * Y := by
  have hD0 : 0 < D := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / D := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hDd : D * d = 1 := by rw [hd]; field_simp
  have hld : d ≤ l := le_of_mul_le_mul_left (hDd.trans_le hl) hD0
  have hMd : 8 * K ^ 2 ≤ M * d := by
    have := mul_le_mul_of_nonneg_right hM hd0.le
    linarith [show 8 * D * K ^ 2 * d = 8 * K ^ 2 by linear_combination 8 * K ^ 2 * hDd]
  have hQd : 72 * Q ^ 2 ≤ r * d := by
    have := mul_le_mul_of_nonneg_right hrQ hd0.le
    linarith [show 72 * D * Q ^ 2 * d = 72 * Q ^ 2 by linear_combination 72 * Q ^ 2 * hDd]
  have hNd : 4 * N ≤ r * d := by
    have := mul_le_mul_of_nonneg_right hrN hd0.le
    linarith [show 4 * D * N * d = 4 * N by linear_combination 4 * N * hDd]
  have hM0 : 0 < M := by linarith [show 0 ≤ 8 * D * K ^ 2 by positivity]
  obtain ⟨W, hW⟩ : ∃ W, W = l - n ^ 2 + (N + C + 1) / r := ⟨_, rfl⟩
  have hrW : r * W = r * (l - n ^ 2) + N + C + 1 := by
    rw [hW]
    field_simp
    ring
  rw [← hW] at h0 hg
  have key {x p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : x ^ 2 ≤ 4 * p * q) : x ≤ p + q :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (p - q)]) (by positivity)).2
  have h1 : 6 * r * Q * b * a ≤ 2 * r * a ^ 2 + r ^ 2 * b ^ 2 * d / 16 := by
    refine key (by positivity) (by positivity) ?_
    have := mul_le_mul_of_nonneg_right hQd (by positivity : 0 ≤ r ^ 2 * b ^ 2 * a ^ 2 / 2)
    linarith
  have h2 : 2 * r * K * b * c ≤ 2 * M * c ^ 2 + r ^ 2 * b ^ 2 * d / 16 := by
    refine key (by positivity) (by positivity) ?_
    have := mul_le_mul_of_nonneg_right hMd (by positivity : 0 ≤ r ^ 2 * b ^ 2 * c ^ 2 / 2)
    linarith
  have h3 : 2 * r * K * b * n ≤ M * n ^ 2 + r ^ 2 * b ^ 2 * d / 8 := by
    refine key (by positivity) (by positivity) ?_
    have := mul_le_mul_of_nonneg_right hMd (by positivity : 0 ≤ r ^ 2 * b ^ 2 * n ^ 2 / 2)
    linarith
  have h4 : r ^ 2 * b ^ 2 * n ^ 2 = r * n ^ 2 * g + M * n ^ 2 * (r * (l - n ^ 2) + N + C + 1) := by
    rw [← hrW, hg]
    ring
  have h5 : r ^ 2 * b ^ 2 * d ≤ r ^ 2 * b ^ 2 * l := by gcongr
  have h6 : r ^ 2 * b ^ 2 * d = r * d * g + r * d * (M * W) := by
    rw [hg]
    ring
  have hMW : 0 ≤ M * W := by positivity
  have h7 : 4 * N * (M * W) ≤ r * d * (M * W) := by gcongr
  have h8 : N * M * (l - n ^ 2) ≤ N * M * W := by
    gcongr
    rw [hW]
    exact le_add_of_nonneg_right (by positivity)
  have h9 : N * M * d ≤ N * M * l := by gcongr
  have h10 := mul_le_mul_of_nonneg_left hX hr.le
  have h11 := mul_le_mul_of_nonneg_left hY hM0.le
  have h12 : N / D = N * d := by rw [hd]; ring
  have h13 : r / (2 * D) * g = r * d * g / 2 := by rw [hd]; ring
  have h14 : 0 ≤ M * (r * l * b ^ 2) := by
    have : 0 < l := hd0.trans_le hld
    positivity
  have h15 : 0 ≤ r * d * g := by positivity
  have h16 : 0 ≤ r * d * (M * W) := by positivity
  rw [h12] at h11
  rw [h13]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **The bound of the spinor** inside a compact set. -/
theorem exists_defect_nonneg_inside (D : ℝ) {A B : Set (ℝ × Y)} (hB : IsCompact B)
    (hA : IsCompact A) (hAB : A ⊆ interior B) : ∃ κ, 0 ≤ κ ∧ ∀ l v r z, 0 < r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2) →
      ∀ p ∈ A, 0 ≤ defect l z p.1 p.2 + κ / r := by
  obtain ⟨C, hC, h⟩ := exists_le_div_of_mul_sq_le he hA hB hAB
  obtain ⟨K, hK, hφ⟩ := exists_abs_metricLaplacian_norm_sq_sub_le (he := he) (u := u) hdir hn
  obtain ⟨L, hL, hl⟩ := exists_abs_metricLaplacian_le he
  refine ⟨K + L * D ^ 2 + C, by positivity, fun l v r z hr hB p hp => ?_⟩
  have hp' := hB p (interior_subset (hAB hp))
  have hls := hp'.1.smooth_length
  have hφs := isSmoothFunctionFamily_norm_sq (show IsSmoothFunctionFamily fun t => (z t).2 from
    hp'.2.smooth.2)
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (K + L * D ^ 2) / r := contMDiff_const
  have h1 := h (fun t y => ‖(z t).2 y‖ ^ 2 - l t y - (K + L * D ^ 2) / r) ((hφs.sub hls).sub hc) r
    hr (fun q hq h0 => ?_) p hp
  · rw [defect, add_div]
    linarith
  · rw [metricLaplacian_sub he (hφs.sub hls) hc, metricLaplacian_sub he hφs hls,
      metricLaplacian_const]
    obtain ⟨hv, hz⟩ := hB q hq
    obtain ⟨hD, hl0, -⟩ := hv.length_bounds
    have h1 := (abs_le.1 (hφ l v r z q.1 q.2 hz hv.eventually_dotProduct_self.self_of_nhds)).1
    have h2 := (abs_le.1 (hl l q.1 q.2).2).2
    have h3 := mul_le_mul_of_nonneg_left ((derivSize_mono (e := e) (Nat.le_succ 2) l q.1 q.2).trans
      hv.derivSize_length_le) hL
    have h4 := hv.one_le
    have h5 : 0 ≤ r * l q.1 q.2 * ‖betaField he u v z q.1 q.2‖ ^ 2 := by positivity
    simp only [defect] at h1
    set P := ‖(z q.1).2 q.2‖ ^ 2
    obtain ⟨g, hg⟩ : ∃ g, g = P - l q.1 q.2 - (K + L * D ^ 2) / r := ⟨_, rfl⟩
    rw [← hg] at h0 ⊢
    have h6 : 0 ≤ (K + L * D ^ 2) / r := by positivity
    have h7 : r * g * g ≤ r * g * P := by gcongr; linarith
    have h8 : r * P * g = r * P * (P - l q.1 q.2) - P * (K + L * D ^ 2) := by
      rw [hg]
      field_simp
    have h9 : L * D * 1 ≤ L * D * (D * P) := by
      gcongr
      refine h4.trans ?_
      gcongr
      linarith
    linarith [sq_nonneg (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2)]

/-- **The bound of the part across the vacuum** inside a compact set. -/
theorem exists_sizes_inside (D : ℝ) {A B : Set (ℝ × Y)} (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2) → ∀ p ∈ A,
      0 ≤ defect l z p.1 p.2 + κ / r ∧
        r * ‖betaField he u v z p.1 p.2‖ ^ 2 ≤ κ * (defect l z p.1 p.2 + κ / r) := by
  by_cases hD : 1 ≤ D
  swap
  · exact ⟨1, le_rfl, fun l v r z _ h p hp =>
      absurd (h p (interior_subset (hAB hp))).1.length_bounds.1 hD⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨B₁, hB₁, hAB₁, hBB₁⟩ := exists_compact_between hA isOpen_interior hAB
  obtain ⟨B₂, hB₂, hAB₂, hBB₂⟩ := exists_compact_between hA isOpen_interior hAB₁
  obtain ⟨κ₀, hκ₀, h₀⟩ := exists_defect_nonneg_inside (he := he) hdir hn D hB hB₁ hBB₁
  obtain ⟨S₁, hS₁, h₁⟩ := exists_le_div_of_mul_sq_le he hB₂ hB₁ hBB₂
  obtain ⟨S₂, hS₂, h₂⟩ := exists_le_div_of_mul_le he hA hB₂ hAB₂
  obtain ⟨C, hC, hφ⟩ := exists_abs_metricLaplacian_norm_sq_sub_le (he := he) (u := u) hdir hn
  obtain ⟨L, hL, hl⟩ := exists_abs_metricLaplacian_le he
  obtain ⟨K, hK, hβ⟩ := exists_covariantLaplacian_betaField (he := he) hdir hn D
  obtain ⟨Q, hQ, hd⟩ := exists_norm_le_of_continuous
    fun j => (contMDiff_frameDivergence he j).continuous
  set M := 8 * D * K ^ 2 + 1
  set N := κ₀ + L * D ^ 2
  set E := S₂ * S₁ * (2 * D)
  have hM : 0 < M := by positivity
  have hN : 0 ≤ N := by positivity
  have hE : 0 ≤ E := by positivity
  have hQ' : 0 ≤ 72 * D * Q ^ 2 := by positivity
  have hN' : 0 ≤ 4 * D * N := by positivity
  refine ⟨M + (N + C + 1) + E + 72 * D * Q ^ 2 + 4 * D * N, by linarith,
    fun l v r z hr h p hp => ?_⟩
  set κ := M + (N + C + 1) + E + 72 * D * Q ^ 2 + 4 * D * N with hκ
  have hr0 : 0 < r := by linarith
  have hp' := h p (interior_subset (hAB hp))
  have hls := hp'.1.smooth_length
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hp'.2.smooth.1
  have hφs := isSmoothFunctionFamily_norm_sq (show IsSmoothFunctionFamily fun t => (z t).2 from
    hp'.2.smooth.2)
  have hβs := isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hp'.1.smooth_direction
    hp'.2.smooth
  have hβ2 := isSmoothFunctionFamily_norm_sq hβs
  have hds : IsSmoothFunctionFamily (defect l z) := hls.sub hφs
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (N + C + 1) / r := contMDiff_const
  have hdc : IsSmoothFunctionFamily fun t y => defect l z t y + (N + C + 1) / r := hds.add hc
  have hrβ : IsSmoothFunctionFamily fun t y => r * ‖betaField he u v z t y‖ ^ 2 := hβ2.const_smul r
  have hMd : IsSmoothFunctionFamily fun t y => M * (defect l z t y + (N + C + 1) / r) :=
    hdc.const_smul M
  have hg := hrβ.sub hMd
  have h3 (q : ℝ × Y) (hq : q ∈ B₁) : 0 ≤ defect l z q.1 q.2 + (N + C + 1) / r := by
    refine (h₀ l v r z hr0 h q hq).trans (by gcongr; linarith [show 0 ≤ L * D ^ 2 by positivity])
  have key (q : ℝ × Y) (hq : q ∈ B₁) (g : ℝ) (hgq : g = r * ‖betaField he u v z q.1 q.2‖ ^ 2 -
      M * (defect l z q.1 q.2 + (N + C + 1) / r)) (hg0 : 0 < g) :
      r * ‖(z q.1).2 q.2‖ ^ 2 * g + r / (2 * D) * g ≤ metricLaplacian he (fun t y =>
        r * ‖betaField he u v z t y‖ ^ 2 - M * (defect l z t y + (N + C + 1) / r)) q.1 q.2 := by
    obtain ⟨hv, hz⟩ := h q (interior_subset (hBB₁ hq))
    rw [metricLaplacian_sub he hrβ hMd, metricLaplacian_const_mul he hβ2,
      metricLaplacian_const_mul he hdc, metricLaplacian_add he hds hc, metricLaplacian_const,
      add_zero]
    refine mul_add_mul_le_of_parts (C := C) (K := K) (Q := Q)
      (a := gradientNorm he u (fun t => (z t).1) (betaField he u v z) q.1 q.2)
      (c := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) q.1 q.2) hD hC hv.one_le le_rfl
      hN hr0 (by linarith) (by linarith) (h3 q hq) hgq hg0 ?_ ?_
    · have e1 := hβ l v r z q.1 q.2 hv hz
      have e2 : ‖∑ j, frameDivergence he j q.2 • covariantPath he u (fun t => (z t).1) (some j)
          (betaField he u v z) q.1 q.2‖ ≤
            3 * (Q * gradientNorm he u (fun t => (z t).1) (betaField he u v z) q.1 q.2) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
          (Q * gradientNorm he u (fun t => (z t).1) (betaField he u v z) q.1 q.2)
            fun j _ => ?_).trans_eq (by simp))
        rw [norm_smul]
        exact mul_le_mul (hd j q.2) (norm_covariantPath_le _ _ _) (norm_nonneg _) hQ
      have hb := norm_nonneg (betaField he u v z q.1 q.2)
      have e3 := (abs_le.1 ((abs_real_inner_le_norm (betaField he u v z q.1 q.2) _).trans
        (mul_le_mul_of_nonneg_left e1 hb))).1
      have e4 := (abs_le.1 ((abs_real_inner_le_norm (betaField he u v z q.1 q.2) _).trans
        (mul_le_mul_of_nonneg_left e2 hb))).1
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at e3
      rw [metricLaplacian_norm_sq (a := fun t => (z t).1) hdir hn ha hβs, inner_add_right]
      linarith
    · have e1 := (abs_le.1 (hφ l v r z q.1 q.2 hz hv.eventually_dotProduct_self.self_of_nhds)).1
      have e2 := (abs_le.1 (hl l q.1 q.2).2).2
      have e3 := mul_le_mul_of_nonneg_left ((derivSize_mono (e := e) (Nat.le_succ 2) l q.1
        q.2).trans hv.derivSize_length_le) hL
      have e4 : L * D ≤ N / D := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have e5 : metricLaplacian he (defect l z) q.1 q.2 = metricLaplacian he l q.1 q.2 -
        metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) q.1 q.2 := metricLaplacian_sub he hls hφs ..
      rw [e5]
      simp only [defect] at e1
      linarith
  have h4 (q : ℝ × Y) (hq : q ∈ B₁) : r * ‖betaField he u v z q.1 q.2‖ ^ 2 -
      M * (defect l z q.1 q.2 + (N + C + 1) / r) ≤ r * ‖(z q.1).2 q.2‖ ^ 2 := by
    have hv1 := (h q (interior_subset (hBB₁ hq))).1.eventually_dotProduct_self.self_of_nhds
    have h5 : ‖(z q.1).2 q.2‖ ^ 2 = ‖alphaField he u v z q.1 q.2‖ ^ 2 +
        ‖betaField he u v z q.1 q.2‖ ^ 2 := norm_sq_eq hv1 (hn q.2)
    have h6 := mul_nonneg hr0.le (sq_nonneg ‖alphaField he u v z q.1 q.2‖)
    have h7 := mul_nonneg hM.le (h3 q hq)
    rw [h5]
    linarith
  have h5 (q : ℝ × Y) (hq : q ∈ B₂) : r * ‖betaField he u v z q.1 q.2‖ ^ 2 -
      M * (defect l z q.1 q.2 + (N + C + 1) / r) ≤ S₁ := by
    refine (h₁ _ hg 1 one_pos (fun q hq hg0 => ?_) q hq).trans_eq (div_one _)
    refine le_trans ?_ (key q hq _ rfl hg0)
    rw [one_mul, sq]
    exact (mul_le_mul_of_nonneg_right (h4 q hq) hg0.le).trans
      (le_add_of_nonneg_right (by positivity))
  have h6 := h₂ _ hg (r / (2 * D)) S₁ (by positivity) hS₁ h5 (fun q hq hg0 =>
    le_trans (le_add_of_nonneg_left (by positivity))
      (key q (interior_subset (hBB₂ hq)) _ rfl hg0)) p hp
  have h7 := h3 p (interior_subset (hAB₁ hp))
  have h8 : S₂ * S₁ / (r / (2 * D)) = E / r := by
    simp only [E]
    field_simp
  have h9 : (N + C + 1) / r ≤ κ / r := by gcongr; linarith
  refine ⟨by linarith, ?_⟩
  rw [h8] at h6
  have h10 : E / r ≤ κ * (κ / r - (N + C + 1) / r) := by
    rw [← sub_div, mul_div_assoc']
    gcongr
    exact (show E ≤ κ - (N + C + 1) by linarith).trans
      (le_mul_of_one_le_left (by linarith) (by linarith))
  have h11 := mul_le_mul_of_nonneg_right (show M ≤ κ by linarith) h7
  linarith

end SeibergWitten.MovingPath
