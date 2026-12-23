/-
The excess of the curvature of a solution for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.AntiSelfDual

/-!
# The excess of the curvature for a moving field

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time. The length of the anti-self-dual curvature is expected to be `r (l - |φ|²)`. The
excess over this value is bounded below by its Laplacian: the derivatives of the spinor cancel.

## Main results

* `SeibergWitten.MovingPath.exists_le_metricLaplacian_excess`: the inequality.
-/

open Filter Manifold Quaternion FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The inequality for the length of the anti-self-dual curvature, divided by this length. -/
theorem le_laplacian_of_mul {K r N x P G W L : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hN : 0 < N)
    (hNx : N ^ 2 = 1 + x ^ 2) (hP : 0 ≤ P) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (h : r * P * x ^ 2 - 2 * r * x * G - K * (r * x * (P + W) + x ^ 2) ≤ N * L) :
    r * P * N - 2 * r * G - r * (P + K * (P + W)) - K * N ≤ L := by
  have hxN : x ≤ N := abs_le_of_sq_le_sq' (by linarith) hN.le |>.2
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg x]
  refine le_of_mul_le_mul_left (le_trans ?_ h) hN
  have h1 : x ^ 2 = N ^ 2 - 1 := by linarith
  have h2 := mul_nonneg (mul_nonneg hr hG) (sub_nonneg.2 hxN)
  have h3 := mul_nonneg (mul_nonneg hr hP) (sub_nonneg.2 hN1)
  have h4 := mul_nonneg (mul_nonneg hr (mul_nonneg hK (add_nonneg hP hW))) (sub_nonneg.2 hxN)
  rw [h1]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r D : ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}

variable (he) in
/-- The Laplacian is bounded by the derivatives. -/
theorem exists_abs_metricLaplacian_le : ∃ C, 0 ≤ C ∧ ∀ f : ℝ → Y → ℝ, ∀ t y,
    |pathLaplacian e f t y| ≤ C * derivSize e 2 f t y ∧
      |metricLaplacian he f t y| ≤ C * derivSize e 2 f t y := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_of_continuous
    fun j => (contMDiff_frameDivergence he j).continuous
  refine ⟨4 + 3 * K, by positivity, fun f t y => ?_⟩
  have hX := derivSize_nonneg (e := e) 2 f t y
  set X := derivSize e 2 f t y
  have h1 (i : Option (Fin 3)) : |pathDeriv e i f t y| ≤ X :=
    (derivSize_pathDeriv_le 0 f i t y).trans (derivSize_mono one_le_two f t y)
  have h2 (i : Option (Fin 3)) : |pathDeriv e i (pathDeriv e i f) t y| ≤ X :=
    (derivSize_pathDeriv_le 0 _ i t y).trans (derivSize_pathDeriv_le 1 f i t y)
  have h3 : |pathLaplacian e f t y| ≤ 4 * X :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ X fun i _ =>
      h2 i).trans_eq (by simp))
  have h4 : |∑ j, frameDivergence he j y * frameDeriv e j (f t) y| ≤ 3 * (K * X) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K * X) fun j _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (h j y) (h1 (some j)) (abs_nonneg _) hK
  refine ⟨h3.trans ?_, (abs_add_le _ _).trans ?_⟩
  · have : 0 ≤ K * X := by positivity
    linarith
  · linarith

variable (he) in
include he in
omit [CompactSpace Y] in
/-- The derivatives of a field. -/
theorem exists_derivSize_mul_le (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v t y, IsFieldAt e D l v t y →
    derivSize e 2 (fun t y i => l t y * v t y i) t y ≤ C := by
  refine ⟨(2 ^ (2 + 1) - 1) * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Fin 3 → ℝ)‖ * (D * D), ?_,
    fun l v t y h => ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (ContinuousLinearMap.opNorm_nonneg _))
      (mul_self_nonneg D)
  · have h1 := (derivSize_mono (e := e) (Nat.le_succ 2) l t y).trans h.derivSize_length_le
    have h2 := (derivSize_mono (e := e) (Nat.le_succ 2) v t y).trans h.derivSize_direction_le
    refine (derivSize_bilin_le he (ContinuousLinearMap.lsmul ℝ ℝ) 2 h.smooth_length
      h.smooth_direction t y).trans (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
        (derivSize_nonneg _ _ _ _) ((derivSize_nonneg _ _ _ _).trans h1)) ?_)
    exact mul_nonneg (by norm_num) (ContinuousLinearMap.opNorm_nonneg _)

variable [T2Space Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The Laplacian of the excess.** -/
theorem exists_le_metricLaplacian_excess (D : ℝ) : ∃ K, 0 ≤ K ∧ ∀ l v r z t y, 1 ≤ r →
    IsFieldAt e D l v t y → IsPathAt he u l v r z t y →
      r * ‖(z t).2 y‖ ^ 2 * excess he u l r z t y -
          K * (|excess he u l r z t y| + r * (1 + ‖(z t).2 y‖ ^ 2)) ≤
        metricLaplacian he (excess he u l r z) t y := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_le_metricLaplacian_antiSelfDual (he := he) (u := u) hdir hn
  obtain ⟨K₂, hK₂, h₂⟩ := exists_abs_metricLaplacian_norm_sq_sub_le (he := he) (u := u) hdir hn
  obtain ⟨K₃, hK₃, h₃⟩ := exists_abs_metricLaplacian_le he
  obtain ⟨W, hW, hlv⟩ := exists_derivSize_mul_le he D
  refine ⟨1 + K₁ * (1 + W) + K₁ * |D| + K₃ * |D| + K₂, by positivity,
    fun l v r z t y hr hf hz => ?_⟩
  have hr0 : 0 < r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hX : IsSmoothFunctionFamily fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y) :=
    (isSmoothFunctionFamily_antiSelfDual hdir ha).clm_comp imQCLM
  have hN := isSmoothFunctionFamily_smoothNorm hX
  have hφ2 := isSmoothFunctionFamily_norm_sq hφ
  have hd : IsSmoothFunctionFamily (defect l z) := hf.smooth_length.sub hφ2
  have hrd : IsSmoothFunctionFamily fun t y => r * defect l z t y := hd.const_smul r
  have h4 := h₁ l v r z t y hr0.le hf.smooth_length hf.smooth_direction hz
  have h5 := (abs_le.1 (h₂ l v r z t y hz hf.eventually_dotProduct_self.self_of_nhds)).1
  have h6 := (abs_le.1 (h₃ l t y).2).2
  have h0 : defect l z = fun t y => l t y - ‖(z t).2 y‖ ^ 2 := rfl
  have h7 := metricLaplacian_sub he hN hrd t y
  rw [metricLaplacian_const_mul he hd, h0, metricLaplacian_sub he hf.smooth_length hφ2] at h7
  have h8 := hlv l v t y hf
  have h9 := (derivSize_mono (e := e) (Nat.le_succ 2) l t y).trans hf.derivSize_length_le
  have hN0 := smoothNorm_pos (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y
  have hN2 := smoothNorm_sq (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y
  have hW0 := derivSize_nonneg (e := e) 2 (fun t y i => l t y * v t y i) t y
  have hE : excess he u l r z t y = smoothNorm (fun t y => imQ (antiSelfDual he u
    (fun t => (z t).1) t y)) t y - r * (l t y - ‖(z t).2 y‖ ^ 2) := rfl
  set N := smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y
  set W' := derivSize e 2 (fun t y i => l t y * v t y i) t y
  have h10 := le_laplacian_of_mul hK₁ hr0.le hN0 hN2 (sq_nonneg ‖(z t).2 y‖) (sq_nonneg _) hW0 h4
  have h11 : metricLaplacian he (excess he u l r z) t y = _ := h7
  have h12 : l t y ≤ |D| := (le_abs_self _).trans
    ((norm_le_derivSize 2 l t y).trans (h9.trans (le_abs_self D)))
  have h13 : 0 ≤ l t y := by
    have h14 : 0 ≤ D := (derivSize_nonneg _ _ _ _).trans h9
    by_contra! h15
    linarith [hf.one_le, mul_nonpos_of_nonneg_of_nonpos h14 h15.le]
  have hP := sq_nonneg ‖(z t).2 y‖
  rw [h11, hE]
  simp only [defect] at h5
  set P := ‖(z t).2 y‖ ^ 2
  set E := N - r * (l t y - P)
  have h14 := mul_le_mul_of_nonneg_left h5 hr0.le
  have h15 := mul_le_mul_of_nonneg_left (h6.trans
    (mul_le_mul_of_nonneg_left (h9.trans (le_abs_self D)) hK₃)) hr0.le
  have h16 : K₁ * N ≤ K₁ * (|E| + r * |D|) := by
    refine mul_le_mul_of_nonneg_left ?_ hK₁
    have h17 := mul_le_mul_of_nonneg_left (show l t y - P ≤ |D| by linarith) hr0.le
    linarith [le_abs_self E]
  have h17 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hr0.le hK₁)
  have h18 : 0 ≤ r * (r * l t y * ‖betaField he u v z t y‖ ^ 2) := by positivity
  have h19 : 0 ≤ (K₁ * W + K₁ * |D| + K₃ * |D|) * (r * P) := by positivity
  have h20 : 0 ≤ (1 + K₁ + K₂) * r := by positivity
  have h21 : 0 ≤ (1 + K₁ * W + K₁ * |D| + K₃ * |D| + K₂) * |E| := by positivity
  linarith

end SeibergWitten.MovingPath
