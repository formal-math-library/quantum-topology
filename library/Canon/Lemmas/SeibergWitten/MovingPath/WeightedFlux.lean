/-
The flux of the curvature of a connection, weighted with a spinor.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual

/-!
# The flux of the curvature, weighted with a spinor

The product of the curvature of a connection and the square of the length of a spinor `φ` is the
exterior derivative of the one-form `⟪∇ φ i, φ⟫`, up to products of derivatives of `φ` and a bounded
multiple of `|φ|²`. So its flux through a small one-form with bounded derivatives is small against
the integral of `|∇ φ|²`, up to a multiple of the integral of `|φ|²`.

## Main result

* `SeibergWitten.MovingPath.exists_abs_integral_norm_sq_mul_starCurvature_le`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- The curvature times the square of the length of a spinor, at one time. -/
theorem frameCurl_phaseDeriv {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) (k : Fin 3) (t : ℝ) (y : Y) :
    frameCurl he (fun i y => phaseDeriv he u a f (some i) t y) k y =
      MonopoleFloer.starCurvature he u (a t) y k / 2 * ‖f t y‖ ^ 2 +
        2 * ⟪covariantPath he u a (some (k + 2)) f t y * imQ (direction he u y),
          covariantPath he u a (some (k + 1)) f t y⟫ +
        ⟪leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k * f t y * imQ (direction he u y),
            f t y⟫ := by
  have h1 := phaseDeriv_system (he := he) (u := u) hdir hn
    (LargeField.isSmoothFunctionFamily_const (ha.contMDiff t))
    (LargeField.isSmoothFunctionFamily_const (hf.contMDiff t)) k t y
  have h2 (s : ℝ) (y : Y) : covariantPath he u (fun _ => a t) none (fun _ => f t) s y = 0 := by
    rw [covariantPath_none, deriv_const]
  have h3 : phaseDeriv he u (fun _ => a t) (fun _ => f t) none t = fun _ => 0 := by
    funext y
    rw [phaseDeriv, h2, zero_mul, inner_zero_left]
  have h4 (i : Fin 3) (s : ℝ) (y : Y) : phaseDeriv he u (fun _ => a t) (fun _ => f t) (some i) s y =
      phaseDeriv he u a f (some i) t y := rfl
  rw [h3, h2] at h1
  simp only [h4, deriv_const, frameDeriv_fun_const, inner_zero_right] at h1
  change _ = (0 - MonopoleFloer.starCurvature he u (a t) y k) / 2 * ‖f t y‖ ^ 2 +
    2 * (0 - ⟪covariantPath he u a (some (k + 2)) f t y * imQ (direction he u y),
      covariantPath he u a (some (k + 1)) f t y⟫) - _ at h1
  linarith

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn in
/-- **The flux of the curvature, weighted with the spinor.** -/
theorem exists_abs_integral_norm_sq_mul_starCurvature_le : ∃ C, 0 ≤ C ∧
    ∀ (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (Z : Y → Fin 3 → ℝ) (δ K : ℝ),
      IsSmoothFunctionFamily a → IsSmoothFunctionFamily f →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ Z → 0 < δ →
      (∀ y, ‖Z y‖ ≤ δ ∧ ∀ i k, |frameDeriv e i (fun y => Z y k) y| ≤ K) →
      |∫ y, ‖f t y‖ ^ 2 * (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y) ∂frameVolume e| ≤
        C * (δ * ∫ y, gradientNorm he u a f t y ^ 2 ∂frameVolume e +
          (δ + K ^ 2 / δ) * ∫ y, ‖f t y‖ ^ 2 ∂frameVolume e) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_of_isCompact (isCompact_singleton (x := (0 : ℝ)))
    (f := fun (i : Fin 3 × Fin 3 × Fin 3) _ => structureFunction he i.1 i.2.1 i.2.2)
    fun i => LargeField.isSmoothFunctionFamily_const (contMDiff_structureFunction he _ _ _)
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_of_isCompact (isCompact_singleton (x := (0 : ℝ)))
    fun k => LargeField.isSmoothFunctionFamily_const (contMDiff_leftCurvature (he := he) k)
  refine ⟨18 + 9 * S + 6 * L, by positivity, fun a f t Z δ K ha hf hZ hδ h => ?_⟩
  set j : Y → Fin 3 → ℝ := fun y i => phaseDeriv he u a f (some i) t y
  have hj : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ j := contMDiff_pi_space.2 fun i =>
    (isSmoothFunctionFamily_phaseDeriv hdir ha hf (some i)).contMDiff t
  have hsum {v w : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
      (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) : Continuous fun y => ∑ k, v y k * w y k :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hv.continuous).mul
      ((continuous_apply k).comp hw.continuous)
  have hint {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP := hint (hsum hZ (FrameHodge.contMDiff_frameCurl_pi he hj))
  have hQ := hint (hsum hj (FrameHodge.contMDiff_frameCurl_pi he hZ))
  have hφ : Integrable (fun y => ‖f t y‖ ^ 2) (frameVolume e) :=
    hint ((hf.contMDiff t).continuous.norm.pow 2)
  have hW : Integrable (fun y => ‖f t y‖ ^ 2 * (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y))
      (frameVolume e) := hint (((hf.contMDiff t).continuous.norm.pow 2).mul (hsum hZ
    (contMDiff_pi_space.2 fun k =>
      (isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).contMDiff t)))
  have hG := hint ((isSmoothFunctionFamily_gradientNorm_sq (he := he) (u := u) hdir ha
    hf).contMDiff t).continuous
  have h1 : ∫ y, ‖f t y‖ ^ 2 * (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y) ∂frameVolume e =
      ∫ y, (‖f t y‖ ^ 2 * (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y) -
        2 * ∑ k, Z y k * frameCurl he (fun i y => j y i) k y +
          2 * ∑ k, j y k * frameCurl he (fun i y => Z y i) k y) ∂frameVolume e := by
    refine Eq.trans ?_ (integral_add (hW.sub (hP.const_mul 2)) (hQ.const_mul 2)).symm
    rw [integral_sub' hW (hP.const_mul 2), integral_const_mul, integral_const_mul,
      FrameHodge.integral_sum_mul_frameCurl_comm he hZ hj]
    ring
  have h2 : Integrable (fun y => (18 + 9 * S + 6 * L) * (δ * gradientNorm he u a f t y ^ 2 +
      (δ + K ^ 2 / δ) * ‖f t y‖ ^ 2)) (frameVolume e) :=
    ((hG.const_mul _).add (hφ.const_mul _)).const_mul _
  rw [h1, ← integral_const_mul, ← integral_const_mul, ← integral_add (hG.const_mul _)
    (hφ.const_mul _), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le h2 (.of_forall fun y => ?_)
  have hX (i : Fin 3) := norm_covariantPath_le (he := he) (u := u) (a := a) (f := f) (some i) t y
  have hG0 := gradientNorm_nonneg (he := he) (u := u) (a := a) (f := f) t y
  set G := gradientNorm he u a f t y
  set φ := f t y
  have hN (q : ℍ[ℝ]) : ‖q * imQ (direction he u y)‖ = ‖q‖ := by
    rw [norm_mul, norm_imQ (hn y), mul_one]
  have hZk (k : Fin 3) : |Z y k| ≤ δ := (norm_le_pi_norm (Z y) k).trans (h y).1
  have hjk (k : Fin 3) : |j y k| ≤ G * ‖φ‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hN _).trans_le (hX k)) (norm_nonneg φ))
  have hcZ (k : Fin 3) : |frameCurl he (fun i y => Z y i) k y| ≤ 2 * K + 3 * (S * δ) := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · linarith [(h y).2 (k + 1) (k + 2), (h y).2 (k + 2) (k + 1)]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => (abs_mul _
        _).trans_le (mul_le_mul (hS (k + 1, k + 2, l) 0 rfl y) (hZk l) (abs_nonneg _)
          hS0)).trans_eq (by simp))
  have h3 (k : Fin 3) : |‖φ‖ ^ 2 * (Z y k * MonopoleFloer.starCurvature he u (a t) y k) -
      2 * (Z y k * frameCurl he (fun i y => j y i) k y) +
        2 * (j y k * frameCurl he (fun i y => Z y i) k y)| ≤
      δ * (4 * G ^ 2 + 2 * (L * ‖φ‖ ^ 2)) + 2 * (G * ‖φ‖ * (2 * K + 3 * (S * δ))) := by
    have h4 : |⟪covariantPath he u a (some (k + 2)) f t y * imQ (direction he u y),
        covariantPath he u a (some (k + 1)) f t y⟫| ≤ G ^ 2 := by
      rw [sq]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hN _).trans_le (hX _)) (hX _)
        (norm_nonneg _) hG0)
    have h5 : |⟪leftCurvature (fun i j m => structureFunction he i j m y)
        (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k * φ *
          imQ (direction he u y), φ⟫| ≤ L * ‖φ‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hN, norm_mul, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hL k 0 rfl y) (sq_nonneg _)
    rw [frameCurl_phaseDeriv hdir hn ha hf]
    set p := ⟪covariantPath he u a (some (k + 2)) f t y * imQ (direction he u y),
      covariantPath he u a (some (k + 1)) f t y⟫
    set q := ⟪leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k * φ * imQ (direction he u y), φ⟫
    have h6 : |Z y k * (4 * p + 2 * q)| ≤ δ * (4 * G ^ 2 + 2 * (L * ‖φ‖ ^ 2)) := by
      rw [abs_mul]
      refine mul_le_mul (hZk k) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hδ.le
      rw [abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h7 : |2 * (j y k * frameCurl he (fun i y => Z y i) k y)| ≤
        2 * (G * ‖φ‖ * (2 * K + 3 * (S * δ))) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hjk k) (hcZ k) (abs_nonneg _) (by positivity))
        zero_le_two
    refine Eq.trans_le ?_ ((abs_sub _ _).trans (add_le_add h7 h6) |>.trans_eq (add_comm _ _))
    congr 1
    ring
  rw [Real.norm_eq_abs, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h3 k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : 2 * (K * (G * ‖φ‖)) ≤ δ * G ^ 2 + K ^ 2 / δ * ‖φ‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hδ
    have h5 : δ * (K ^ 2 / δ) = K ^ 2 := mul_div_cancel₀ _ hδ.ne'
    have h6 := sq_nonneg (δ * G - K * ‖φ‖)
    linear_combination h6 - ‖φ‖ ^ 2 * h5
  have h5 : 0 ≤ K ^ 2 / δ * ‖φ‖ ^ 2 := by positivity
  have h6 : S * δ * (2 * (G * ‖φ‖)) ≤ S * δ * (G ^ 2 + ‖φ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (G - ‖φ‖)]) (by positivity)
  have h7 : 0 ≤ L * δ * G ^ 2 := by positivity
  have h8 : 0 ≤ S * (K ^ 2 / δ * ‖φ‖ ^ 2) := by positivity
  have h9 : 0 ≤ L * (K ^ 2 / δ * ‖φ‖ ^ 2) := by positivity
  have h10 : 0 ≤ δ * ‖φ‖ ^ 2 := by positivity
  push_cast
  linarith

end SeibergWitten.MovingPath
