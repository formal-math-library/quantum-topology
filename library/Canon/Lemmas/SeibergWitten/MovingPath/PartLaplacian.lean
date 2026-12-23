/-
The Laplacian of the part of the spinor across the vacuum for a moving field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.Holomorphic

/-!
# The Laplacian of the part `β` for a moving field

Let `φ = α + β` be the spinor of a solution with the perturbation `r l v`, where the unit field `v`
and the length `l` change in time. The Laplacian of `β` is `r (|φ|² + l) β / 2` up to the
derivatives of `φ`.

## Main results

* `SeibergWitten.MovingPath.exists_covariantLaplacian_betaField`: the Laplacian of `β`.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}

variable (he) in
/-- The second derivatives of the direction of a field, as a Clifford element. -/
theorem exists_norm_unitPath_unitPath_imQ_le (D : ℝ) : ∃ Q, 0 ≤ Q ∧ ∀ l v t y,
    IsFieldAt e D l v t y → ∀ i j,
      ‖unitPath he i (unitPath he j fun t y => imQ (v t y)) t y‖ ≤ Q := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_derivSize_unitPath_le he 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_derivSize_unitPath_le he 1
  refine ⟨C₀ * (C₁ * (‖imQCLM‖ * |D|)), by positivity, fun l v t y hv i j => ?_⟩
  have h := isSmoothFunctionFamily_imQ hv.smooth_direction
  refine (h₀ _ (isSmoothFunctionFamily_unitPath h j) i t y).trans ?_
  gcongr
  refine (h₁ _ h j t y).trans ?_
  gcongr
  refine (derivSize_clm_le he imQCLM 2 hv.smooth_direction t y).trans ?_
  gcongr
  exact (derivSize_mono (by simp) v t y).trans (hv.derivSize_direction_le.trans (le_abs_self D))

variable (he u) in
/-- The terms of lower order in the Laplacian of the spinor. -/
theorem exists_norm_laplacianRemainder_le : ∃ C, 0 ≤ C ∧ ∀ (a : ℝ → Y → Fin 3 → ℝ)
    (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y),
      ‖laplacianRemainder he u 0 a f t y‖ ≤ C * (‖f t y‖ + gradientNorm he u a f t y) := by
  obtain ⟨K, hK, hL⟩ := exists_norm_le_of_continuous
    fun k => (contMDiff_leftCurvature (he := he) k).continuous
  obtain ⟨C, hC, hd⟩ := exists_norm_le_of_continuous
    fun j => (contMDiff_frameDivergence he j).continuous
  refine ⟨3 * K + 3 * C, by positivity, fun a f t y => ?_⟩
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := a) (f := f) t y
  have h1 : ‖∑ k : Fin 3, imQ (Pi.single k 1) * (leftCurvature
      (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
        (fun i j => frameDeriv e i (spinCoeff he j) y) k * f t y)‖ ≤ 3 * (K * ‖f t y‖) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K * ‖f t y‖) fun k _ => ?_).trans_eq (by simp))
    rw [norm_mul, norm_imQ (by simp), one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hL k y) (norm_nonneg _)
  have h2 : ‖∑ j, frameDivergence he j y • covariantPath he u a (some j) f t y‖ ≤
      3 * (C * gradientNorm he u a f t y) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (C * gradientNorm he u a f t y) fun j _ => ?_).trans_eq
        (by simp))
    rw [norm_smul]
    exact mul_le_mul (hd j y) (norm_covariantPath_le _ _ _) (norm_nonneg _) hC
  have h3 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
  rw [laplacianRemainder_eq, Pi.zero_apply, h3, zero_mul, zero_mul, smul_zero, add_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have h4 : 0 ≤ K * gradientNorm he u a f t y := by positivity
  have h5 : 0 ≤ C * ‖f t y‖ := by positivity
  linarith

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

omit [CompactSpace Y] in
include hdir hn in
/-- **The Laplacian of the part `β`**: here `R` is the term of lower order for the spinor. -/
theorem covariantLaplacian_betaField_eq (hv : IsSmoothFunctionFamily v)
    (hv1 : v t y ⬝ᵥ v t y = 1) (hz : IsPathAt he u l v r z t y) :
    covariantLaplacian he u (fun t => (z t).1) (betaField he u v z) t y =
      (r / 2 * (‖(z t).2 y‖ ^ 2 + l t y)) • betaField he u v z t y +
      (1 / 2 : ℝ) • (laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y +
        imQ (v t y) * laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y *
          imQ (direction he u y) +
        ∑ i, (unitPath he i (unitPath he i fun t y => imQ (v t y)) t y * (z t).2 y +
          (2 : ℝ) • (unitPath he i (fun t y => imQ (v t y)) t y *
            covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y)) *
              imQ (direction he u y)) := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hV := isSmoothFunctionFamily_imQ hv
  have hm : IsSmoothFunctionFamily fun t y => imQ (v t y) * (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hV hφ)
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have h1 : betaField he u v z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
      (1 / 2 : ℝ) • (imQ (v t y) * (z t).2 y * imQ (direction he u y)) := by
    funext t y
    rw [betaField, betaPart, smul_add]
  have h2 := imQ_mul_self_of_dotProduct_self hv1
  have h3 := imQ_mul_self_of_dotProduct_self (hn y)
  have h4 : imQ (v t y) * (imQ (v t y) * (z t).2 y * imQ (direction he u y)) *
      imQ (direction he u y) = (z t).2 y := by
    calc _ = imQ (v t y) * imQ (v t y) * (z t).2 y * (imQ (direction he u y) *
          imQ (direction he u y)) := by noncomm_ring
      _ = _ := by
        rw [h2, h3]
        simp
  rw [congrFun (congrFun h1 t) y, h1, covariantLaplacian_smul_add_smul hdir ha hφ hm,
    covariantLaplacian_mul_mul hdir hn ha hV hφ, covariantLaplacian_eq hdir hn hz]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h4]
  module

include hdir hn in
/-- **The Laplacian of the part `β`**, up to the derivatives of the spinor. -/
theorem exists_covariantLaplacian_betaField (D : ℝ) : ∃ K, 0 ≤ K ∧ ∀ l v r z t y,
    IsFieldAt e D l v t y → IsPathAt he u l v r z t y →
      ‖covariantLaplacian he u (fun t => (z t).1) (betaField he u v z) t y -
        (r / 2 * (‖(z t).2 y‖ ^ 2 + l t y)) • betaField he u v z t y‖ ≤
          K * (‖(z t).2 y‖ + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) := by
  obtain ⟨Q, hQ, h₁⟩ := exists_norm_unitPath_imQ_le he D
  obtain ⟨P, hP, h₂⟩ := exists_norm_unitPath_unitPath_imQ_le he D
  obtain ⟨C, hC, h₃⟩ := exists_norm_laplacianRemainder_le he u
  refine ⟨C + 2 * P + 4 * Q, by positivity, fun l v r z t y hv hz => ?_⟩
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  have hN := norm_imQ (hn y)
  have h4 := h₃ (fun t => (z t).1) (fun t => (z t).2) t y
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have hφ := norm_nonneg ((z t).2 y)
  rw [covariantLaplacian_betaField_eq hdir hn hv.smooth_direction hv1 hz, add_sub_cancel_left]
  set R := laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  have h5 : ‖imQ (v t y) * R * imQ (direction he u y)‖ = ‖R‖ := by
    rw [norm_mul, norm_mul, hN, norm_imQ hv1, one_mul, mul_one]
  have h6 : ‖∑ i, (unitPath he i (unitPath he i fun t y => imQ (v t y)) t y * (z t).2 y +
      (2 : ℝ) • (unitPath he i (fun t y => imQ (v t y)) t y *
        covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y)) *
          imQ (direction he u y)‖ ≤ 4 * (P * ‖(z t).2 y‖ + 2 * (Q * G)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (P * ‖(z t).2 y‖ + 2 * (Q * G)) fun i _ => ?_).trans_eq (by simp [mul_add]))
    rw [norm_mul, hN, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h₂ l v t y hv i i) hφ
    · rw [norm_smul, Real.norm_two, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h₁ l v t y hv i) (norm_covariantPath_le _ _ _)
        (norm_nonneg _) hQ) zero_le_two
  rw [norm_smul, Real.norm_of_nonneg one_half_pos.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h6))
    one_half_pos.le).trans ?_
  rw [h5]
  have h7 : 0 ≤ P * G := by positivity
  have h8 : 0 ≤ Q * ‖(z t).2 y‖ := by positivity
  linarith

end SeibergWitten.MovingPath
