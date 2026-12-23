/-
The Laplacian of the spinor of a solution for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Metric
import Canon.Lemmas.SeibergWitten.MovingPath.UnitPath

/-!
# The Laplacian of the spinor

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time. The Laplacian of the spinor is `r (|φ|² φ + l v φ n) / 2` up to the curvature of
the metric. So that of `|φ|²` is `2 |∇ φ|² - r |φ|² (l - |φ|²) + 2 r l |β|²` up to a multiple of
`|φ|²`.

## Main results

* `SeibergWitten.MovingPath.covariantLaplacian_eq`: the Laplacian of the spinor.
* `SeibergWitten.MovingPath.exists_abs_metricLaplacian_norm_sq_sub_le`: that of its length.
-/

open Filter Manifold Quaternion FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}

theorem IsPathAt.eventually (h : IsPathAt he u l v r z t y) :
    ∀ᶠ p in 𝓝 (t, y), IsPathAt he u l v r z p.1 p.2 :=
  (h.deriv_form.eventually_nhds.and h.deriv_spinor.eventually_nhds).mono fun _ hp =>
    ⟨h.smooth, hp.1, hp.2⟩

/-- The Dirac equation of a solution. -/
theorem IsPathAt.covariantPath_none (h : IsPathAt he u l v r z t y) :
    covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t y =
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t y := by
  rw [LargeField.covariantPath_none, h.deriv_spinor.self_of_nhds, dirac_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [covariantPath_some]; rfl

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The Laplacian of the spinor of a solution.** -/
theorem covariantLaplacian_eq (h : IsPathAt he u l v r z t y) :
    covariantLaplacian he u (fun t => (z t).1) (fun t => (z t).2) t y =
      (r / 2) • (‖(z t).2 y‖ ^ 2 • (z t).2 y +
        l t y • (imQ (v t y) * (z t).2 y * imQ (direction he u y))) +
        laplacianRemainder he u 0 (fun t => (z t).1) (fun t => (z t).2) t y := by
  set a : ℝ → Y → Fin 3 → ℝ := fun t => (z t).1
  set φ : ℝ → Y → ℍ[ℝ] := fun t => (z t).2
  have ha : IsSmoothFunctionFamily a := h.smooth.1
  have hφ : IsSmoothFunctionFamily φ := h.smooth.2
  have hd (j : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath hdir ha j hφ
  have hε (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun _ : Y => imQ (Pi.single j 1) :=
    contMDiff_const
  have hεd (j k : Fin 3) : IsSmoothFunctionFamily
      fun t y => imQ (Pi.single j 1) * covariantPath he u a (some k) φ t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (LargeField.isSmoothFunctionFamily_const (hε j)) (hd (some k))
  have h1 : ∀ᶠ p in 𝓝 (t, y), covariantPath he u a none φ p.1 p.2 =
      ∑ j : Fin 3, imQ (Pi.single j 1) * covariantPath he u a (some j) φ p.1 p.2 :=
    h.eventually.mono fun p hp => hp.covariantPath_none
  have h3 (k : Option (Fin 3)) : covariantPath he u a k (covariantPath he u a none φ) t y =
      ∑ j : Fin 3, (unitDeriv he k (fun _ => imQ (Pi.single j 1)) y *
        covariantPath he u a (some j) φ t y + imQ (Pi.single j 1) *
          covariantPath he u a k (covariantPath he u a (some j) φ) t y) := by
    rw [covariantPath_congr (g := fun t y => ∑ j : Fin 3, imQ (Pi.single j 1) *
      covariantPath he u a (some j) φ t y) h1, covariantPath_sum _ _ fun j => hεd j j]
    exact Finset.sum_congr rfl fun j _ => by rw [covariantPath_mul_left k (hε j) (hd (some j))]
  have h4 := sum_units_mul_add_trace
    fun i j => covariantPath he u a (some i) (covariantPath he u a (some j) φ) t y
  have h5 : (∑ i : Fin 3, ∑ j : Fin 3, imQ (Pi.single i 1) * (imQ (Pi.single j 1) *
      covariantPath he u a (some i) (covariantPath he u a (some j) φ) t y)) +
        ∑ i, covariantPath he u a (some i) (covariantPath he u a (some i) φ) t y =
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        ((∑ m, structureFunction he (k + 1) (k + 2) m y • covariantPath he u a (some m) φ t y) +
        leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k * φ t y -
        (MonopoleFloer.starCurvature he u (a t) y k / 2) • (φ t y * imQ (direction he u y))) := by
    rw [h4]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [covariantPath_sub_comm hdir hn ha k hφ]
    congr 1
    abel
  have h8 : ∑ k, imQ (Pi.single k 1) * (((deriv (fun s => a s y k) t +
      MonopoleFloer.starCurvature he u (a t) y k) / 2) • (φ t y * imQ (direction he u y))) =
        -((r / 2) • (‖φ t y‖ ^ 2 • φ t y +
          l t y • (imQ (v t y) * φ t y * imQ (direction he u y)))) := by
    have h7 (k : Fin 3) : deriv (fun s => a s y k) t + MonopoleFloer.starCurvature he u (a t) y k =
        r * (spinorVector (direction he u y) (φ t y) k - l t y * v t y k) := by
      rw [h.deriv_form.self_of_nhds]
      ring
    have h9 : ‖φ t y‖ ^ 2 • φ t y =
        -(imQ (spinorVector (direction he u y) (φ t y)) * φ t y * imQ (direction he u y)) := by
      rw [imQ_spinorVector_mul (hn y), neg_neg]
    simp only [h7]
    rw [h9, ← sum_smul_units (spinorVector (direction he u y) (φ t y)), ← sum_smul_units (v t y)]
    simp only [Fin.sum_univ_three, mul_smul_comm, smul_mul_assoc, add_mul, mul_assoc]
    module
  have h2 : covariantPath he u a none (covariantPath he u a none φ) t y =
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        covariantPath he u a none (covariantPath he u a (some k) φ) t y :=
    (h3 none).trans (Finset.sum_congr rfl fun k _ => by simp [unitDeriv])
  have h9 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
  rw [covariantLaplacian, Fintype.sum_option, h2]
  simp only [covariantPath_sub_comm_time ha _ hφ, h3]
  simp only [add_div, add_smul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    at h8 h5 ⊢
  simp only [laplacianRemainder, mul_add, Finset.sum_add_distrib, Pi.zero_apply, h9, zero_mul,
    smul_zero, add_zero]
  simp only [Finset.mul_sum] at h8 h5 ⊢
  linear_combination (norm := module) h5 - h8

/-- The scalar product of a spinor with its reflection. -/
theorem inner_imQ_mul_mul_imQ {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    ⟪φ, imQ v * φ * imQ n⟫ = 2 * ‖betaPart v n φ‖ ^ 2 - ‖φ‖ ^ 2 := by
  have h1 := inner_mul_imQ n φ (imQ v * φ)
  have h2 := (sum_spinorVector_mul_eq n v φ).symm.trans (sum_spinorVector_mul n v φ)
  rw [real_inner_comm] at h2
  linarith [norm_sq_eq (φ := φ) hv hn]

include hdir hn in
/-- **The Laplacian of the square of the length of the spinor.** -/
theorem exists_abs_metricLaplacian_norm_sq_sub_le [CompactSpace Y] : ∃ C, 0 ≤ C ∧ ∀ l v r z t y,
    IsPathAt he u l v r z t y → v t y ⬝ᵥ v t y = 1 →
    |metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) t y -
      (2 * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 -
        r * ‖(z t).2 y‖ ^ 2 * defect l z t y + 2 * r * l t y * ‖betaField he u v z t y‖ ^ 2)| ≤
      C * ‖(z t).2 y‖ ^ 2 := by
  obtain ⟨K, hK, hL⟩ := exists_norm_le_of_continuous
    fun k => (contMDiff_leftCurvature (he := he) k).continuous
  refine ⟨6 * K, by positivity, fun l v r z t y hz hv => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have h1 := covariantLaplacian_eq hdir hn hz
  have h2 := inner_imQ_mul_mul_imQ hv (hn y) ((z t).2 y)
  have h3 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
  rw [laplacianRemainder_eq, Pi.zero_apply, h3, zero_mul, zero_mul, smul_zero, add_zero] at h1
  rw [metricLaplacian_norm_sq (a := fun t => (z t).1) hdir hn ha hφ, h1, betaField, defect]
  set φ := (z t).2 y
  set S := ∑ j, frameDivergence he j y •
    covariantPath he u (fun t => (z t).1) (some j) (fun t => (z t).2) t y
  set Z := ∑ k : Fin 3, imQ (Pi.single k 1) * (leftCurvature
    (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k * φ)
  have h4 : ‖Z‖ ≤ 3 * (K * ‖φ‖) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K * ‖φ‖) fun k _ => ?_).trans_eq (by simp))
    rw [norm_mul, norm_imQ (by simp), one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hL k y) (norm_nonneg _)
  have h5 := (abs_real_inner_le_norm φ Z).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg φ))
  rw [add_assoc, neg_add_cancel_comm, inner_add_right, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h2]
  rw [abs_le] at h5 ⊢
  constructor <;> linarith

end SeibergWitten.MovingPath
