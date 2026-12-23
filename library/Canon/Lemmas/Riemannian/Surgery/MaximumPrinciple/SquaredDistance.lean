/-
Second order comparison with the squared distance at a maximum.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Geodesic.LaplacianComparison
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# The Laplacian where the squared distance supports a function

* `Riemannian.Coord.exists_orthonormal_lap_eq`: the Laplacian is the sum over an orthonormal
  frame of the covariant second derivatives.
* `Riemannian.Global.lap_le_of_quadratic_supports`: quadratic upper supports along the second
  order curves of orthonormal vectors bound the Laplacian.
* `Riemannian.exists_sq_dist_supports`: for `Ric ≥ 0` those of the squared distance add up to at
  most `n`.
* `Riemannian.Global.lap_le_of_isLocalMax_sub_sq_dist`: at a maximum of `v - c d(p, ·)²` one has
  `Δv ≤ 2 n c`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ}

/-- The Laplacian is the sum over an orthonormal frame of the covariant second derivatives. -/
theorem Coord.exists_orthonormal_lap_eq {G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} (hG : IsMetricOn G U) {y : Space n} (hy : y ∈ U) :
    ∃ f : Fin n → Space n, (∀ i j, G y (f i) (f j) = if i = j then 1 else 0) ∧
      ∀ φ : Space n → ℝ, ContDiffAt ℝ 2 φ y → Coord.lap G φ y = ∑ p,
        (fderiv ℝ (fderiv ℝ φ) y (f p) (f p) - fderiv ℝ φ y (christoffel G y (f p) (f p))) := by
  classical
  obtain ⟨F, E, hF, hgram, hFE⟩ := Coord.exists_frame hG hy
  have hFE' : ∀ p q, ∑ i, E p i * F i q = if p = q then 1 else 0 := fun p q => by
    have h : F * E = 1 := Matrix.ext fun i j => by
      rw [Matrix.mul_apply, hFE i j, Matrix.one_apply]
    rw [← Matrix.mul_apply, mul_eq_one_comm.1 h, Matrix.one_apply]
  refine ⟨fun p => ∑ i, F i p • Coord.vec i, fun p q => ?_, fun φ hφ => ?_⟩
  · calc G y (∑ i, F i p • Coord.vec i) (∑ j, F j q • Coord.vec j)
        = ∑ i, ∑ j, F i p * F j q * Coord.gram G y i j := by
          simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Coord.gram, Matrix.of_apply]
          ring
      _ = ∑ r, (∑ i, E r i * F i p) * ∑ j, E r j * F j q := by
          simp only [hgram, Finset.mul_sum]
          rw [Finset.sum_comm_cycle]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = if p = q then 1 else 0 := by simp [hFE', eq_comm]
  set B : Space n →L[ℝ] Space n →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ φ) y -
    (ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ (fderiv ℝ φ y)).comp (christoffelCLM G y)
    with hB
  have hBapp : ∀ u w, B u w =
      fderiv ℝ (fderiv ℝ φ) y u w - fderiv ℝ φ y (christoffel G y u w) := fun u w => by
    simp [hB, christoffelCLM_apply]
  have hhess : ∀ i j, Coord.hess G φ i j y = B (Coord.vec i) (Coord.vec j) := fun i j => by
    rw [Coord.hess_eq hφ, hBapp]
  simp only [Coord.lap, hhess]
  rw [Coord.sum_frame_bilin hF B]
  simp only [hBapp]

variable {M : Type*}

section Supports

variable [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))

/-- Quadratic upper supports along second order curves in the directions of every orthonormal
family bound the Laplacian by twice the sum of their coefficients. -/
theorem Global.lap_le_of_quadratic_supports {v : M → ℝ} {z : M}
    (hv : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 v z) {B : ℝ}
    (h : ∀ f : Fin n → Space n, (∀ i j, g.inner z (f i) (f j) = if i = j then 1 else 0) →
      ∃ S Q : Fin n → ℝ, ∑ i, Q i ≤ B ∧ ∀ i, ∀ η > 0, ∀ᶠ x in 𝓝 (0 : ℝ),
        v ((chartAt (Space n) z).symm (variationPoint
          (chartMetric g.inner (chartAt (Space n) z)) (chartAt (Space n) z z) (x • f i))) ≤
          v z + S i * x + (Q i + η) * x ^ 2) :
    Global.lap g v z ≤ 2 * B := by
  set e := chartAt (Space n) z
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  have hz : z ∈ e.source := mem_chart_source _ z
  set G := chartMetric g.inner e
  have hG := isMetricOn_chartMetric g he
  have hy : e z ∈ e.target := e.map_source hz
  obtain ⟨f, hf, hlap⟩ := Coord.exists_orthonormal_lap_eq hG hy
  have hGz : G (e z) = g.inner z := LocalModels.chartMetric_chartAt g.inner z
  obtain ⟨S, Q, hQ, hsup⟩ := h f fun i j => by rw [← hGz]; exact hf i j
  set φ : Space n → ℝ := v ∘ e.symm
  have hφ : ContDiffAt ℝ 2 φ (e z) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) 2 e.symm (e z) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (n := ∞) z)).contMDiffAt
        (e.open_target.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
    exact hv.comp_of_eq h2 (e.left_inv hz)
  rw [Global.lap_eq g he hz hv, hlap φ hφ]
  refine le_trans (Finset.sum_le_sum (g := fun i => 2 * Q i) fun i _ => ?_) (by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hQ two_pos.le)
  -- the second derivative along the curve
  set a := christoffel G (e z) (f i) (f i) with ha
  set c : ℝ → Space n := fun x => e z + x • f i - (x ^ 2 / 2) • a with hc
  have hcd : ∀ x, HasDerivAt c (f i - x • a) x := fun x =>
    ((((hasDerivAt_id x).smul_const (f i)).const_add (e z)).fun_sub
      (((hasDerivAt_pow 2 x).div_const 2).smul_const a)).congr_deriv (by simp)
  have hc0 : c 0 = e z := by simp [hc]
  have hvar : ∀ x : ℝ, variationPoint G (e z) (x • f i) = c x := fun x => by
    rw [variationPoint_smul, hc, ha]
    module
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (φ ∘ c) (fderiv ℝ φ (c x) (f i - x • a)) x := by
    have hev : ∀ᶠ w in 𝓝 (e z), DifferentiableAt ℝ φ w :=
      (hφ.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
    have ht : Tendsto c (𝓝 0) (𝓝 (e z)) := hc0 ▸ (hcd 0).continuousAt.tendsto
    exact (ht.eventually hev).mono fun x hx => hx.hasFDerivAt.comp_hasDerivAt x (hcd x)
  have h2 : HasDerivAt (fun x => fderiv ℝ φ (c x) (f i - x • a))
      (fderiv ℝ (fderiv ℝ φ) (e z) (f i) (f i) - fderiv ℝ φ (e z) a) 0 := by
    have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (e z)) (c 0) := by
      rw [hc0]
      exact ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    refine ((hd.comp_hasDerivAt 0 (hcd 0)).clm_apply
      (((hasDerivAt_id (0 : ℝ)).smul_const a).const_sub (f i))).congr_deriv ?_
    simp [hc0, sub_eq_add_neg]
  -- the quadratic test
  by_contra! hlt
  set q := fderiv ℝ (fderiv ℝ φ) (e z) (f i) (f i) - fderiv ℝ φ (e z) a
  set η := (q - 2 * Q i) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set p : ℝ → ℝ := fun x => v z + S i * x + (Q i + η) * x ^ 2 - φ (c x) with hp
  have hmin : IsLocalMin p 0 := by
    have hp0 : p 0 = 0 := by simp [hp, hc0, φ, e.left_inv hz]
    filter_upwards [hsup i η hη0] with x hx
    rw [hvar] at hx
    simp only [hp0]
    exact sub_nonneg.2 hx
  have hp1 : ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt p (S i + 2 * (Q i + η) * x - fderiv ℝ φ (c x) (f i - x • a)) x :=
    h1.mono fun x hx =>
      ((((hasDerivAt_id x).const_mul (S i)).const_add (v z)).fun_add
        ((hasDerivAt_pow 2 x).const_mul (Q i + η))).fun_sub hx |>.congr_deriv (by simp; ring)
  have hp2 : HasDerivAt (deriv p) (2 * (Q i + η) - q) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hp1.mono fun x hx => hx.deriv)
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (Q i + η))).const_add (S i)).fun_sub h2
      |>.congr_deriv (by simp)
  have hcp : ContinuousAt p 0 := (hp1.self_of_nhds).continuousAt
  have hneg : deriv (deriv p) 0 < 0 := by
    rw [hp2.deriv, hη]
    linarith
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hcp
  have hconst : p =ᶠ[𝓝 0] fun _ => p 0 := (hmax.and hmin).mono fun x hx => le_antisymm hx.1 hx.2
  rw [hconst.deriv.deriv_eq] at hneg
  simp at hneg

end Supports

section Distance

variable [MetricSpace M] [ProperSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))

/-- With `Ric ≥ 0` the squared distance has, along second order curves in orthonormal directions,
quadratic upper supports whose coefficients add up to at most `n`. -/
theorem exists_sq_dist_supports
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hric : ∀ z v, 0 ≤ ricciTensor g z v v) (p z : M) (f : Fin n → Space n)
    (hf : ∀ i j, g.inner z (f i) (f j) = if i = j then 1 else 0) :
    ∃ S Q : Fin n → ℝ, ∑ i, Q i ≤ n ∧ ∀ i, ∀ η > 0, ∀ᶠ x in 𝓝 (0 : ℝ),
      dist p ((chartAt (Space n) z).symm (variationPoint
        (chartMetric g.inner (chartAt (Space n) z)) (chartAt (Space n) z z) (x • f i))) ^ 2 ≤
        dist p z ^ 2 + S i * x + (Q i + η) * x ^ 2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set e := chartAt (Space n) z
  rcases (dist_nonneg (x := z) (y := p)).eq_or_lt with h | h
  · obtain rfl := dist_eq_zero.1 h.symm
    refine ⟨0, fun _ => 1, by simp, fun i η hη => ?_⟩
    filter_upwards [eventually_sq_dist_variationPoint_le g hd (chart_mem_atlas _ z)
      (mem_chart_source _ z) (f i) hη] with x hx
    have h1 : chartMetric g.inner e (e z) (f i) (f i) = 1 := by
      rw [LocalModels.chartMetric_chartAt]
      exact (hf i i).trans (if_pos rfl)
    simpa [e, h1] using hx
  obtain ⟨γ, δ, hδ, h0, h1, hγ, -⟩ := exists_minimal_geodesic g h (hd z p) (by
    simp_rw [hd, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm z]
    exact isCompact_closedBall z _)
  set L := dist z p
  obtain ⟨S, H, hS, hH, hsup⟩ := exists_upperSupport_dist_trace g h
    (fun t ht => hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩) f (by rw [h0]; exact hf)
  have hric' : ∀ t ∈ Icc 0 L, 0 ≤ ricciAlong g γ t := fun t ht => by
    obtain ⟨-, -, -, -, J, htJ, hm, hJ⟩ := (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      |>.exists_chart (chart_mem_atlas _ (γ t)) (mem_chart_source _ (γ t))
    rw [ricciAlong_eq (chart_mem_atlas _ (γ t)) hm hJ htJ]
    exact hric (γ t) _
  have hI : 0 ≤ ∫ t in 0..L, (1 - t / L) ^ 2 * ricciAlong g γ t :=
    intervalIntegral.integral_nonneg h.le fun t ht => mul_nonneg (sq_nonneg _) (hric' t ht)
  refine ⟨fun i => 2 * L * S i, fun i => S i ^ 2 + L * H i, ?_, fun i η hη => ?_⟩
  · rw [Finset.sum_add_distrib, hS, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (le_trans hH (sub_le_self _ hI)) h.le
    rw [mul_div_cancel₀ _ h.ne'] at this
    linarith
  set r := η / (2 * (L + 1))
  have hr : 0 < r := by positivity
  have htail : ∀ᶠ x in 𝓝 (0 : ℝ),
      S i * (H i + r) * x + (H i + r) ^ 2 * x ^ 2 / 4 < η / 2 :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (Iio_mem_nhds (half_pos hη))
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < L + S i * x + (H i + r) * x ^ 2 / 2 :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (Ioi_mem_nhds h)
  filter_upwards [hsup i r hr, htail, hpos] with x hx hx2 hx3
  rw [h0, h1, hd, ENNReal.ofReal_le_ofReal_iff hx3.le] at hx
  rw [dist_comm p, dist_comm p]
  refine (pow_le_pow_left₀ dist_nonneg hx 2).trans ?_
  have e1 := mul_le_mul_of_nonneg_right hx2.le (sq_nonneg x)
  have e2 : L * r ≤ η / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have e3 := mul_le_mul_of_nonneg_right e2 (sq_nonneg x)
  linarith

/-- **The Laplacian at a maximum against the squared distance.** With `Ric ≥ 0`, where
`v - c d(p, ·)²` has a local maximum, `Δv ≤ 2 n c`. -/
theorem Global.lap_le_of_isLocalMax_sub_sq_dist
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hric : ∀ z v, 0 ≤ ricciTensor g z v v) {v : M → ℝ} {p z : M} {c : ℝ} (hc : 0 ≤ c)
    (hv : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 v z)
    (hmax : IsLocalMax (fun y => v y - c * dist p y ^ 2) z) :
    Global.lap g v z ≤ 2 * (c * n) := by
  refine Global.lap_le_of_quadratic_supports g hv fun f hf => ?_
  obtain ⟨S, Q, hQ, hsup⟩ := exists_sq_dist_supports g hd hric p z f hf
  refine ⟨fun i => c * S i, fun i => c * Q i, ?_, fun i η hη => ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hQ hc
  set e := chartAt (Space n) z
  have ht : Tendsto (fun x : ℝ =>
      e.symm (variationPoint (chartMetric g.inner e) (e z) (x • f i))) (𝓝 0) (𝓝 z) := by
    have h1 : Tendsto (fun x : ℝ => variationPoint (chartMetric g.inner e) (e z) (x • f i))
        (𝓝 0) (𝓝 (e z)) := by
      simp only [variationPoint_smul]
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have := (e.continuousAt_symm (e.map_source (mem_chart_source _ z))).tendsto.comp h1
    rwa [e.left_inv (mem_chart_source _ z)] at this
  filter_upwards [ht.eventually hmax, hsup i (η / (c + 1)) (by positivity)] with x hx hx'
  have h1 := mul_le_mul_of_nonneg_left hx' hc
  have h2 : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  linarith

end Distance

end Riemannian
