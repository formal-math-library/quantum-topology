/-
The Laplacian of a surface depends on the metric only through its conformal class and its scale.
-/
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Coordinate.VolumeForm
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Lemmas.RicciFlow.Derivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conformal changes of a surface metric

* `Riemannian.Coord.mul_lap_eq_of_smul`: in dimension two the Laplacian of `u g` is that of `g`
  divided by `u`.
* `Riemannian.IsRicciFlowOn.exists_inner_eq_mul`: along a flow of surfaces the metrics of two
  times differ by a positive factor at each point.
* `Riemannian.IsRicciFlowOn.exists_lap_eq_mul`: so do their Laplacians, by the inverse factor.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

/-- In dimension two `u Δ_{u g} = Δ_g`. -/
theorem mul_lap_eq_of_smul {G H : Space 2 → Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ} {U : Set (Space 2)}
    (hG : IsMetricOn G U) (hH : IsMetricOn H U) {u : Space 2 → ℝ}
    (hu : ∀ z ∈ U, 0 < u z ∧ H z = u z • G z) {f : Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {y : Space 2} (hy : y ∈ U) : u y * lap H f y = lap G f y := by
  have hgram : ∀ z ∈ U, gram H z = u z • gram G z := fun z hz => by
    ext i j
    simp [gram, Matrix.of_apply, (hu z hz).2]
  have hvol : ∀ z ∈ U, volDensity H z = u z * volDensity G z := fun z hz => by
    rw [volDensity, volDensity, hgram z hz, Matrix.det_smul, Fintype.card_fin,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hu z hz).1.le]
  have hginv : ∀ z ∈ U, ∀ i j, ginv H i j z = (u z)⁻¹ * ginv G i j z := fun z hz i j => by
    have hunit : IsUnit (gram G z).det := (det_gram_pos hG hz).ne'.isUnit
    rw [ginv, ginv, hgram z hz, Matrix.inv_eq_left_inv (B := (u z)⁻¹ • (gram G z)⁻¹) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hunit,
        inv_mul_cancel₀ (hu z hz).1.ne', one_smul]), Matrix.smul_apply, smul_eq_mul]
  have hdiv : volDensity H y * lap H f y = volDensity G y * lap G f y := by
    rw [lap_eq_div hH hf hy, lap_eq_div hG hf hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pd
    refine congrArg (fun L : Space 2 →L[ℝ] ℝ => L (vec i)) (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [hG.isOpen.mem_nhds hy] with z hz
    simp only [hvol z hz, hginv z hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [(hu z hz).1.ne']
  rw [hvol y hy, mul_assoc, mul_left_comm] at hdiv
  exact mul_left_cancel₀ (Real.sqrt_pos.2 (det_gram_pos hG hy)).ne' hdiv

end Coord

namespace IsRicciFlowOn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)} {I : Set ℝ}

/-- A flow of surfaces stays in one conformal class. -/
theorem exists_inner_eq_mul (hg : IsRicciFlowOn g I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (x : M) :
    ∃ u : ℝ, 0 < u ∧ ∀ v w : TangentSpace (𝓡 2) x,
      (g t).inner x v w = u * (g s).inner x v w := by
  have hne : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := exists_ne 0
  obtain ⟨v₀, hv₀⟩ := hne
  let a : TangentSpace (𝓡 2) x := v₀
  have hpos : ∀ r, 0 < (g r).inner x a a := fun r => (g r).pos x a hv₀
  refine ⟨(g t).inner x a a / (g s).inner x a a, div_pos (hpos t) (hpos s), fun v w => ?_⟩
  have hd : ∀ r ∈ I, HasDerivWithinAt (fun r => (g r).inner x v w / (g r).inner x a a) 0 I r :=
    fun r hr => ((hg.hasDerivWithinAt_inner r hr x v w).div
      (hg.hasDerivWithinAt_inner r hr x a a) (hpos r).ne').congr_deriv (by
        rw [Global.ricciTensor_eq_half_scal_mul, Global.ricciTensor_eq_half_scal_mul,
          div_eq_zero_iff]
        left
        ring)
  have h := (hg.ordConnected.convex).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun r _ => norm_zero.le) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  rw [div_eq_iff (hpos t).ne'] at h
  rw [h]
  field_simp

/-- The Laplacians of two times of a flow of surfaces differ by the factor of the metrics. -/
theorem exists_lap_eq_mul (hg : IsRicciFlowOn g I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (x : M) :
    ∃ u : ℝ, 0 < u ∧ (∀ v w : TangentSpace (𝓡 2) x,
      (g t).inner x v w = u * (g s).inner x v w) ∧ ∀ f : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        u * Global.lap (g t) f x = Global.lap (g s) f x := by
  choose u hu hin using fun z : M => hg.exists_inner_eq_mul hs ht z
  refine ⟨u x, hu x, hin x, fun f hf => ?_⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  have hy : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have h := Coord.mul_lap_eq_of_smul (isMetricOn_chartMetric (g s) hc)
    (isMetricOn_chartMetric (g t) hc) (u := fun z => u (c.symm z))
    (fun z _ => ⟨hu _, ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q =>
      hin (c.symm z) _ _⟩)
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc)))) hy
  rw [c.left_inv (mem_chart_source _ x)] at h
  exact h

end IsRicciFlowOn

end Riemannian
