/-
Values of the norms of the derivatives of the curvature tensor.
-/
import Canon.Lemmas.Links3.Riemannian.CurvatureDerivative
import Canon.Lemmas.Links3.Riemannian.ParallelCurvature
import Canon.Lemmas.Links3.Riemannian.TensorNaturality
import Canon.Lemmas.Links3.Riemannian.WarpedTorus
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.Riemannian.CurvatureDerivative
import Canon.Published3.Riemannian.SectionalCurvatureIn
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.CurvatureNorm

/-!
# Values of the norms of the derivatives of the curvature tensor

* `Published3.Riemannian.curvatureDerivNormSqAt_zero_of_hasConstantCurvature`,
  `Published3.Riemannian.curvatureDerivNormSqAt_succ_of_hasConstantCurvature`: metrics of constant
  curvature.
* `Published3.Riemannian.WarpedTorus.curvatureDerivNormSqAt_one`: the first derivative for the
  product of a torus of revolution and a circle, at a point where the curvature vanishes.
-/

open Bundle
open scoped Manifold ContDiff
open Riemannian (HasConstantCurvature isMetricOn_chartMetric curvature)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ}

/-- A metric of constant curvature `κ` has `|Rm|² = 2 n (n - 1) κ²`. -/
theorem curvatureDerivNormSqAt_zero_of_hasConstantCurvature (h : HasConstantCurvature g κ) (x : M) :
    curvatureDerivNormSqAt g 0 x = 2 * n * (n - 1) * κ ^ 2 := by
  have hg := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  rw [← hg.curvatureNormSq_eq hy (h.at_chartAt x)]
  set G := chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x)
  set y := chartAt (EuclideanSpace ℝ (Fin n)) x x
  change tensorNormSq G (riemannTensor G) y = ∑ i, ∑ a, inverseMetric G y i a *
    ∑ j, ∑ b, inverseMetric G y j b * ∑ k, ∑ c, inverseMetric G y k c *
      G y (curvature G y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) (curvature G y (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) (EuclideanSpace.single c 1))
  obtain ⟨R, hR⟩ : ∃ R : Fin n → Fin n → Fin n → EuclideanSpace ℝ (Fin n), ∀ i j k,
      curvature G y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) = R i j k := ⟨_, fun _ _ _ => rfl⟩
  have hT : ∀ i j k l, riemannTensor G ![i, j, k, l] y =
      G y (R i j k) (EuclideanSpace.single l 1) := fun i j k l => by rw [← hR]; rfl
  rw [tensorNormSq, CovariantTensor.tensorInner_four]
  simp only [hR, hT]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      CovariantTensor.sum_comm_five _, CovariantTensor.sum_comm_five']
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.mul_sum, CovariantTensor.sum_inverseMetric_form (hg.symm y) (hg.pos y hy)]

/-- For a metric of constant curvature the derivatives of the curvature tensor vanish. -/
theorem curvatureDerivNormSqAt_succ_of_hasConstantCurvature (h : HasConstantCurvature g κ) (k : ℕ)
    (x : M) : curvatureDerivNormSqAt g (k + 1) x = 0 := by
  simp [curvatureDerivNormSqAt, curvatureDerivNormSq, tensorNormSq, tensorInner,
    ParallelCurvature.iteratedCovariantDerivative_riemannTensor
      (isMetricOn_chartMetric g (chart_mem_atlas _ x))
      (fun z hz u v huv => h _ (chart_mem_atlas _ x) z hz u v huv) k _
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))]

namespace WarpedTorus

open Manifold.FlatTorus

/-- The first coordinate of the point `(a, 0, 0)` in its preferred chart. -/
theorem exists_chartAt_proj (a : ℝ) : ∃ m : ℤ, chartAt (EuclideanSpace ℝ (Fin 3))
    (proj !₂[a, 0, 0]) (proj !₂[a, 0, 0]) 0 = a + m := by
  obtain ⟨m, hm⟩ := proj_eq_proj_iff.1
    (proj_extChartAt (proj !₂[a, 0, 0]) (mem_extChartAt_source _)).symm 0
  exact ⟨m, by simpa [sub_eq_iff_eq_add'] using hm⟩

/-- At the point `(1/4, 0, 0)` the curvature vanishes, but `|∇Rm|² = (2π)⁶`. -/
theorem curvatureDerivNormSqAt_one :
    SectionalCurvatureIn metric {proj !₂[1 / 4, 0, 0]} {0} ∧
      curvatureDerivNormSqAt metric 1 (proj !₂[1 / 4, 0, 0]) = (2 * Real.pi) ^ 6 := by
  obtain ⟨m, hm⟩ := exists_chartAt_proj (1 / 4)
  have ha : 2 * Real.pi * (1 / 4 + m) = Real.pi / 2 + m * (2 * Real.pi) := by ring
  have hc : Real.cos (2 * Real.pi * (1 / 4 + m)) = 0 := by
    rw [ha, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
  have hs : Real.sin (2 * Real.pi * (1 / 4 + m)) = 1 := by
    rw [ha, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  refine ⟨fun x hx u v _ => ?_, ?_⟩
  · obtain rfl := hx
    rw [sectionalCurvature_eq (chart_mem_atlas _ _), hm, hc]
    simp
  · have h0 : warp (1 / 4 + m) = 2 := by rw [warp, hc, add_zero]
    have h1 : HasDerivAt (fun r => -(deriv (deriv warp) r / warp r)) (-((2 * Real.pi) ^ 3 / 2))
        (1 / 4 + m) := by
      have h2 : (fun r => -(deriv (deriv warp) r / warp r)) =
          fun r => (2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * r) / warp r := by
        funext r
        rw [deriv_deriv_warp]
        ring
      have h3 := ((((hasDerivAt_id (1 / 4 + m : ℝ)).const_mul (2 * Real.pi)).cos).const_mul
        ((2 * Real.pi) ^ 2)).div (contDiff_warp.differentiable (by simp) (1 / 4 + m)).hasDerivAt
        (by rw [h0]; exact two_ne_zero)
      rw [h2]
      refine h3.congr_deriv ?_
      simp only [id, hc, hs, h0]
      ring
    rw [curvatureDerivNormSqAt, chartMetric_eq (chart_mem_atlas _ _)]
    refine (SurfaceTimesLine.tensorNormSq_covariantDerivative
      (contDiff_warp.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (zero_lt_one.trans_le (one_le_warp _)).ne').trans ?_
    rw [hm, h1.deriv]
    ring

end WarpedTorus

end Published3.Riemannian
