/-
Bounds of the sectional curvatures: multiples of a metric, and a metric with both signs.
-/
import Canon.Lemmas.Links3.Riemannian.WarpedTorus
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published3.Riemannian.SectionalCurvatureIn
import Canon.Riemannian.ConstantCurvature

/-!
# Bounds of the sectional curvatures

* `Published3.Riemannian.sectionalCurvatureIn_of_constant`,
  `Published3.Riemannian.mem_of_hasConstantCurvature`: metrics of constant curvature.
* `Published3.Riemannian.sectionalCurvatureIn_scaleMetric`: the metric `c g` has the sectional
  curvatures of `g` divided by `c`.
* `Published3.Riemannian.WarpedTorus.sectionalCurvatureIn`,
  `Published3.Riemannian.WarpedTorus.mem_of_sectionalCurvatureIn`: the least sectional curvature of
  the product of a torus of revolution and a circle.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.FlatTorus
open Riemannian (scaleMetric sectionalCurvature)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {s : Set M} {K : Set ℝ}

/-- A metric of constant curvature `κ ∈ K` has its sectional curvatures in `K`. -/
theorem sectionalCurvatureIn_of_constant {κ : ℝ} (h : _root_.Riemannian.HasConstantCurvature g κ)
    (hκ : κ ∈ K) : SectionalCurvatureIn g s K := fun x _ u v huv => by
  rwa [h _ (chart_mem_atlas _ x) _ ((chartAt _ x).map_source (mem_chart_source _ x)) u v huv]

/-- If a metric of constant curvature `κ` has the sectional curvatures in `K` at some point, then
`κ ∈ K`. -/
theorem mem_of_hasConstantCurvature {κ : ℝ} (h : _root_.Riemannian.HasConstantCurvature g κ)
    (hn : 2 ≤ n) {x : M} (hx : x ∈ s) (hK : SectionalCurvatureIn g s K) : κ ∈ K := by
  have huv : LinearIndependent ℝ ![EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ),
      EuclideanSpace.single ⟨1, by omega⟩ 1] := LinearIndependent.pair_iff.2 fun a b hab => by
    have h0 := congrFun (congrArg WithLp.ofLp hab) ⟨0, by omega⟩
    have h1 := congrFun (congrArg WithLp.ofLp hab) ⟨1, by omega⟩
    exact ⟨by simpa using h0, by simpa using h1⟩
  rw [← h.at_chartAt x _ _ huv]
  exact hK x hx _ _ huv

/-- The sectional curvatures of `c g` are those of `g` divided by `c`. -/
theorem sectionalCurvatureIn_scaleMetric {c : ℝ} (hc : 0 < c) :
    SectionalCurvatureIn (scaleMetric g c) s K ↔ SectionalCurvatureIn g s {k | c⁻¹ * k ∈ K} := by
  refine forall₂_congr fun x _ => forall₂_congr fun u v => imp_congr_right fun _ => ?_
  rw [show chartMetric (scaleMetric g c).inner (chartAt _ x) =
      fun y => c • chartMetric g.inner (chartAt _ x) y from
      funext (_root_.Riemannian.chartMetric_scaleMetric hc _),
    (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)).sectionalCurvature_smul
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) hc]
  rfl

namespace WarpedTorus

/-- The sectional curvatures lie between `-(2π)²` and `(2π)²`. -/
theorem sectionalCurvatureIn :
    SectionalCurvatureIn metric univ (Icc (-(2 * Real.pi) ^ 2) ((2 * Real.pi) ^ 2)) := by
  intro x _ u v huv
  rw [sectionalCurvature_eq (chart_mem_atlas _ x)]
  set r := chartAt (EuclideanSpace ℝ (Fin 3)) x x 0
  have h1 := one_le_warp r
  have hg := _root_.Riemannian.warpedMetric_gram_pos (f := warp) (h := fun _ => 1)
    (y := chartAt (EuclideanSpace ℝ (Fin 3)) x x) (zero_lt_one.trans_le h1).ne' one_ne_zero huv
  simp only [one_pow, one_mul, mul_one] at hg
  have hc := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * r))
  have hD := mul_nonneg (zero_le_one.trans h1) (sq_nonneg (u 0 * v 1 - u 1 * v 0))
  have hle : warp r * (u 0 * v 1 - u 1 * v 0) ^ 2 ≤ warp r ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 +
      (u 0 * v 2 - u 2 * v 0) ^ 2 + warp r ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hD, sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (warp r * (u 1 * v 2 - u 2 * v 1))]
  have hpi := sq_nonneg (2 * Real.pi)
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hle hpi,
      mul_nonneg hpi (mul_nonneg (neg_le_iff_add_nonneg.1 hc.1) hD)]
  · rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hle hpi,
      mul_nonneg hpi (mul_nonneg (sub_nonneg.2 hc.2) hD)]

/-- At the point `(1/2, 0, 0)` there is a plane with the curvature `-(2π)²`. -/
theorem mem_of_sectionalCurvatureIn {K : Set ℝ}
    (h : SectionalCurvatureIn metric {proj !₂[1 / 2, 0, 0]} K) : -(2 * Real.pi) ^ 2 ∈ K := by
  have h1 := h _ rfl !₂[1, 0, 0] !₂[0, 1, 0] (LinearIndependent.pair_iff.2 fun a b hab =>
    ⟨by simpa using congrFun (congrArg WithLp.ofLp hab) 0,
      by simpa using congrFun (congrArg WithLp.ofLp hab) 1⟩)
  rw [sectionalCurvature_eq (chart_mem_atlas _ _)] at h1
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1
    (proj_extChartAt (proj !₂[1 / 2, 0, 0]) (mem_extChartAt_source _)).symm 0
  have hc : Real.cos (2 * Real.pi * chartAt (EuclideanSpace ℝ (Fin 3))
      (proj !₂[1 / 2, 0, 0]) (proj !₂[1 / 2, 0, 0]) 0) = -1 := by
    have h2 : chartAt (EuclideanSpace ℝ (Fin 3)) (proj !₂[1 / 2, 0, 0]) (proj !₂[1 / 2, 0, 0]) 0 =
        1 / 2 + n := by
      simpa [sub_eq_iff_eq_add'] using hn
    rw [h2, show 2 * Real.pi * (1 / 2 + n) = Real.pi + n * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi]
  rw [warp, hc, show (2 : ℝ) + -1 = 1 by norm_num] at h1
  simpa using h1

end WarpedTorus

end Published3.Riemannian
