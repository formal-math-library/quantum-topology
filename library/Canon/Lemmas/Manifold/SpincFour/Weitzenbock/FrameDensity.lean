/-
The volume density of an orthonormal chart.
-/
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedFrame
import Canon.Lemmas.Riemannian.Weitzenbock.FrameVolume
import Canon.Lemmas.Riemannian.Global.Defs

/-!
# The volume of an orthonormal frame in a chart

The inverse absolute determinant of the frame of an orthonormal chart is the Riemannian volume
density of the chart, so the map of the frame takes Lebesgue measure to Lebesgue measure times
that density.
-/

open Bundle Matrix MeasureTheory Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

namespace OrthonormalChart

variable {C : OrthonormalChart S} {z : EuclideanSpace ℝ (Fin 4)}

/-- The squared determinant of the frame times that of the metric is one. -/
theorem det_sq_mul_det_gram (hz : z ∈ C.domain) :
    (Matrix.of fun b a => C.frame a z b).det ^ 2 *
      (Riemannian.Coord.gram
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 4)) C.center)) z).det = 1 := by
  set A := Matrix.of fun b a => C.frame a z b
  set G := chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 4)) C.center)
  have hv : ∀ a, C.frame a z = ∑ b, A b a • Riemannian.Coord.vec b := fun a => by
    ext b
    simp [A, Riemannian.Coord.vec, Pi.single_apply]
  have hone : A.transpose * Riemannian.Coord.gram G z * A = 1 := by
    ext i j
    have h := C.orthonormal z hz i j
    rw [leviCivita.chartMetric_eq g (mem_target hz), hv i, hv j] at h
    rw [Matrix.one_apply, ← h]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Riemannian.Coord.gram, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [G]
    ring
  have h := congrArg Matrix.det hone
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [← h]
  ring

/-- **The inverse absolute determinant of the frame is the volume density of the chart.** -/
theorem abs_det_inv_eq_volDensity (hz : z ∈ C.domain) :
    |(Matrix.of fun b a => C.frame a z b).det|⁻¹ =
      Riemannian.Coord.volDensity
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 4)) C.center)) z := by
  rw [Riemannian.Coord.volDensity, ← Real.sqrt_sq (inv_nonneg.2 (abs_nonneg _)), inv_pow, sq_abs]
  exact congrArg Real.sqrt (eq_inv_of_mul_eq_one_right (det_sq_mul_det_gram hz)).symm

end OrthonormalChart

namespace GaugedCharts

variable {κ : Type} [Fintype κ] [DecidableEq κ] {B : DiracBundle g S.frameCover κ}
  {c : Fin 4 → Matrix κ κ ℂ} (Gc : GaugedCharts B c)

/-- **The density of the data in a gauged chart is the volume density.** -/
theorem map_frameMap (x : M) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ (Gc.chart x).domain) :
    Measure.map (Riemannian.Weitzenbock.frameMap (Gc.frame x) z) volume =
      ENNReal.ofReal (Riemannian.Coord.volDensity
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 4)) x)) z) • volume := by
  have e : (Matrix.of fun b a => (Gc.frame x).vec a z b) =
      Matrix.of fun b a => (Gc.chart x).frame a z b :=
    Matrix.ext fun b a => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v b) (Gc.frame_vec x a z)
  have hne : (Matrix.of fun b a => (Gc.chart x).frame a z b).det ≠ 0 := fun h0 => by
    simpa [h0] using OrthonormalChart.det_sq_mul_det_gram hz
  have hd := OrthonormalChart.abs_det_inv_eq_volDensity hz
  rw [Gc.center_eq x] at hd
  rw [Riemannian.Weitzenbock.map_frameMap_volume _ _ (e ▸ hne), e, hd]

end GaugedCharts

end Manifold.SpincStructureFour
