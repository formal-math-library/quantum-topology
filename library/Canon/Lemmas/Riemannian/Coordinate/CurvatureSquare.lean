/-
The norm of the curvature tensor as the squared norm of its lowered components.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Riemannian.CurvatureNorm

/-!
# `|Rm|²` is the zeroth derivative norm

* `Riemannian.Coord.apply_eq_sum_ginv`: `g(v, w)` through the lowered components of `v` and `w`.
* `Riemannian.Coord.curvatureNormSq_eq_derivSq_zero`: `|Rm|² = derivSq g 0`.
* `Riemannian.Global.curvatureNorm_eq_sqrt_derivSq_zero`, `Global.derivSq_nonneg`: the same on a
  manifold, and the derivative norms are nonnegative.
-/

open scoped Manifold ContDiff
open Finset Bundle

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The inner product of two vectors through their lowered components. -/
theorem apply_eq_sum_ginv (hg : IsMetricOn g U) (hy : y ∈ U) (v w : Space n) :
    g y v w = ∑ l, ∑ q, ginv g l q y * (g y v (vec l) * g y w (vec q)) := by
  rw [apply_eq_sum_vec g y v w, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [eq_sum_ginv_mul hg hy v i, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [hg.symm y (vec k) v, hg.symm y (vec i) w, ginv_symm hg y i k]
  ring

/-- A sum over index families with one slot more. -/
theorem sum_cons_index {m : ℕ} (F : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ a, F a = ∑ i, ∑ a, F (Fin.cons i a) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The square of the norm of the curvature tensor is the squared norm of its components. -/
theorem curvatureNormSq_eq_derivSq_zero (hg : IsMetricOn g U) (hy : y ∈ U) :
    curvatureNormSq g y = derivSq g 0 y := by
  have hrm : ∀ i j k l : Fin n,
      rmComp g ![i, j, k, l] y = g y (curvature g y (vec i) (vec j) (vec k)) (vec l) := by
    intro i j k l
    rw [apply_eq_sum_vec g y (curvature g y (vec i) (vec j) (vec k)) (vec l)]
    rfl
  have hsum : ∀ F : (Fin 4 → Fin n) → ℝ, ∑ a, F a = ∑ i, ∑ j, ∑ k, ∑ l, F ![i, j, k, l] := by
    intro F
    simp only [sum_cons_index, Fintype.sum_unique]
    rfl
  change _ = compSq g (rmComp g) y
  rw [compSq, compInner]
  simp only [hsum, Fin.prod_univ_four, hrm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  change ∑ i, ∑ a, ginv g i a y * ∑ j, ∑ b, ginv g j b y * ∑ k, ∑ c, ginv g k c y *
    g y (curvature g y (vec i) (vec j) (vec k)) (curvature g y (vec a) (vec b) (vec c)) = _
  refine sum_congr rfl fun i _ => ?_
  simp only [apply_eq_sum_ginv hg hy (curvature g y (vec i) _ _) (curvature g y _ _ _), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm_cycle]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun a _ => sum_comm_cycle, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun c _ => ?_
  exact sum_congr rfl fun q _ => by ring

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The function `|∇^k Rm|²` is nonnegative. -/
theorem derivSq_nonneg (k : ℕ) (x : M) : 0 ≤ derivSq g k x :=
  Coord.compSq_nonneg (isMetricOn_chartMetric g (chart_mem_atlas _ x)) (chartPt_mem x) _

/-- The norm of the curvature tensor is the root of `derivSq g 0`. -/
theorem curvatureNorm_eq_sqrt_derivSq_zero (x : M) :
    curvatureNorm g x = Real.sqrt (derivSq g 0 x) :=
  congrArg Real.sqrt (Coord.curvatureNormSq_eq_derivSq_zero
    (isMetricOn_chartMetric g (chart_mem_atlas _ x)) (chartPt_mem x))

end Global

end Riemannian
