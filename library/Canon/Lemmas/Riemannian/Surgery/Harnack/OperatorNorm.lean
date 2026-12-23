/-
The norm of a nonnegative curvature operator.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBootstrap
import Canon.Lemmas.Riemannian.Surgery.Harnack.InitialTime
import Canon.Lemmas.Riemannian.Surgery.Harnack.Reaction

/-!
# The norm of a nonnegative curvature operator

A nonnegative curvature operator is a sum of squares. So its norm is at most its trace, which is the
scalar curvature.

* `TensorCalc.IsNonnegOperator.tensorNorm_le`: the bound for an inverse metric `H`.
* `Riemannian.Global.curvatureNorm_le_scal`: `|Rm| ≤ R` for a nonnegative curvature operator.
-/

open scoped Manifold ContDiff
open Finset

namespace TensorCalc

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The norm of a nonnegative operator is at most its trace. -/
theorem IsNonnegOperator.tensorNorm_le {T : κ → κ → κ → κ → ℝ} (hT : IsNonnegOperator T)
    {H : κ → κ → ℝ} (hH : IsGram H) :
    tensorNorm H (fun I : Fin 4 → κ => T (I 0) (I 1) (I 2) (I 3)) ≤
      ∑ i, ∑ j, ∑ k, ∑ l, H i k * H j l * T i j l k := by
  obtain ⟨φ, hφ, hTφ⟩ := hT.exists_gram
  let P (r : κ × κ) : (Fin 2 → κ) → ℝ := fun I => φ r (I 0) (I 1)
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hsum (F : (Fin 2 → κ) → ℝ) : ∑ I, F I = ∑ i, ∑ j, F ![i, j] := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (piFinTwoEquiv fun _ => κ) _ _ fun I =>
      congrArg F (funext fun s => by fin_cases s <;> rfl)
  have hP (r : κ × κ) : tensorNorm H (reindex e (prod (P r) ((-1 : ℝ) • P r))) =
      ∑ i, ∑ j, ∑ k, ∑ l, H i k * H j l * (φ r i j * φ r k l) := by
    rw [tensorNorm_reindex, tensorNorm_prod hH, tensorNorm_smul, abs_neg, abs_one, one_mul,
      ← sq, sq_tensorNorm hH, inner, hsum]
    simp [hsum, P]
  have h : (fun I : Fin 4 → κ => T (I 0) (I 1) (I 2) (I 3)) =
      ∑ r, reindex e (prod (P r) ((-1 : ℝ) • P r)) := by
    funext I
    simp only [hTφ, Finset.sum_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [hφ r (I 3) (I 2)]
    change _ = φ r (I 0) (I 1) * (-1 * φ r (I 2) (I 3))
    ring
  rw [h]
  refine (Finset.le_sum_of_subadditive (tensorNorm H) tensorNorm_zero.le (tensorNorm_add_le hH)
    _ _).trans_eq ?_
  simp only [hP, hTφ, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

end TensorCalc

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {x : M}

/-- Where the curvature operator is nonnegative, `|Rm| ≤ R`. -/
theorem curvatureNorm_le_scal (h : TensorCalc.IsNonnegOperator (curvatureOperator g x)) :
    curvatureNorm g x ≤ scal g x := by
  have hm := isMetricOn_chartG g x
  have hy := chartPt_mem (n := n) x
  have h1 := h.tensorNorm_le (Coord.isGram_ginv hm hy)
  have h2 : curvatureNorm g x = TensorCalc.tensorNorm
      (fun a b => Coord.ginv (chartG g x) a b (chartPt x))
      (fun I : Fin 4 → Fin n => curvatureOperator g x (I 0) (I 1) (I 2) (I 3)) :=
    congrArg Real.sqrt ((Coord.curvatureNormSq_eq_derivSq_zero hm hy).trans rfl)
  refine (h2.trans_le h1).trans_eq ?_
  simp only [scal, Coord.scal, Coord.ric_eq_sum_ginv_rmComp hm hy, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine ((sum_congr rfl fun i _ => sum_comm).trans sum_comm).trans ?_
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
    rw [curvatureOperator]
    ring

end Riemannian.Global
