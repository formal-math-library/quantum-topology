/-
The traceless Ricci tensor on a vector is bounded by its norm.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.ThreeDim.Components

/-!
# The traceless Ricci tensor on a vector

* `Riemannian.Global.abs_ricciTensor_sub_le`: `|Ric(v,v) - (R/n) g(v,v)| ≤ |Ric - (R/n) g| g(v,v)`.
* `Riemannian.Coord.abs_sum_tfRic_le`: the same in coordinates.
-/

open Finset
open scoped Manifold ContDiff

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n}

/-- The traceless Ricci tensor on a vector is at most its norm times the square of the length of
the vector. -/
theorem abs_sum_tfRic_le (hg : IsMetricOn g U) (hy : y ∈ U) (v : Space n) :
    |∑ i, ∑ j, v i * v j * (ric g i j y - scal g y / n * gram g y i j)| ≤
      √(tfSq g y) * g y v v := by
  have h := sq_sum_le hg hy (tfRic g) fun _ => v
  have h0 : 0 ≤ g y v v := by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [by simp, (hg.pos y hy v hv).le]
  have e : ∑ I : Fin 2 → Fin n, (∏ s, v (I s)) * tfRic g I y =
      ∑ i, ∑ j, v i * v j * (ric g i j y - scal g y / n * gram g y i j) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin n) _ _ fun a => by
      simp [tfRic, Fin.prod_univ_two]
  rw [e, Fin.prod_univ_two, ← sq] at h
  refine (Real.abs_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (compSq_nonneg hg hy _), Real.sqrt_sq h0]
  rfl

end Coord

namespace Global

open Bundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The traceless Ricci tensor on a vector is at most its norm times the length squared. -/
theorem abs_ricciTensor_sub_le (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (v : TangentSpace (𝓡 n) x) :
    |ricciTensor g x v v - scal g x / n * g.inner x v v| ≤
      Real.sqrt (tfSq g x) * g.inner x v v := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hm : IsMetricOn (chartG g x) c.target :=
    isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hgx : chartG g x (chartPt x) = g.inner x := LocalModels.chartMetric_chartAt g.inner x
  let w : Coord.Space n := v
  have h := Coord.abs_sum_tfRic_le hm hy w
  have e : ∑ i, ∑ j, w i * w j * (Coord.ric (chartG g x) i j (chartPt x) -
      Coord.scal (chartG g x) (chartPt x) / n * Coord.gram (chartG g x) (chartPt x) i j) =
      ricci (chartG g x) (chartPt x) w w -
        scal g x / n * chartG g x (chartPt x) w w := by
    rw [Coord.ricci_eq_sum_ric hm hy, Coord.apply_eq_sum_gram]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_sum, scal]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e, hgx] at h
  exact h

end Global

end Riemannian
