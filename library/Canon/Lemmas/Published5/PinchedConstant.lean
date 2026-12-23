/-
Metrics of constant curvature at least zero are pinched toward positive.
-/
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Published5.RicciSurgery.PinchedTowardPositive
import Canon.Riemannian.ConstantCurvature

/-!
# Constant curvature and pinching

* `Published5.isPinchedTowardPositive_of_hasConstantCurvature`: a metric of constant curvature at
  least zero is pinched toward positive.
-/

open scoped Manifold ContDiff
open Riemannian

namespace Published5

/-- A metric of constant curvature at least zero is pinched toward positive at all times. -/
theorem isPinchedTowardPositive_of_hasConstantCurvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : RicciSurgery.RiemannianMetric 3 M} {κ t : ℝ} (hg : HasConstantCurvature g κ) (hκ : 0 ≤ κ)
    (ht : 0 ≤ t) : RicciSurgery.IsPinchedTowardPositive t g where
  le_scalarCurvature x := by
    rw [RicciSurgery.scalarCurvature, sum_inv_gram_mul_ricciTensor, scal_of_hasConstantCurvature hg]
    refine (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans ?_
    norm_num
    exact hκ
  le_of_isLeast x X hX hl := by
    obtain ⟨v, w, hvw, h⟩ := hl.1
    rw [hg.at_chartAt x v w hvw] at h
    linarith

end Published5
