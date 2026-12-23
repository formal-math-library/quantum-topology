/-
The rate of the scalar curvature in a Ricci flow at a time of constant curvature.
-/
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Published5.RicciSurgery.ScalarCurvature

/-!
# The scalar curvature at a time of constant curvature

* `Published5.ricNormSq_of_hasConstantCurvature`: constant curvature gives `n |Ric|² = R²`.
* `Published5.hasDerivWithinAt_scal_of_hasConstantCurvature`: if the metric of a Ricci flow has
  constant curvature at some time, then there the scalar curvature `R` has the derivative `2 R² /
  n`.
* `Published5.abs_derivatives_le`: the derivatives of the scalar curvature of a three-manifold at
  such a time are small in space and time.
-/

open scoped Manifold ContDiff
open Bundle Riemannian Set

namespace Published5

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {κ : ℝ}

/-- The norm of the Ricci tensor of a metric of constant curvature. -/
theorem ricNormSq_of_hasConstantCurvature
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (h : HasConstantCurvature g κ) (x : M) :
    n * Global.ricNormSq g x = Global.scal g x ^ 2 := by
  have hm := Global.isMetricOn_chartG g x
  have hy := Global.chartPt_mem (n := n) x
  have hric : ∀ i j : Fin n, Coord.ric (Global.chartG g x) i j (Global.chartPt x) =
      (n - 1) * κ * Coord.gram (Global.chartG g x) (Global.chartPt x) i j := fun i j =>
    hm.ricci_eq hy (h.at_chartAt x) _ _
  have h1 : Global.ricNormSq g x = (n - 1) * κ * Global.scal g x := by
    refine Eq.trans ?_ ((Entropy.tensorInner_const_mul_left ((n - 1) * κ) _ _).trans
      (congrArg _ (Entropy.tensorInner_gram_left hm hy (Coord.ric (Global.chartG g x)))))
    simp only [Global.ricNormSq, Coord.tensorInner, hric]
  rw [h1, scal_of_hasConstantCurvature h]
  ring

/-- The derivative of the scalar curvature at a time when the curvature is constant. -/
theorem hasDerivWithinAt_scal_of_hasConstantCurvature
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {t : ℝ} (hn : n ≠ 0) (hg : IsRicciFlowOn g I)
    (ht : t ∈ I) (h : HasConstantCurvature (g t) κ) (x : M) :
    HasDerivWithinAt (fun s => Global.scal (g s) x) (2 / n * Global.scal (g t) x ^ 2) I t := by
  refine (hg.hasDerivWithinAt_scal ht x).congr_deriv ?_
  rw [funext (scal_of_hasConstantCurvature h), Global.lap_const, zero_add,
    ← scal_of_hasConstantCurvature h x, ← ricNormSq_of_hasConstantCurvature h x]
  field_simp

open RicciSurgery in
/-- The derivatives of the scalar curvature at a time when the curvature is constant. -/
theorem abs_derivatives_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : ℝ → RiemannianMetric 3 M} {a b t C : ℝ} (hab : a < b) (hg : IsRicciFlowOn g (Icc a b))
    (ht : t ∈ Icc a b) (h : HasConstantCurvature (g t) κ) (hC : 2 / 3 ≤ C) (x : M) :
    (∀ v : TangentSpace (𝓡 3) x,
      abs (α := ℝ) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (scalarCurvature (g t)) x v) ≤
        C * √(scalarCurvature (g t) x) ^ 3 * √((g t).inner x v v)) ∧
    |derivWithin (fun s => scalarCurvature (g s) x) (Icc a b) t| ≤
      C * scalarCurvature (g t) x ^ 2 := by
  have h0 : 0 ≤ C := le_trans (by norm_num) hC
  have hR (s) : scalarCurvature (g s) = Global.scal (g s) :=
    funext (sum_inv_gram_mul_ricciTensor (g s))
  refine ⟨fun v => ?_, ?_⟩
  · rw [hR, funext (scal_of_hasConstantCurvature h), mfderiv_const]
    exact (abs_zero (α := ℝ)).trans_le (by positivity)
  · simp only [hR]
    rw [(hasDerivWithinAt_scal_of_hasConstantCurvature three_ne_zero hg ht h x).derivWithin
      (uniqueDiffOn_Icc hab t ht), abs_of_nonneg (by positivity)]
    gcongr
    exact_mod_cast hC

end Published5
