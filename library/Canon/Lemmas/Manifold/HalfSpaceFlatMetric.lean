import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The flat metric of the closed half-space
-/

noncomputable section

open scoped Manifold ContDiff
open Bundle Set

namespace Manifold

/-- The Euclidean inner product of `ℝⁿ`, read on the tangent space of the closed half-space at
the point `b`, which is a copy of `ℝⁿ`. -/
def halfSpaceInner (n : ℕ) [NeZero n] (b : EuclideanHalfSpace n) :
    TangentSpace (𝓡∂ n) b →L[ℝ] TangentSpace (𝓡∂ n) b →L[ℝ] ℝ :=
  (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- The flat Riemannian metric of the closed half-space `{x ∈ ℝⁿ | 0 ≤ x₀}`: on every tangent
space, a copy of `ℝⁿ`, the Euclidean inner product. -/
def halfSpaceFlatMetric (n : ℕ) [NeZero n] :
    ContMDiffRiemannianMetric (𝓡∂ n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanHalfSpace n => TangentSpace (𝓡∂ n) x) where
  inner := halfSpaceInner n
  symm _ v w := real_inner_comm (F := EuclideanSpace ℝ (Fin n)) _ _
  pos _ v hv := real_inner_self_pos (F := EuclideanSpace ℝ (Fin n)) |>.2 hv
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin n) | inner ℝ v v < 1}
    have : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 =
        {v : EuclideanSpace ℝ (Fin n) | inner ℝ v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, mem_ofPred_eq, real_inner_self_eq_norm_sq]
      constructor
      · intro h; nlinarith [norm_nonneg v]
      · intro h; nlinarith [norm_nonneg v]
    rw [← this]
    exact NormedSpace.isVonNBounded_ball ℝ _ 1
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contMDiffAt_const
      (c := (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    ext v w
    have hs (y : EuclideanHalfSpace n) :
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) x).symmL ℝ y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp [chartAt_self_eq]),
        tangentBundleCore_coordChange_model_space]
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hs, halfSpaceInner,
      Trivialization.linearMapAt_apply, chartAt_self_eq]
    rfl

/-- The flat metric of the half-space is the Euclidean inner product. -/
theorem halfSpaceFlatMetric_inner (n : ℕ) [NeZero n] (x : EuclideanHalfSpace n)
    (v w : EuclideanSpace ℝ (Fin n)) :
    (halfSpaceFlatMetric n).inner x v w = inner ℝ v w := rfl

end Manifold
