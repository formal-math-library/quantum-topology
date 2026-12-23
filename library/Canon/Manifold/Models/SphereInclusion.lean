/-
The inclusion of the unit sphere into the closed unit ball.
-/
import Canon.Manifold.Models.ClosedBall
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The sphere as the boundary of the closed ball

The unit sphere `Sⁿ` of `ℝⁿ⁺¹`, with Mathlib's manifold structure, maps onto the boundary of the
closed unit ball `Manifold.ClosedBall (n + 1)` by a smooth embedding, and the differential of
this map followed by the differential of the inclusion of the ball into `ℝⁿ⁺¹` is the
differential of the inclusion of the sphere into `ℝⁿ⁺¹`.

## Main definitions and results

* `Manifold.ClosedBall.sphereInclusion n`: the inclusion of `Sⁿ` into the closed ball.
* `Manifold.ClosedBall.contMDiff_sphereInclusion`, `isEmbedding_sphereInclusion`,
  `range_sphereInclusion`: it is a smooth embedding onto the boundary.
* `Manifold.ClosedBall.mvfderiv_val_mfderiv_sphereInclusion`: the chain rule.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

/-- The inclusion of the unit sphere `Sⁿ` into the closed unit ball of `ℝⁿ⁺¹`. -/
def sphereInclusion (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ClosedBall (n + 1) :=
  mk x.1 (le_of_eq (mem_sphere_zero_iff_norm.1 x.2))

@[simp]
theorem val_sphereInclusion (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereInclusion n x).val = x.1 := rfl

/-- The inclusion of the sphere into the closed ball is smooth. -/
theorem contMDiff_sphereInclusion (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (sphereInclusion n) :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  contMDiff_mk (f := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => x.1)
    (contMDiff_coe_sphere (n := n)) fun x => le_of_eq (mem_sphere_zero_iff_norm.1 x.2)

/-- The inclusion of the sphere into the closed ball is a topological embedding. -/
theorem isEmbedding_sphereInclusion (n : ℕ) : Topology.IsEmbedding (sphereInclusion n) :=
  Topology.IsEmbedding.of_comp (contMDiff_sphereInclusion n).continuous continuous_val
    (Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))))

/-- The image of the sphere in the closed ball is the boundary of the ball as a manifold with
boundary. -/
theorem range_sphereInclusion (n : ℕ) :
    Set.range (sphereInclusion n) = (𝓡∂ (n + 1)).boundary (ClosedBall (n + 1)) := by
  rw [boundary_eq]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_sphere_zero_iff_norm.1 x.2
  · intro hy
    exact ⟨⟨y.val, mem_sphere_zero_iff_norm.2 hy⟩, ext rfl⟩

/-- The differential of the inclusion of the sphere into the ball, followed by the differential
of the inclusion of the ball into `ℝⁿ⁺¹`, is the differential of the inclusion of the sphere
into `ℝⁿ⁺¹`. -/
theorem mvfderiv_val_mfderiv_sphereInclusion (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡∂ (n + 1)) (val : ClosedBall (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
        (sphereInclusion n x) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (sphereInclusion n) x v) =
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x v := by
  have h := mfderiv_comp x
    ((contMDiff_val (n := n + 1)).mdifferentiableAt (x := sphereInclusion n x) (by simp))
    (((contMDiff_sphereInclusion n).mdifferentiableAt (by simp)) :
      MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) (sphereInclusion n) x)
  have hcomp : (val : ClosedBall (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) ∘ sphereInclusion n =
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) := rfl
  rw [hcomp] at h
  simp only [mvfderiv, ContinuousLinearMap.comp_apply]
  rw [h]
  rfl

end ClosedBall

end Manifold
