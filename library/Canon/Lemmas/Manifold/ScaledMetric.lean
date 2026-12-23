import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Constant multiples of a Riemannian metric

The multiple `c • g` of a smooth Riemannian metric `g` on a manifold by a constant `c ≥ 1` is a
smooth Riemannian metric.
-/

noncomputable section

open scoped Manifold ContDiff
open Bundle

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The multiple `c • g` of a smooth Riemannian metric `g` on the manifold `M` by a constant
`c ≥ 1`; it multiplies the lengths of tangent vectors by `√c`. -/
def scaledMetric (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) (c : ℝ)
    (hc : 1 ≤ c) : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x) where
  inner b := c • g.inner b
  symm b v w := by simp [g.symm b v w]
  pos b v hv := by simpa using mul_pos (zero_lt_one.trans_le hc) (g.pos b v hv)
  isVonNBounded b := (g.isVonNBounded b).subset fun v hv => by
    have h1 : c * g.inner b v v < 1 := by simpa using hv
    have h2 : 0 ≤ g.inner b v v := by
      rcases eq_or_ne v 0 with rfl | h0
      · simp
      · exact (g.pos b v h0).le
    show g.inner b v v < 1
    nlinarith
  contMDiff := g.contMDiff.const_smul_section

/-- The metric `c • g` is `c` times the metric `g`. -/
theorem scaledMetric_inner (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (c : ℝ) (hc : 1 ≤ c) (b : M) (v w : TangentSpace I b) :
    (scaledMetric g c hc).inner b v w = c * g.inner b v w := rfl

end Manifold
