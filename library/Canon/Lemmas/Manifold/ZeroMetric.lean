import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The zero form as a Riemannian metric

On a manifold all of whose tangent spaces are trivial, that is, on a manifold of dimension `0`
or on the empty manifold of any dimension, the zero form is a smooth Riemannian metric, and it is
the only one.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The zero form on a manifold `M` whose model vector space is trivial as soon as `M` has a
point: a smooth Riemannian metric, since no tangent vector is nonzero. -/
def zeroMetric (h : M → Subsingleton E) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x) where
  inner _ := 0
  symm _ _ _ := rfl
  pos b v hv := absurd ((h b).elim v 0) hv
  isVonNBounded b :=
    have : Subsingleton (TangentSpace I b) := h b
    (Set.subsingleton_of_subsingleton.finite).isVonNBounded
  contMDiff := contMDiff_zeroSection ℝ
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- The zero metric vanishes on all pairs of tangent vectors. -/
theorem zeroMetric_inner (h : M → Subsingleton E) (b : M) (v w : TangentSpace I b) :
    (zeroMetric (I := I) h).inner b v w = 0 :=
  rfl

end Manifold
