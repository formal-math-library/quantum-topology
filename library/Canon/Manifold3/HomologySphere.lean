import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Integral homology 3-spheres

## Main definition

* `Manifold3.IsIntegralHomologySphere I M`: the space `M`, with an atlas modelled on `I`, is a
  closed connected 3-manifold whose first integral homology group is trivial.

Homology is Mathlib's singular homology. By the Hurewicz theorem the condition says that the
fundamental group of `M` is perfect.

The notion is model-generic: it applies to manifolds charted on the closed half-space as well as
to Mathlib's sphere, charted on Euclidean space. An orientation is not part of the notion; an
oriented homology sphere carries one in addition.
-/

universe u

namespace Manifold3

/-- `IsIntegralHomologySphere I M` says that the space `M`, with an atlas modelled on `I`, is an
**integral homology 3-sphere**: a closed 3-manifold whose first homology group is trivial.

In full: the model vector space has dimension three; `M` is Hausdorff, compact and has no
boundary point; `M` is connected; and the first singular homology group of `M` with integer
coefficients is trivial. No smooth structure and no orientation is asked for.

See more: habiro-unified-wrt p.1
Convention: sources differ; the form with trivial first homology H₁(M;ℤ) is taken (singular homology), which for closed oriented 3-manifolds agrees with H_*(M;ℤ) ≅ H_*(S³;ℤ) by Poincaré duality; the manifold is Hausdorff and connected. -/
def IsIntegralHomologySphere {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M]
    [ChartedSpace H M] : Prop :=
  Module.finrank ℝ E = 3 ∧ T2Space M ∧ CompactSpace M ∧ BoundarylessManifold I M ∧
    ConnectedSpace M ∧
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))

end Manifold3
