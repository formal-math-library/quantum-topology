/-
The differential of a homomorphism from a Lie group to the points of an affine group scheme.
-/
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# The differential at the identity

A homomorphism `ι` from a real Lie group to the `ℂ`-points of `Spec H` has as differential at the
identity the map that takes a tangent vector `Z` to the derivation `f ↦ d(f ∘ ι)(Z)`.

## Main definitions

* `HopfAlgebra.IsDifferential I ι δ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HopfAlgebra

/-- `δ` is the **differential** at the identity of the homomorphism `ι` from the Lie group `G` to
the `ℂ`-points of `Spec H`: every function of `Spec H` is differentiable at the identity when
pulled back along `ι`, and `δ Z` takes it to its derivative along the tangent vector `Z`.

See more: standard notion (differential of a homomorphism of Lie groups)
Convention: differentiability is part of the notion; the tangent vectors are real, so `δ` is only real linear. -/
def IsDifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] (I : ModelWithCorners ℝ E M) {G : Type*} [TopologicalSpace G]
    [ChartedSpace M G] [Group G] {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (ι : G →* WithConv (H →ₐ[ℂ] ℂ)) (δ : GroupLieAlgebra I G →ₗ[ℝ] PointDerivation ℂ H) : Prop :=
  ∀ f : H, ∃ D, HasMFDerivAt I 𝓘(ℝ, ℂ) (fun h : G => (ι h).ofConv f) 1 D ∧
    ∀ Z : GroupLieAlgebra I G, PointDerivation.toForm ℂ H (δ Z) f = show ℂ from D Z

end HopfAlgebra

end
