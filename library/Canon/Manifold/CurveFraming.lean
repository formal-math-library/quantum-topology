/-
Framings of one-dimensional submanifolds: continuous fields of tangent vectors of the ambient
manifold along a curve, a knot or a link that are nowhere tangent to it.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Framings of one-dimensional submanifolds

A framing of a one-dimensional submanifold `K` of a manifold `M`, such as a knot or a link in a
three-dimensional manifold, gives to every point `p` of `K` a tangent vector of `M` at `p` that
does not lie in the tangent line of `K` at `p`, and depends continuously on `p`.

## Main definition

* `Manifold.IsCurveFraming I K v`: the field `v` of tangent vectors of `M` along `K` is a framing
  of `K`.
-/

open scoped Manifold Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The field `v`, which gives to every point `p` of the subset `K` of the manifold `M` a tangent
vector `v p` of `M` at `p`, is a framing of `K`: the vector `v p` depends continuously on `p`,
as a point of the tangent bundle of `M`, and it is nowhere tangent to `K`.  The second condition
says that for every curve `γ : ℝ → M` which lies in `K` at all small times `t ≥ 0` and is
differentiable at the time `0` from the right, the vector `v (γ 0)` is not a real multiple of
the right velocity of `γ` at the time `0`.  When `K` is a one-dimensional submanifold, the real
multiples of these right velocities make up the tangent line of `K` at the point, also at an end
point of `K` and at a point where `K` ends on the boundary of `M`, so the condition is that
`v p` never lies in the tangent line of `K` at `p`; in particular `v` vanishes nowhere.

See more: bonahon-wong-quantum-traces p.10
See more: costantino-le-stated-skein p.10
See more: bonahon-wong-quantum-traces p.10
Convention: the field is given on the points of `K` alone; the tangent line of `K` at a point is read through the right velocities of the curves in `K` that start at the point, and the same condition is used for a subset `K` that is not a one-dimensional submanifold. -/
def IsCurveFraming (K : Set M) (v : (p : K) → TangentSpace I (p : M)) : Prop :=
  Continuous (fun p : K => (⟨p, v p⟩ : TangentBundle I M)) ∧
    ∀ (γ : ℝ → M) (h : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ K),
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Set.Ici 0) 0 →
        ∀ c : ℝ, v ⟨γ 0, h.self_of_nhdsWithin Set.self_mem_Ici⟩ ≠
          c • mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.Ici 0) 0 (1 : ℝ)

end Manifold
