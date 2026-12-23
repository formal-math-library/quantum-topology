/-
Framings of oriented manifolds: trivialisations of the tangent bundle compatible with the
orientation.
-/
import Canon.Manifold.Orientation.Euclidean

/-!
# Framings of oriented manifolds

Let `M` be a manifold of dimension `n`, modelled on a model with corners whose vector space is
`ℝⁿ = EuclideanSpace ℝ (Fin n)`, and let `o` be an orientation of `M`. A framing of `M` consists
of `n` continuous vector fields `b₀, …, bₙ₋₁` on `M` which form, at every point, a basis of the
tangent space with the orientation given by `o`.

Here the vector fields are packaged as a trivialisation of the tangent bundle: a family `F` of
linear isomorphisms `F p : ℝⁿ ≃ T_p M`. The `i`-th vector field is `p ↦ F p eᵢ`, and
`(F p).symm v` is the column of the coordinates of a tangent vector `v` at `p` in the frame.

## Main definitions

* `Manifold.IsFraming o F`: the family `F` is a framing of `M` for the orientation `o`.
-/

open scoped Manifold
open Module

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The family `F` of linear isomorphisms `F p : ℝⁿ ≃ T_p M` is a *framing* of the manifold `M`
with orientation `o`: the map `(p, v) ↦ (p, F p v)` from `M × ℝⁿ` to the tangent bundle of `M`
is continuous, and every `F p` carries the standard orientation of `ℝⁿ` to the orientation that
`o` gives to the tangent space at `p`.

Equivalently, the `n` vector fields `p ↦ F p eᵢ`, for the standard basis `e₀, …, eₙ₋₁` of `ℝⁿ`,
are continuous and form at every point a basis of the tangent space which is positive for `o`.

See more: kuperberg-noninvolutory-hopf p.4
Convention: a framing is given as the trivialisation of the tangent bundle which its vector fields define; they are continuous, linearly independent and positively oriented, and need not be orthonormal for any metric. -/
def IsFraming (o : Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) : Prop :=
  (Continuous fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) ∧
    ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (F p)
      ((Orientation.euclidean n).toFun 0) = o.toFun p

end Manifold
