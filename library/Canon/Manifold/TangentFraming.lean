/-
Framings of manifolds: trivialisations of the tangent bundle.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Framings of manifolds

Let `M` be a manifold of dimension `n`, modelled on a model with corners whose vector space is
`ℝⁿ = EuclideanSpace ℝ (Fin n)`.  A framing of `M` is a trivialisation of its tangent bundle: an
identification of every tangent space with `ℝⁿ` that varies continuously with the point.  No
orientation of `M` is part of the data; the framings of an oriented manifold that are
compatible with its orientation are those of `Canon.Manifold.Framing`.  The trivialisations of
a stabilised tangent bundle `TM ⊕ ℝᵏ`, the `(n + k)`-framings of `M`, are not treated here.

Here a trivialisation is a family `F` of linear isomorphisms `F p : ℝⁿ ≃ T_p M`: the `i`-th
vector field of the framing is `p ↦ F p eᵢ`, and `(F p).symm v` is the column of the coordinates
of a tangent vector `v` at `p` in the frame.  Both `(p, v) ↦ F p v` and `v ↦ (F p).symm v`, for
`v` a tangent vector at `p`, are asked to be continuous.  A smooth isomorphism of vector bundles
is therefore a framing; conversely a framing of a σ-compact Hausdorff smooth manifold can be
deformed through framings into a smooth one, as the tests show.

## Main definitions

* `Manifold.IsTangentFraming F`: the family `F` is a framing of `M`.
-/

open scoped Manifold

namespace Manifold

/-- The family `F` of linear isomorphisms `F p : ℝⁿ ≃ T_p M` is a *framing* of the manifold
`M`, a trivialisation of its tangent bundle: the map `(p, v) ↦ (p, F p v)` from `M × ℝⁿ`, the
trivial bundle with fibre `ℝⁿ`, to the tangent bundle of `M` is continuous, and so is its
inverse, which sends a tangent vector `x` at `p` to `(p, (F p).symm x)`.  The two maps are
inverse isomorphisms of vector bundles over `M`.

The `n` vector fields `p ↦ F p eᵢ`, for the standard basis `e₀, …, eₙ₋₁` of `ℝⁿ`, are then
continuous; by the type of `F` they form at every point a basis of the tangent space.

See more: lurie-classification-tft-cobordism-hypothesis p.14
Convention: an isomorphism of vector bundles is taken in the topological sense, linear on fibres and continuous in both directions, and no orientation is given; on a σ-compact Hausdorff smooth manifold every such framing is joined through framings to a smooth one, so the two readings agree up to homotopy. The n-framing of a stabilised tangent bundle is a different notion. -/
def IsTangentFraming {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) : Prop :=
  (Continuous fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) ∧
    Continuous fun x : TangentBundle I M => (x.proj, (F x.proj).symm x.2)

end Manifold
