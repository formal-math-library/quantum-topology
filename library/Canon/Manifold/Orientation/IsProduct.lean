/-
Oriented manifolds given as the product of two oriented manifolds.
-/
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Oriented products

The product `S × N` of two oriented manifolds is an oriented manifold, modelled on the product of
the two models, with the product orientation (`Manifold.Orientation.prod`).  A manifold `M` with
charts of its own, for instance a 3-manifold charted over `ℝ³`, is the product of `S` and `N`
when it comes with a diffeomorphism onto `S × N`; an orientation of `M` is then the product
orientation when that diffeomorphism carries it to the product orientation.  Such is the
oriented 3-manifold `Σ × S¹`, the product of an oriented surface and the circle.

## Main definitions

* `Manifold.Orientation.IsProduct o oS oN φ`: the map `φ : M → S × N` exhibits the manifold `M`
  with the orientation `o` as the oriented product of `S` with `oS` and `N` with `oN`.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold K ∞ N]

/-- The map `φ : M → S × N` exhibits the oriented smooth manifold `M` as the **oriented product**
of the oriented smooth manifolds `S` and `N`: `φ` is a diffeomorphism of `M` onto the product
manifold `S × N`, and it carries the orientation `o` of `M` to the product of the orientation
`oS` of `S` and the orientation `oN` of `N`, the factor `S` first.  This is how a manifold with
charts of its own, such as a 3-manifold charted over `ℝ³`, is the product `Σ × S¹` of an oriented
surface and the circle.

See more: marche-santharoubane-asymptotics p.2
Convention: the product is given through a diffeomorphism `φ` onto `S × N`, since `M` has charts of its own; the product orientation takes the factor `S` first, and `o` is the only orientation of `M` that `φ` carries to it. -/
def Orientation.IsProduct (o : Orientation I M) (oS : Orientation J S) (oN : Orientation K N)
    (φ : M → S × N) : Prop :=
  (∃ ψ : M ≃ₘ^∞⟮I, J.prod K⟯ S × N, ⇑ψ = φ) ∧ o.Preserves (oS.prod oN) φ

end Manifold
