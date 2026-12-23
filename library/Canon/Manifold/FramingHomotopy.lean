/-
Homotopy of framings of an oriented manifold.
-/
import Canon.Manifold.Framing
import Mathlib.Topology.UnitInterval

/-!
# Homotopic framings

Two framings of an oriented manifold are homotopic when one can be deformed into the other
through framings. Invariants of framed manifolds, such as Kuperberg's invariant for Hopf algebras
which need not be involutory, depend on a framing through its homotopy class only.

## Main definitions

* `Manifold.FramingHomotopic o F₀ F₁`: the framings `F₀` and `F₁` of the manifold with
  orientation `o` are homotopic.
-/

open scoped Manifold

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The framings `F₀` and `F₁` of the manifold `M` with orientation `o` are *homotopic*: there
is a family `G t` of framings of `M` for `o`, indexed by the unit interval, with `G 0 = F₀` and
`G 1 = F₁`, which is continuous in the sense that `(t, p, v) ↦ (p, G t p v)` is a continuous
map from `[0, 1] × M × ℝⁿ` to the tangent bundle of `M`. In particular `F₀` and `F₁` are
framings for `o`.

See more: kuperberg-noninvolutory-hopf p.4
See more: kuperberg-noninvolutory-hopf p.1 -/
def FramingHomotopic (o : Orientation I M)
    (F₀ F₁ : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) : Prop :=
  ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
    (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
    (∀ t, IsFraming o (G t)) ∧ G 0 = F₀ ∧ G 1 = F₁

end Manifold
