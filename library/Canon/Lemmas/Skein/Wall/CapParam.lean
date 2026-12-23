/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Skein.Stated

/-!
# Parametrisations of the third tangle of an exchange of states

In the picture `(ψ, f)` of an exchange of states the third tangle is the first one with the two
strands replaced by the cap.  `Skein.KRel.HasCapParam I ψ f c a T₃` says that `T₃` has a
parametrisation which agrees lengthwise with the parametrisation `(c, a)` of the first tangle
away from the part `x₀ ≤ 5/2` of the half-ball of the picture: it is the statement which the
surgery at the cap proves, once when the two strands lie on two arcs and once when they lie on
one arc.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The stated tangle `T₃` has a parametrisation `(c₃, a₃)` which fits the parametrisation
`(c, a)` in the picture `(ψ, f)`: the transversals of `(c₃, a₃)` through points of the part
`x₀ ≤ 5/2` of the half-ball of the picture lie in this part, and at every parameter whose core
point is not in this part and not over the boundary each of the two systems of bands runs along
the other. -/
def HasCapParam (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (T₃ : StatedSurfaceTangle I S) :
    Prop :=
  ∃ (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → S × ℝ) (a₃ : Fin m₃ → ℝ × ℝ → S × ℝ)
    (σ₃ : Fin m₃ → Bool → ℤˣ) (hp₃ : IsTangleParam I (I.boundary S) c₃ a₃),
    T₃ = StatedTangle.ofParam hp₃ σ₃ ∧
    (∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      Sum.elim c₃ a₃ x (s, t) ∈
        Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
      Sum.elim c₃ a₃ x (s, t') ∈
        Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})) ∧
    (∀ x, ∀ s ∈ coreDom (n := n) (m := m) x,
      core c a x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
      (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c₃ a₃ x s) ∧
    ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
      core c₃ a₃ x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
      (core c₃ a₃ x s).1 ∉ I.boundary S → RunsAlongAt c₃ a₃ c a x s

end Skein.KRel
