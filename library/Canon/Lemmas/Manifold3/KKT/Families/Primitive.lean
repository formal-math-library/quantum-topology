/-
Primitives of differences of propagators.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Manifold.Propagator

/-!
# Primitives of differences of propagators

Two propagators `η₀`, `η₁` for one framing differ by a closed form with vanishing boundary values.
A primitive of `η₁ - η₀` that vanishes on the boundary gives a family of propagators from `η₀` to
`η₁`.

## Main definitions

* `Manifold3.KKT.VanishesOnFaces μ Q dom depth`: a one-form pulled back by a polar map extends
  smoothly and vanishes on the tangent vectors of the faces.
* `Manifold3.KKT.IsPrimitive e r η₀ η₁ μ`: `μ` is such a primitive.

This file contains auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The one-form `μ` pulled back by `Q` extends smoothly from the points of `dom` where all
depths are positive to `dom`, and where a depth vanishes it is zero on the kernel of that
depth. -/
def VanishesOnFaces {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ)
    (Q : P → M × M) (dom : Set P) (depth : Fin k → P →L[ℝ] ℝ) : Prop :=
  ∃ F : P → P [⋀^Fin 1]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F dom ∧
    (∀ q ∈ dom, (∀ i, 0 < depth i q) →
      F q = (μ (Q q)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q)) ∧
    ∀ i, ∀ q ∈ dom, depth i q = 0 → ∀ a : P, depth i a = 0 → F q ![a] = 0

/-- The one-form `μ` is a primitive of `η₁ - η₀` on the pairs of distinct points other than
`∞ = e 0`, antisymmetric under the exchange of the points and vanishing on the faces read by the
four polar maps of `Manifold.IsPropagator`. -/
structure IsPrimitive (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (η₀ η₁ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- The primitive is smooth. -/
  smooth : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} μ
  /-- Its exterior derivative is the difference. -/
  deriv : ∀ p : M × M, p.1 ≠ p.2 → p.1 ≠ e 0 → p.2 ≠ e 0 →
    Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ p = η₁ p - η₀ p
  /-- It is antisymmetric. -/
  antisymm : ∀ x y : M, x ≠ y → x ≠ e 0 → y ≠ e 0 → ∀ a b : EuclideanSpace ℝ (Fin 3),
    μ (y, x) ![(b, a)] = -μ (x, y) ![(a, b)]
  /-- It vanishes on the diagonal. -/
  diagonal : ∀ x₀ : M, VanishesOnFaces μ
    (fun q => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1,
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2))
    (polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0})
    (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3))))
  /-- It vanishes where the first point tends to infinity. -/
  firstInfinity : ∀ x₀ : M, VanishesOnFaces μ
    (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2))
    {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}
    (firstDepth _)
  /-- It vanishes where both points tend to infinity. -/
  infinity : VanishesOnFaces μ
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
      ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}
    (twoDepths _)
  /-- It vanishes where both points tend to infinity, the first one faster. -/
  fasterInfinity : VanishesOnFaces μ
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
      ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}
    (twoDepths _)

end Manifold3.KKT

end
