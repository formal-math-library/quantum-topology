/-
Metrics that are almost geometric, as the long-time flow gives them, and the thick-thin alternative.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Riemannian.Ball

/-!
# Almost geometric metrics

At level `k` a point is thin if at a scale `ρ ≤ 1` the curvature is at least `-ρ⁻²` and the ball
has volume at most `ρ³/(k+1)`.  A metric is almost geometric of level `k`, for constants
`θ, r̄, K`, if its curvature is locally controlled and every point that is not thin at a level
`j ≤ k` has a unit ball of volume at least `θ j` and is almost hyperbolic on the ball of radius
`k + 1`.  The long-time flow with surgery gives such metrics of every level, with universal
constants (Perelman).

## Main results

* `Geometrisation.thick_or_collapse`: a sequence of almost geometric metrics of growing level has
  a subsequence with base points of unit balls of volume bounded below, or one thin at every point
  with levels tending to infinity.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

/-- The sectional curvatures on the set `s` lie in the set `I`. -/
def CurvatureMemOn (s : Set M) (I : Set ℝ) : Prop :=
  ∀ y ∈ s, ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source → ∀ u v,
    LinearIndependent ℝ ![u, v] →
      Riemannian.sectionalCurvature (chartMetric g.inner e) (e y) u v ∈ I

/-- The curvature of `g` is `-1` up to `1/(k+1)` on the ball of radius `k + 1` around `x`, with
the derivatives of order at most `k` up to that as well. -/
def IsHyperbolicNear (k : ℕ) (x : M) : Prop :=
  CurvatureMemOn g (Riemannian.ball g x (k + 1)) (Icc (-1 - 1 / (k + 1)) (-1 + 1 / (k + 1))) ∧
    ∀ y ∈ Riemannian.ball g x (k + 1), ∀ m : ℕ, 1 ≤ m → m ≤ k →
      Riemannian.Global.derivSq g m y ≤ 1 / (k + 1)

variable [MeasurableSpace M] [BorelSpace M]

/-- The point `x` is thin at level `k`: at some scale `ρ ≤ 1` the curvature is at least `-ρ⁻²` and
the volume at most `ρ³/(k+1)`. -/
def IsThinAt (k : ℕ) (x : M) : Prop :=
  ∃ ρ ∈ Ioc (0 : ℝ) 1, CurvatureMemOn g (Riemannian.ball g x ρ) (Ici (-(ρ ^ 2)⁻¹)) ∧
    (Riemannian.volumeMeasure g).real (Riemannian.ball g x ρ) ≤ ρ ^ 3 / (k + 1)

/-- The curvature is locally controlled up to level `k`: a ball of radius `r ≤ r̄ j` on which the
curvature is at least `-r⁻²` and whose volume is at least `r³/(j+1)` bounds the derivatives of
order at most `k` of the curvature on the ball of a quarter of the radius by `K j m · r^{-4-2m}`. -/
def HasLocalControl (k : ℕ) (rbar : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ j ≤ k, ∀ (x : M) (r : ℝ), 0 < r → r ≤ rbar j →
    CurvatureMemOn g (Riemannian.ball g x r) (Ici (-(r ^ 2)⁻¹)) →
    r ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x r) →
    ∀ y ∈ Riemannian.ball g x (r / 4), ∀ m ≤ k,
      Riemannian.Global.derivSq g m y ≤ K j m * (r ^ (4 + 2 * m))⁻¹

/-- The metric `g` is almost geometric of level `k` for the constants `θ`, `r̄`, `K`. -/
def IsAlmostGeometric (θ rbar : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ j ≤ k, ∀ x, IsThinAt g j x ∨
    θ j ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x 1) ∧ IsHyperbolicNear g k x) ∧
  HasLocalControl g k rbar K

/-- **The thick-thin alternative.** A sequence of almost geometric metrics of growing level has a
subsequence with almost hyperbolic base points whose unit balls have volume bounded below, or one
that is thin at every point at levels tending to infinity. -/
theorem thick_or_collapse {θ rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ}
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hg : ∀ k, IsAlmostGeometric (g k) θ rbar K k) :
    (∃ (j : ℕ) (φ : ℕ → ℕ) (x : ℕ → M), StrictMono φ ∧
      ∀ n, θ j ≤ (Riemannian.volumeMeasure (g (φ n))).real (Riemannian.ball (g (φ n)) (x n) 1) ∧
        IsHyperbolicNear (g (φ n)) (φ n) (x n)) ∨
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n x, IsThinAt (g (φ n)) n x := by
  by_cases h : ∀ j, ∀ᶠ k in atTop, ∀ x, IsThinAt (g k) j x
  · exact .inr (Filter.extraction_forall_of_eventually h)
  simp only [not_forall, Filter.not_eventually] at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop (hj.and_eventually (eventually_ge_atTop j))
  have hsel : ∀ n, ∃ x, θ j ≤ (Riemannian.volumeMeasure (g (φ n))).real
      (Riemannian.ball (g (φ n)) x 1) ∧ IsHyperbolicNear (g (φ n)) (φ n) x := fun n => by
    obtain ⟨x, hx⟩ := (hP n).1
    exact ⟨x, ((hg (φ n)).1 j (hP n).2 x).resolve_left hx⟩
  choose x hx using hsel
  exact .inl ⟨j, φ, x, hφ, hx⟩

end Geometrisation
