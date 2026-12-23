import Canon.Other.Proofs.Floer.Heegaard.CurveSystem

/-!
# Generators, domains, admissible and nice curve systems
-/

open Set
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} (H : CurveSystem S m k)

/-- A generator of the Heegaard Floer chain complex: a point on each alpha curve such that, for
some bijection `σ` between alpha and beta curves, the point on the `i`-th alpha curve also lies on
the beta curve `σ i`.


-/
@[ext]
structure Generator where
  /-- The point on the given alpha curve. -/
  point : Fin m → S
  exists_perm : ∃ σ : Equiv.Perm (Fin m), ∀ i, point i ∈ H.alpha i ∩ H.beta (σ i)

open scoped Classical in
/-- The 0-chain of a generator: one at each of its points and zero elsewhere. -/
noncomputable def Generator.indicator {H : CurveSystem S m k} (x : H.Generator) (p : S) : ℤ :=
  if p ∈ range x.point then 1 else 0

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : ManifoldOrientation (𝓡 2) S)

/-- `φ` is an element of `π₂⁰(x, y)`, a domain from `x` to `y` that avoids the base points:
`∂(∂φ|α) = y - x`, and `φ` has coefficient zero at every base point.


-/
structure IsBasepointFreeDomain (x y : H.Generator) (φ : H.Chain) : Prop where
  boundary : ∀ p ∈ H.crossings, H.alphaVertexBoundary o φ p = y.indicator p - x.indicator p
  base : ∀ i, H.mult φ (H.base i) = 0

/-- A periodic domain: a 2-chain with `∂(∂φ|α) = 0` and coefficient zero at every base point. -/
def IsPeriodicDomain (φ : H.Chain) : Prop :=
  (∀ p ∈ H.crossings, H.alphaVertexBoundary o φ p = 0) ∧ ∀ i, H.mult φ (H.base i) = 0

/-- The curve system is admissible: the only periodic domain with no negative coefficient is zero.


-/
def IsAdmissible : Prop :=
  ∀ φ : H.Chain, H.IsPeriodicDomain o φ → (∀ R, 0 ≤ φ R) → φ = 0

/-- The region `R` is a `2n`-gon: it is an open disc with compact closure and has `2n` corners. A
region is a component of the complement of all curves, so it contains no half of an arc at a
crossing: each quadrant at a crossing that lies in it is a right-angled corner of its own. The
closure is compact of itself when the surface is closed; on an open surface the clause keeps out
unbounded regions such as half-strips.


-/
def IsPolygonRegion (n : ℕ) (R : H.Region) : Prop :=
  Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    IsCompact (closure (H.regionSet R)) ∧
    ∑ᶠ p ∈ H.crossings, H.cornerSum o (H.regionChain R) p = 2 * n

/-- The curve system is nice: every region without a base point is a bigon or a square.


-/
def IsNice : Prop :=
  ∀ R : H.Region, (∀ i, H.base i ∉ H.regionSet R) →
    H.IsPolygonRegion o 1 R ∨ H.IsPolygonRegion o 2 R

end Canon.Floer.Heegaard.CurveSystem
