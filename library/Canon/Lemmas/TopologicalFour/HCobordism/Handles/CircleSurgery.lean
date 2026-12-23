/-
Surgery on finitely many circles in a four-manifold, as a relation.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Surgery on circles in four-manifolds

Surgery of a four-manifold `W` on disjoint circles removes their tubes `Circle × ℝ³` and puts in
copies of `ℂ × S²`, the point `(r u, v)`, `r > 0`, being the point `(u, r v)` of the tube.  As
the surgered manifold `X` is determined only up to diffeomorphism, this is a relation: a map
`i : X → W` identifies the complement of the belt spheres `0 × S²` with that of the cores.

## Main definitions and results

* `TopologicalFour.HCobordism.IsCircleSurgery τ σ i`: the relation, orientations included.
* `TopologicalFour.HCobordism.beltSet σ`, `coreSet τ`: the spheres and the circles, compact.
* `TopologicalFour.HCobordism.IsCircleSurgery.handle_notMem_beltSet`: handles miss other belts.
-/

open scoped Manifold ContDiff
open Set Function Metric

noncomputable section

namespace TopologicalFour.HCobordism

/-- The model of a tube round a circle. -/
abbrev TubeModel : Type :=
  Circle × EuclideanSpace ℝ (Fin 3)

/-- The model of the handle of a surgery on a circle. -/
abbrev HandleModel : Type :=
  ℂ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {ι : Type*}

/-- The circles of a family of tubes. -/
def coreSet (τ : ι → TubeModel → W) : Set W :=
  ⋃ j, τ j '' (univ ×ˢ {0})

/-- The belt spheres of a family of handles. -/
def beltSet (σ : ι → HandleModel → X) : Set X :=
  ⋃ j, σ j '' ({0} ×ˢ univ)

/-- The oriented manifold `(X, o')` is the surgery of `(W, o)` on the circles of the tubes `τ`:
it has the handles `σ`, and `i` is an orientation-preserving diffeomorphism of the complement of
their belts onto the complement of the circles, which carries `σ j (r u, v)` to `τ j (u, r v)`. -/
structure IsCircleSurgery (o : Manifold.Orientation I W) (o' : Manifold.Orientation I X)
    (τ : ι → TubeModel → W) (σ : ι → HandleModel → X) (i : X → W) : Prop where
  /-- The tubes are local diffeomorphisms. -/
  tube : ∀ j, IsLocalDiffeomorph ((𝓡 1).prod (𝓡 3)) I ∞ (τ j)
  /-- The tubes are injective and disjoint from each other. -/
  tube_eq : ∀ j k p q, τ j p = τ k q → j = k ∧ p = q
  /-- The handles are local diffeomorphisms. -/
  handle : ∀ j, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) I ∞ (σ j)
  /-- The handles are injective and disjoint from each other. -/
  handle_eq : ∀ j k p q, σ j p = σ k q → j = k ∧ p = q
  /-- Off the belts the map is a local diffeomorphism. -/
  localDiffeo : IsLocalDiffeomorphOn I I ∞ i (beltSet σ)ᶜ
  /-- It is a bijection onto the complement of the circles. -/
  bijOn : BijOn i (beltSet σ)ᶜ (coreSet τ)ᶜ
  /-- It preserves orientation. -/
  preservesAt : ∀ x ∉ beltSet σ, o'.PreservesAt o i x
  /-- The seam: the point `(r u, v)` of a handle is the point `(u, r v)` of the tube. -/
  apply_handle : ∀ j (u : Circle) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r →
    i (σ j (r • (u : ℂ), v)) = τ j (u, r • (v : EuclideanSpace ℝ (Fin 3)))

/-- The circles of finitely many tubes are compact. -/
theorem isCompact_coreSet [Finite ι] {τ : ι → TubeModel → W} (hτ : ∀ j, Continuous (τ j)) :
    IsCompact (coreSet τ) :=
  isCompact_iUnion fun j => (isCompact_univ.prod isCompact_singleton).image (hτ j)

/-- The belts of finitely many handles are compact. -/
theorem isCompact_beltSet [Finite ι] {σ : ι → HandleModel → X} (hσ : ∀ j, Continuous (σ j)) :
    IsCompact (beltSet σ) :=
  isCompact_iUnion fun j => (isCompact_singleton.prod isCompact_univ).image (hσ j)

namespace IsCircleSurgery

variable {o : Manifold.Orientation I W} {o' : Manifold.Orientation I X}
  {τ : ι → TubeModel → W} {σ : ι → HandleModel → X} {i : X → W}

/-- A handle meets the belts in its own belt only. -/
theorem handle_notMem_beltSet (h : IsCircleSurgery o o' τ σ i) {j : ι} {p : HandleModel}
    (hp : p.1 ≠ 0) : σ j p ∉ beltSet σ := fun hmem => by
  obtain ⟨k, q, ⟨hq, -⟩, e⟩ := mem_iUnion.1 hmem
  exact hp ((h.handle_eq _ _ _ _ e).2 ▸ hq)

/-- A tube meets the circles in its own circle only. -/
theorem tube_notMem_coreSet (h : IsCircleSurgery o o' τ σ i) {j : ι} {p : TubeModel}
    (hp : p.2 ≠ 0) : τ j p ∉ coreSet τ := fun hmem => by
  obtain ⟨k, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hmem
  exact hp ((h.tube_eq _ _ _ _ e).2 ▸ hq)

end IsCircleSurgery

end TopologicalFour.HCobordism

end
