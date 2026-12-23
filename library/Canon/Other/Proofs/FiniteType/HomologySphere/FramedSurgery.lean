import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery

/-!
# Surgery on framed links in an oriented 3-manifold

A framed link in a 3-manifold is given by disjoint oriented tubes about its components, the
framing of a component being the longitude `z ↦ τ (z, 1)` of its tube. Surgery puts in new solid
tori whose meridians are these longitudes.
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N] {ι : Type*}

/-- The core circle of a tube, as a set. -/
def coreCircle (τ : Circle × ℂ → M) : Set M := Set.range fun z : Circle => τ (z, 0)

/-- A framed link in an oriented 3-manifold: a finite family of oriented tubes with disjoint
images, one about each component; the framing of a component is the longitude `z ↦ τ i (z, 1)`
of its tube.

-/
structure IsFramedLinkTubes (o : ManifoldOrientation J M) (τ : ι → Circle × ℂ → M) : Prop where
  /-- Each map is an oriented tube about its core. -/
  tube : ∀ i, IsOrientedTube o (coreCircle (τ i)) (τ i)
  /-- The tubes are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (Set.range (τ i)) (Set.range (τ j))
  /-- There are finitely many components. -/
  finite : Finite ι

/-- The exchange of the two circles of a punctured solid torus: `(z, r u) ↦ (u, r z)` for `r > 0`
and `z`, `u` on the unit circle. -/
def exchangeCircles (p : Circle × ℂ) : Circle × ℂ :=
  (Circle.exp p.2.arg, (‖p.2‖ : ℂ) * p.1)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
/-- A manifold without boundary has no boundary point. -/
theorem not_isBoundaryPoint [BoundarylessManifold J M] (p : M) : ¬ J.IsBoundaryPoint p :=
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).1 BoundarylessManifold.isInteriorPoint

/-- The maps `σ i` and `ψ` exhibit `N` as the result of surgery on the framed link with tubes
`τ i` in `M`: `ψ` carries the complement of the components diffeomorphically and preserving
orientation onto the complement of the new cores, and the new open solid torus `σ i` has the
longitude of `τ i` as meridian.
-/
structure IsFramedSurgeryGluing (o : ManifoldOrientation J M)
    (o' : ManifoldOrientation J' N) (τ : ι → Circle × ℂ → M) (σ : ι → Circle × ℂ → N)
    (ψ : M → N) : Prop where
  /-- The link is given by tubes. -/
  link : IsFramedLinkTubes o τ
  newTube_isOpenEmbedding : ∀ i, IsOpenEmbedding (σ i)
  newTube_isLocalDiffeomorph : ∀ i,
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J' ∞ (σ i)
  newTube_disjoint : Pairwise fun i j => Disjoint (coreCircle (σ i)) (coreCircle (σ j))
  contMDiffOn : ContMDiffOn J J' ∞ ψ (⋃ i, coreCircle (τ i))ᶜ
  injOn : Set.InjOn ψ (⋃ i, coreCircle (τ i))ᶜ
  image_compl : ψ '' (⋃ i, coreCircle (τ i))ᶜ = (⋃ i, coreCircle (σ i))ᶜ
  orientation : ∀ p, (∀ i, p ∉ coreCircle (τ i)) → PreservesOrientation
    (differential J J' ψ p).toLinearMap (o.orient p) (o'.orient (ψ p))
  gluing : ∀ (i : ι) (z : Circle) (x : ℂ), x ≠ 0 →
    ψ (τ i (z, x)) = σ i (exchangeCircles (z, x))
  /-- At the boundary points `ψ` is open; at the interior points it is so by the inverse function
  theorem, so that its inverse is smooth. On manifolds without boundary this holds by itself. -/
  nhds_le_map : ∀ p, (∀ i, p ∉ coreCircle (τ i)) → J.IsBoundaryPoint p → 𝓝 (ψ p) ≤ (𝓝 p).map ψ :=
    by exact fun p _ h => absurd h (not_isBoundaryPoint p)

/-- The oriented manifold `N` is the result of surgery on the framed link given by the tubes `τ i`
in the oriented manifold `M`: the longitudes of the tubes become meridians of new solid tori.

-/
def IsFramedSurgery (o : ManifoldOrientation J M) (o' : ManifoldOrientation J' N)
    (τ : ι → Circle × ℂ → M) : Prop :=
  ∃ σ ψ, IsFramedSurgeryGluing o o' τ σ ψ

/-- A framed link is unit-framed when the framing of every component is `+1` or `-1`: turning
the longitude back by that many meridians gives a Seifert-framed tube.
-/
def IsUnitFramed (o : ManifoldOrientation J M) (τ : ι → Circle × ℂ → M) : Prop :=
  ∀ i, ∃ ε : ℤˣ, IsSeifertFramedTube o (coreCircle (τ i))
    fun p => τ i (p.1, p.2 * ((p.1 ^ (-(ε : ℤ)) : Circle) : ℂ))

end Canon
