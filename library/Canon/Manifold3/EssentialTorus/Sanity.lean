/-
Tests for essential tori: examples, non-examples and first properties.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Manifold3.EssentialTorus
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.EssentialSurface
import Canon.Knot.Exterior
import Canon.Knot.Exterior.Sanity
import Canon.Lemmas.Manifold3.EquatorTorus
import Canon.Lemmas.Manifold3.HoledTorusManifold
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.OpenHoledTorus
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Manifold3.TorusEnd
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Manifold3.BicollarNhd

/-!
# Tests for `Manifold3.IsEssentialTorus`

## Examples and non-examples

* `isEssentialTorus_torus3`: the torus `T² × {1}` of the 3-torus `T² × S¹` is essential.
* `isEssentialTorus_holedTorus_prod_circle`: in the product of a one-holed torus with the circle,
  a compact 3-manifold with boundary a torus, the vertical torus over a meridian is essential.
* `isEssentialTorus_openHoledTorus_prod_circle`: an essential torus in an open manifold.  In the
  interior of the previous manifold, the product of the torus minus a closed square with the
  circle, which is not compact (`not_compactSpace_openHoledTorus_prod_circle`), the vertical
  torus over a meridian is still essential: it is not parallel to the end.
* `not_isEssentialTorus_torus_prod_real`: ends count as boundary.  The level torus `T² × {0}` of
  the open manifold `T² × ℝ` is incompressible and there is no boundary
  (`isIncompressible_level_torus_prod_real`), but it is parallel to an end, so it is not
  essential, as in the compact `T² × [0, 1]` (`not_isEssentialTorus_thickenedTorus`).
* `not_isEssentialTorus_peripheral`: the open complement of a knot.  For every tube around a knot
  in a Hausdorff space, the peripheral torus, the boundary torus of the tube, is not essential in
  the complement of the knot: it is parallel to the end at the knot.
* `not_isEssentialTorus_thickenedTorus`: the middle torus `T² × {1 / 2}` of `T² × [0, 1]` is
  incompressible but parallel to the boundary, so it is not essential.
* `not_isEssentialTorus_thickenedTorus_end`: the end `T² × {0}` of `T² × [0, 1]`, a boundary
  component, is not essential.
* `not_isEssentialTorus_standardTorus`: the standard torus of the open solid torus `ℂ × S¹` (the
  complement of the unknot) is compressible, so it is not essential.
* `not_isEssentialTorus_equator_prod_circle`: in the closed manifold `S² × S¹` the torus over the
  equator is parallel neither to a boundary nor to an end, but a hemisphere compresses it, so it
  is not essential.
* `not_isEssentialTorus_innerTorus`: the torus of radius `1 / 2` in the solid torus `D² × S¹` (the
  exterior of the unknot) is not essential.
* `not_isEssentialTorus_torus_prod_complex`: the torus `T² × {0}` of `T² × ℂ` has codimension two
  and no product neighbourhood, so it is not essential, although it is a retract.
* `not_isEssentialTorus_torus3_sum_line`: the disjoint union of the 3-torus and a line is not a
  3-manifold, so the torus `T² × {1}` of the 3-torus is not essential there.
* `not_isEssentialTorus_empty`, `not_isEssentialTorus_univ`: the empty set and the whole space are
  not essential tori.

## Properties

* an essential torus is homeomorphic to `Circle × Circle`, compact, connected, non-empty, with
  empty interior, and two-sided;
* the ambient space of an essential torus is a 3-manifold
  (`IsEssentialTorus.isTopologicalManifold`), as incompressibility asks;
* it misses the boundary `TopManifold.boundary 3 M` of the ambient space, and a torus inside the
  boundary is not essential; in a 3-manifold a torus with a product neighbourhood always misses
  the boundary and is a surface, so it is essential as soon as it satisfies the loop condition
  and is parallel neither to the boundary nor to an end (`isEssentialTorus_iff_collar`);
* it is not parallel to an end: no closed product `T² × [0, ∞)` starts at it
  (`IsEssentialTorus.not_exists_isClosedEmbedding`); a compact space has no such product, so
  there the definition is the one of the sources: a torus embedded in the interior that is
  incompressible and not boundary parallel (`isEssentialTorus_iff_of_compactSpace`);
* the loop condition may be read on homotopy classes: for a torus with a product neighbourhood,
  the boundary circle of a disc bounds a disc in the torus exactly when it is null-homotopic there
  (`isEssentialTorus_iff_collar_nullHomotopic`);
* it is incompressible, boundary incompressible and not boundary parallel, the three conditions
  asked of an essential surface that is neither a sphere nor a disc, and the definition is
  equivalent to the one that lists all three, with the ends counted as boundary
  (`isEssentialTorus_iff_isBoundaryIncompressible`);
* when the boundary of the ambient space is a known set `B`, the definition reads: a torus with a
  product neighbourhood that misses `B`, is incompressible and is parallel neither into `B` nor
  to an end (`isEssentialTorus_iff_of_boundary_eq`);
* in the exterior of a tube in the 3-sphere, which is compact (`compactSpace_exterior`) and whose
  boundary is the boundary torus of the tube, the definition reads as in the source: a torus is
  essential if and only if it is incompressible and there is no embedded `T × [0, 1]` with
  `T × {0} = T` and `T × {1}` the boundary torus (`isEssentialTorus_exterior_iff`, for every
  exterior `Knot.IsExterior K E`); such an exterior is a 3-manifold
  (`isTopologicalManifold_exterior`), so there the essential tori are the tori with a product
  neighbourhood that satisfy the loop condition and are not boundary parallel
  (`isEssentialTorus_exterior_iff_isLoopIncompressible`);
* it is a properly embedded surface, and the essential tori are the essential surfaces, in the
  sense of `Manifold3.IsEssentialSurface`, of a 3-manifold that are tori in the interior and are
  parallel neither to the boundary nor to an end (`isEssentialTorus_iff_isEssentialSurface`);
* the notion is invariant under homeomorphisms.
-/

namespace Manifold3

open Topology

section Properties

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {T : Set M}

/-- An essential torus is incompressible. -/
theorem IsEssentialTorus.isIncompressible (h : IsEssentialTorus T) : IsIncompressible T :=
  h.2.2.1

/-- The ambient space of an essential torus is a 3-manifold: incompressibility carries this
setting. -/
theorem IsEssentialTorus.isTopologicalManifold (h : IsEssentialTorus T) :
    TopManifold.IsTopologicalManifold 3 M :=
  h.isIncompressible.isSurfaceIn.isTopologicalManifold

/-- An essential torus satisfies the loop condition: the boundary circle of every embedded disc
that meets it exactly along that circle bounds a disc in the torus. -/
theorem IsEssentialTorus.isLoopIncompressible (h : IsEssentialTorus T) : IsLoopIncompressible T :=
  h.isIncompressible.isLoopIncompressible

/-- An essential torus is not boundary parallel. -/
theorem IsEssentialTorus.not_isBoundaryParallel (h : IsEssentialTorus T) :
    ¬ IsBoundaryParallel T :=
  h.2.2.2.1

/-- An essential torus is not parallel to an end: it is not the first level of a closed product
`T² × [0, ∞)` in the ambient space. -/
theorem IsEssentialTorus.not_exists_isClosedEmbedding (h : IsEssentialTorus T) :
    ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T :=
  h.2.2.2.2

/-- An essential torus lies in the interior: it misses the boundary of the ambient space. -/
theorem IsEssentialTorus.disjoint_boundary (h : IsEssentialTorus T) :
    Disjoint T (TopManifold.boundary 3 M) :=
  h.2.1

/-- A torus that is the middle level of a product neighbourhood is homeomorphic to the standard
torus `Circle × Circle`. -/
theorem nonempty_homeomorph_of_collar
    (hc : ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) :
    Nonempty (T ≃ₜ Circle × Circle) := by
  obtain ⟨c, hc, hT⟩ := hc
  have he : IsEmbedding fun x : Circle × Circle => c (x, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hr : Set.range (fun x : Circle × Circle => c (x, 0)) = T := by
    rw [← hT, TorusSlice.image_level_zero]
  exact ⟨((he.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

/-- A torus that is the middle level of a product neighbourhood lies in the interior: the points
of the neighbourhood have charts into `ℝ³`, so they are not boundary points.  In a 3-manifold it
is a surface without boundary, and it is not a sphere, a projective plane or a disc, so for it
incompressibility is the loop condition alone.  Hence the essential tori are the tori with a
product neighbourhood in a 3-manifold that satisfy the loop condition and are parallel neither
to the boundary nor to an end. -/
theorem isEssentialTorus_iff_collar :
    IsEssentialTorus T ↔
      TopManifold.IsTopologicalManifold 3 M ∧
        (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        IsLoopIncompressible T ∧ ¬ IsBoundaryParallel T ∧
        ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T :=
  ⟨fun h => ⟨h.isTopologicalManifold, h.1, h.isLoopIncompressible, h.not_isBoundaryParallel,
    h.not_exists_isClosedEmbedding⟩,
    fun h => ⟨h.2.1, TorusBoundary.disjoint_boundary_of_collar h.2.1,
      h.2.2.1.isIncompressible_of_torus h.1 (nonempty_homeomorph_of_collar h.2.1), h.2.2.2⟩⟩

/-- On a torus the loop condition may be read on homotopy classes.  A torus that is the middle
level of a product neighbourhood in a 3-manifold is essential exactly when it is parallel
neither to the boundary nor to an end and, for every embedded closed disc of `M` that meets it
exactly along the boundary circle, the boundary loop extends to a continuous map of the disc
into the torus, that is, it is null-homotopic in the torus: on a torus a null-homotopic simple
closed curve bounds a disc. -/
theorem isEssentialTorus_iff_collar_nullHomotopic :
    IsEssentialTorus T ↔
      TopManifold.IsTopologicalManifold 3 M ∧
        (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        (∀ d : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding d →
          d ⁻¹' T = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} →
          ∃ g : Metric.closedBall (0 : ℂ) 1 → M, Continuous g ∧ Set.range g ⊆ T ∧
            ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z) ∧
        ¬ IsBoundaryParallel T ∧
        ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T :=
  ⟨fun h => ⟨h.isTopologicalManifold, h.1, h.isLoopIncompressible.isLoopContractible,
    h.not_isBoundaryParallel, h.not_exists_isClosedEmbedding⟩,
    fun h => ⟨h.2.1, TorusBoundary.disjoint_boundary_of_collar h.2.1,
      IsLoopContractible.isIncompressible_of_torus h.2.2.1 h.1
        (nonempty_homeomorph_of_collar h.2.1), h.2.2.2⟩⟩

/-- A torus that lies in the boundary, such as a boundary component, is not essential. -/
theorem not_isEssentialTorus_of_subset_boundary (hT : T ⊆ TopManifold.boundary 3 M) :
    ¬ IsEssentialTorus T := fun h => by
  obtain ⟨c, -, hc⟩ := h.1
  have hx : c ((1, 1), 0) ∈ T := hc ▸ ⟨((1, 1), 0), rfl, rfl⟩
  exact Set.disjoint_left.1 h.disjoint_boundary hx (hT hx)

/-- An essential torus is boundary incompressible: it has no arc with end points on the
boundary.  With the two properties above this is the full list of conditions asked of an
essential surface other than a sphere or a disc. -/
theorem IsEssentialTorus.isBoundaryIncompressible (h : IsEssentialTorus T) :
    IsBoundaryIncompressible T :=
  isBoundaryIncompressible_of_disjoint h.disjoint_boundary

/-- The definition with the full list of conditions asked of an essential surface that is
neither a sphere nor a disc: a torus embedded in the interior is essential exactly when it is
incompressible, boundary incompressible and parallel neither to the boundary nor to an end. -/
theorem isEssentialTorus_iff_isBoundaryIncompressible :
    IsEssentialTorus T ↔
      (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        Disjoint T (TopManifold.boundary 3 M) ∧ IsIncompressible T ∧
          IsBoundaryIncompressible T ∧ ¬ IsBoundaryParallel T ∧
          ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T :=
  ⟨fun h => ⟨h.1, h.disjoint_boundary, h.isIncompressible, h.isBoundaryIncompressible,
    h.not_isBoundaryParallel, h.not_exists_isClosedEmbedding⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩⟩

/-- **Compact manifolds, the setting of the sources.**  A compact space has no end: it contains
no closed product `T² × [0, ∞)`.  There the definition is the usual one: a torus embedded in the
interior is essential exactly when it is incompressible and not boundary parallel. -/
theorem isEssentialTorus_iff_of_compactSpace [CompactSpace M] :
    IsEssentialTorus T ↔
      (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        Disjoint T (TopManifold.boundary 3 M) ∧ IsIncompressible T ∧ ¬ IsBoundaryParallel T :=
  ⟨fun h => ⟨h.1, h.disjoint_boundary, h.isIncompressible, h.not_isBoundaryParallel⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
      TorusEnd.not_exists_isClosedEmbedding_of_compactSpace T⟩⟩

/-- The definition in terms of a known boundary.  If the boundary of the ambient space is the
set `B`, then the essential tori are the tori with a product neighbourhood that miss `B`, are
incompressible, are not parallel into `B` (no embedded product `T × [0, 1]` starts at `T` and
ends in `B`) and are not parallel to an end. -/
theorem isEssentialTorus_iff_of_boundary_eq {B : Set M} (hB : TopManifold.boundary 3 M = B) :
    IsEssentialTorus T ↔
      (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        Disjoint T B ∧ IsIncompressible T ∧
          (¬ ∃ h : T × unitInterval → M, IsEmbedding h ∧ (∀ s : T, h (s, 0) = s) ∧
            ∀ s : T, h (s, 1) ∈ B) ∧
          ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T := by
  subst hB
  constructor
  · intro h
    refine ⟨h.1, h.disjoint_boundary, h.isIncompressible, ?_, h.not_exists_isClosedEmbedding⟩
    rintro ⟨g, hg, h0, h1⟩
    exact h.not_isBoundaryParallel ⟨g, hg, h0, h1,
      fun s hs => ((Set.disjoint_left.1 h.disjoint_boundary) s.2 hs).elim⟩
  · rintro ⟨hc, hd, hi, hp, he⟩
    refine ⟨hc, hd, hi, ?_, he⟩
    rintro ⟨g, hg, h0, h1, -⟩
    exact hp ⟨g, hg, h0, h1⟩

/-- An exterior of a knot of the 3-sphere, the complement of an open regular neighbourhood, is
compact: it is a closed subset of the sphere.  So it has no end, and in it the definition is the
one of the sources (`isEssentialTorus_iff_of_compactSpace`). -/
theorem compactSpace_exterior
    {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : Knot.IsExterior K E) :
    CompactSpace ↥E := by
  obtain ⟨ν, hν, -, rfl⟩ := hE
  exact isCompact_iff_compactSpace.1
    (hν.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl.isCompact

/-- **The notion in a knot exterior, in the words of the source.**  Let `E` be an exterior of a
knot `K` of the 3-sphere, the complement of an open regular neighbourhood of `K`; its boundary
`TopManifold.boundary 3 E` is the boundary torus of the neighbourhood.  A torus `T` with a
product neighbourhood in `E` is essential if and only if it is incompressible and there is no
embedded product `T × [0, 1]` in `E` with `T × {0} = T` and `T × {1} = ∂E`. -/
theorem isEssentialTorus_exterior_iff
    {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : Knot.IsExterior K E)
    (T : Set ↥E) :
    IsEssentialTorus T ↔
      (∃ c : (Circle × Circle) × ℝ → ↥E, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        IsIncompressible T ∧
          ¬ ∃ h : T × unitInterval → ↥E, IsEmbedding h ∧ (∀ s : T, h (s, 0) = s) ∧
            Set.range (fun s : T => h (s, 1)) = TopManifold.boundary 3 ↥E := by
  have hcpt := compactSpace_exterior hE
  obtain ⟨ν₀, hν₀, -, rfl⟩ := hE
  have hν : IsEmbedding fun p : Circle × Metric.closedBall (0 : ℂ) 2 => ν₀ (p.1, (p.2 : ℂ)) :=
    hν₀.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hset : ν₀ '' {p | ‖p.2‖ < 1} =
      (fun p : Circle × Metric.closedBall (0 : ℂ) 2 => ν₀ (p.1, (p.2 : ℂ))) ''
        {p | ‖(p.2 : ℂ)‖ < 1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖p.2‖ < 1 := hp
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (by linarith)⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
  revert T hcpt
  rw [hset]
  intro hcpt T
  have hB := TubeExterior.boundary_exterior hν
  constructor
  · intro h
    refine ⟨h.1, h.isIncompressible, ?_⟩
    rintro ⟨g, hg, h0, h1⟩
    refine h.not_isBoundaryParallel ⟨g, hg, h0, fun s => ?_,
      fun s hs => ((Set.disjoint_left.1 h.disjoint_boundary) s.2 hs).elim⟩
    rw [← h1]
    exact ⟨s, rfl⟩
  · rintro ⟨⟨c, hc, hT⟩, hi, hp⟩
    refine isEssentialTorus_iff_of_compactSpace.2
      ⟨⟨c, hc, hT⟩, TorusBoundary.disjoint_boundary_of_collar ⟨c, hc, hT⟩, hi, ?_⟩
    rintro ⟨g, hg, h0, h1, -⟩
    obtain ⟨e, he, hrange⟩ := TubeExterior.exists_isEmbedding_range_eq hν
    refine hp ⟨g, hg, h0, ?_⟩
    rw [hB, ← hrange]
    refine TorusBoundary.range_end_eq he hc.isEmbedding hT hg fun s => ?_
    rw [hrange, ← hB]
    exact h1 s

/-- **The setting of the source.**  An exterior of a knot of the 3-sphere, the complement of an
open regular neighbourhood of the knot, is a 3-manifold with boundary: the setting that
incompressibility asks for holds in the knot exteriors of the sources. -/
theorem isTopologicalManifold_exterior
    {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : Knot.IsExterior K E) :
    TopManifold.IsTopologicalManifold 3 ↥E :=
  ⟨inferInstance, inferInstance, fun x =>
    (hE.exists_chart_or_mem_boundary x).imp_right fun hx => ⟨inferInstance, hx⟩⟩

/-- In an exterior of a knot of the 3-sphere the setting is automatic: a torus with a product
neighbourhood in the exterior is essential if and only if it satisfies the loop condition and
is not boundary parallel. -/
theorem isEssentialTorus_exterior_iff_isLoopIncompressible
    {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : Knot.IsExterior K E)
    (T : Set ↥E) :
    IsEssentialTorus T ↔
      (∃ c : (Circle × Circle) × ℝ → ↥E, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        IsLoopIncompressible T ∧ ¬ IsBoundaryParallel T := by
  have := compactSpace_exterior hE
  rw [isEssentialTorus_iff_collar]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩, fun h => ⟨isTopologicalManifold_exterior hE,
    h.1, h.2.1, h.2.2, TorusEnd.not_exists_isClosedEmbedding_of_compactSpace T⟩⟩

/-- An essential torus is homeomorphic to the standard torus `Circle × Circle`. -/
theorem IsEssentialTorus.nonempty_homeomorph (h : IsEssentialTorus T) :
    Nonempty (T ≃ₜ Circle × Circle) :=
  nonempty_homeomorph_of_collar h.1

/-- An essential torus is compact. -/
theorem IsEssentialTorus.isCompact (h : IsEssentialTorus T) : IsCompact T := by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have : CompactSpace T := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- An essential torus is connected. -/
theorem IsEssentialTorus.isConnected (h : IsEssentialTorus T) : IsConnected T := by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have : ConnectedSpace T := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

/-- An essential torus is not empty. -/
theorem IsEssentialTorus.nonempty (h : IsEssentialTorus T) : T.Nonempty :=
  h.isConnected.nonempty

/-- An essential torus is a surface, not a region: its interior in the ambient space is empty. -/
theorem IsEssentialTorus.interior_eq_empty (h : IsEssentialTorus T) : interior T = ∅ := by
  obtain ⟨⟨c, hc, hT⟩, -⟩ := h
  by_contra hne
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hyT : y ∈ T := interior_subset hy
  rw [← hT] at hyT
  obtain ⟨p, hp, rfl⟩ := hyT
  have hp' : p.2 = 0 := hp
  -- the points `c (p.1, t)` with `t` small lie in the interior of `T`, hence on the level `0`
  have hcont : Continuous fun t : ℝ => c (p.1, t) := hc.continuous.comp (by fun_prop)
  have hopen : IsOpen ((fun t : ℝ => c (p.1, t)) ⁻¹' interior T) :=
    isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => c (p.1, t)) ⁻¹' interior T := by
    change c (p.1, 0) ∈ interior T
    rw [← hp']
    exact hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have h1 : c (p.1, ε / 2) ∈ T := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  rw [← hT] at h1
  obtain ⟨q, hq, hqc⟩ := h1
  have hq' : q.2 = 0 := hq
  have := congrArg Prod.snd (hc.injective hqc)
  rw [hq'] at this
  change (0 : ℝ) = ε / 2 at this
  linarith

/-- An essential torus is two-sided: it has a bicollar neighbourhood. -/
theorem IsEssentialTorus.isTwoSided (h : IsEssentialTorus T) : IsTwoSided T := by
  obtain ⟨⟨c, hc, hT⟩, -⟩ := h
  have hr : Set.range (fun x : Circle × Circle => c (x, 0)) = T := by
    rw [← hT, TorusSlice.image_level_zero]
  have := isTwoSided_range_of_isOpenEmbedding_real hc
  rwa [hr] at this

/-- An essential torus is a properly embedded surface: a closed subset with a flat chart at each
of its points.  Its ambient space is a 3-manifold, hence Hausdorff, so the compact torus is
closed. -/
theorem IsEssentialTorus.isProperlyEmbeddedSurface (h : IsEssentialTorus T) :
    IsProperlyEmbeddedSurface T := by
  have := h.isTopologicalManifold.t2Space
  have hclosed : IsClosed T := h.isCompact.isClosed
  obtain ⟨⟨c, hc, hT⟩, -⟩ := h
  have hr : Set.range (fun x : Circle × Circle => c (x, 0)) = T := by
    rw [← hT, TorusSlice.image_level_zero]
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    { atlas := Set.univ
      chartAt := fun y => (exists_chart_torus_plane y).choose
      mem_chart_source := fun y => (exists_chart_torus_plane y).choose_spec
      chart_mem_atlas := fun _ => Set.mem_univ _ }
  rw [← hr] at hclosed ⊢
  exact TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc hclosed

/-- An essential torus is an essential surface of the ambient space with its boundary: it is
properly embedded and two-sided, it satisfies the loop condition of incompressibility, and it is
boundary incompressible. -/
theorem IsEssentialTorus.isEssentialSurface (h : IsEssentialTorus T) : IsEssentialSurface T := by
  obtain ⟨c, hc, hT⟩ := h.1
  exact ⟨h.isProperlyEmbeddedSurface, ⟨c ((1, 1), 0), hT ▸ Set.mem_image_of_mem c rfl⟩,
    fun _ => ⟨h.isLoopIncompressible, h.isBoundaryIncompressible⟩,
    fun hn => (hn h.isTwoSided).elim, h.isTopologicalManifold⟩

/-- The essential tori are the essential surfaces of a 3-manifold that are tori embedded in the
interior and are parallel neither to the boundary nor to an end. -/
theorem isEssentialTorus_iff_isEssentialSurface :
    IsEssentialTorus T ↔
      TopManifold.IsTopologicalManifold 3 M ∧
        (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        IsEssentialSurface T ∧ ¬ IsBoundaryParallel T ∧
        ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T := by
  refine ⟨fun h => ⟨h.isTopologicalManifold, h.1, h.isEssentialSurface,
    h.not_isBoundaryParallel, h.not_exists_isClosedEmbedding⟩, ?_⟩
  rintro ⟨hM, ⟨c, hc, hT⟩, hS, hpar, hend⟩
  have htorus : Nonempty (T ≃ₜ Circle × Circle) := nonempty_homeomorph_of_collar ⟨c, hc, hT⟩
  have htwo : IsTwoSided T := by
    have hr : Set.range (fun x : Circle × Circle => c (x, 0)) = T := by
      rw [← hT, TorusSlice.image_level_zero]
    have := isTwoSided_range_of_isOpenEmbedding_real hc
    rwa [hr] at this
  exact ⟨⟨c, hc, hT⟩, TorusBoundary.disjoint_boundary_of_collar ⟨c, hc, hT⟩,
    (hS.2.2.1 htwo).1.isIncompressible_of_torus hM htorus, hpar, hend⟩

/-- The first clause is the source's, an embedded two-sided torus: a subset is the middle level of
an open product `(Circle × Circle) × ℝ` exactly when it is homeomorphic to the torus and
two-sided.  In an orientable 3-manifold, the setting of the source, every torus embedded in the
interior is two-sided. -/
theorem exists_collar_iff_isTwoSided :
    (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ↔
      Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T := by
  constructor
  · intro h
    refine ⟨nonempty_homeomorph_of_collar h, ?_⟩
    obtain ⟨c, hc, rfl⟩ := h
    rw [TorusSlice.image_level_zero]
    exact isTwoSided_range_of_isOpenEmbedding_real hc
  · rintro ⟨⟨φ⟩, h, hh, h0, hn, -⟩
    have : CompactSpace T := φ.symm.compactSpace
    obtain ⟨c, hc, hc0⟩ :=
      exists_isOpenEmbedding_real_of_bicollarNhd (isCompact_iff_compactSpace.2 this) hh h0 hn
    refine ⟨fun p => c (φ.symm p.1, p.2),
      hc.comp (φ.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id), ?_⟩
    rw [TorusSlice.image_level_zero]
    simp only [hc0]
    exact (Set.range_comp Subtype.val φ.symm).trans (by simp)

/-- The definition with the source's words in place of the product neighbourhood: a two-sided
torus in the interior that is incompressible and parallel neither to the boundary nor to an
end. -/
theorem isEssentialTorus_iff_isTwoSided :
    IsEssentialTorus T ↔
      (Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T) ∧
        Disjoint T (TopManifold.boundary 3 M) ∧ IsIncompressible T ∧ ¬ IsBoundaryParallel T ∧
        ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T := by
  rw [← exists_collar_iff_isTwoSided]
  rfl

/-- A homeomorphism carries essential tori to essential tori. -/
theorem IsEssentialTorus.image_homeomorph (h : IsEssentialTorus T) (e : M ≃ₜ N) :
    IsEssentialTorus (e '' T) := by
  obtain ⟨⟨c, hc, hT⟩, -, hi, hp, hend⟩ := h
  have hcollar : ∃ c' : (Circle × Circle) × ℝ → N, IsOpenEmbedding c' ∧
      c' '' {p | p.2 = 0} = e '' T :=
    ⟨e ∘ c, e.isOpenEmbedding.comp hc, by rw [Set.image_comp, hT]⟩
  refine ⟨hcollar, TorusBoundary.disjoint_boundary_of_collar hcollar, ?_, ?_,
    fun h' => hend ((TorusEnd.exists_isClosedEmbedding_image_iff e T).1 h')⟩
  · exact hi.image e
  · intro h'
    have h'' : IsBoundaryParallelRel (TopManifold.boundary 3 N) (e '' T) := h'
    rw [← TopManifold.image_boundary e] at h''
    exact hp ((Transport.isBoundaryParallelRel_image_iff e).1 h'')

/-- Being an essential torus is invariant under homeomorphisms. -/
theorem isEssentialTorus_image_homeomorph_iff (e : M ≃ₜ N) :
    IsEssentialTorus (e '' T) ↔ IsEssentialTorus T := by
  refine ⟨fun h => ?_, fun h => h.image_homeomorph e⟩
  have h' := h.image_homeomorph e.symm
  rwa [Transport.symm_image_image] at h'

/-- The empty set is not an essential torus. -/
theorem not_isEssentialTorus_empty : ¬ IsEssentialTorus (∅ : Set M) := fun h =>
  Set.not_nonempty_empty h.nonempty

/-- The whole space is not an essential torus. -/
theorem not_isEssentialTorus_univ : ¬ IsEssentialTorus (Set.univ : Set M) := fun h => by
  have h1 := h.interior_eq_empty
  rw [interior_univ] at h1
  exact Set.not_nonempty_empty (h1 ▸ h.nonempty)

end Properties

section Examples

/-- The torus `T² × {1}` of the 3-torus `T² × S¹`, a closed 3-manifold, is essential: it has a
product neighbourhood, it is a retract of the 3-torus, hence incompressible, and there is no
boundary to be parallel to. -/
theorem isEssentialTorus_torus3 :
    IsEssentialTorus ({p | p.2 = 1} : Set ((Circle × Circle) × Circle)) :=
  isEssentialTorus_iff_collar.2 ⟨TopManifold.isTopologicalManifold_threeTorus,
    LevelTorus.exists_collar_level_circle, LevelTorus.isLoopIncompressible_level 1,
    LevelTorus.not_isBoundaryParallel_level_circle,
    TorusEnd.not_exists_isClosedEmbedding_of_compactSpace _⟩

/-- The level torus `T² × {0}` of the open thickened torus `T² × ℝ` meets every condition but
the last: it is the middle level of the whole space, it misses the boundary, which is empty, it
is incompressible, being a retract, and it is not boundary parallel. -/
theorem isIncompressible_level_torus_prod_real :
    (∃ c : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ, IsOpenEmbedding c ∧
        c '' {p | p.2 = 0} = {p : (Circle × Circle) × ℝ | p.2 = 0}) ∧
      Disjoint ({p | p.2 = 0} : Set ((Circle × Circle) × ℝ))
        (TopManifold.boundary 3 ((Circle × Circle) × ℝ)) ∧
      IsIncompressible ({p | p.2 = 0} : Set ((Circle × Circle) × ℝ)) ∧
      ¬ IsBoundaryParallel ({p | p.2 = 0} : Set ((Circle × Circle) × ℝ)) := by
  have hc : ∃ c : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = {p : (Circle × Circle) × ℝ | p.2 = 0} :=
    ⟨id, IsOpenEmbedding.id, Set.image_id _⟩
  refine ⟨hc, TorusBoundary.disjoint_boundary_of_collar hc,
    (LevelTorus.isLoopIncompressible_level 0).isIncompressible_of_torus
      (TopManifold.isTopologicalManifold_torus.prod_one TopManifold.isTopologicalManifold_real)
      (nonempty_homeomorph_of_collar hc), fun h => ?_⟩
  have h' : IsBoundaryParallelRel (TopManifold.boundary 3 ((Circle × Circle) × ℝ))
      {p : (Circle × Circle) × ℝ | p.2 = 0} := h
  rw [TorusBoundary.boundary_torus_prod_real] at h'
  exact absurd h' (Slice.not_isBoundaryParallelRel_empty ⟨((1, 1), 0), rfl⟩)

/-- **Ends count as boundary.**  The open thickened torus `T² × ℝ` is the interior of the
compact `T² × [0, 1]`.  Its level torus `T² × {0}` is incompressible and there is no boundary
(`isIncompressible_level_torus_prod_real`), but it is parallel to an end: the upper half
`T² × [0, ∞)` is a closed product that starts at it.  So it is not essential, in agreement with
the compact manifold, where the middle torus is parallel to the boundary
(`not_isEssentialTorus_thickenedTorus`). -/
theorem not_isEssentialTorus_torus_prod_real :
    ¬ IsEssentialTorus ({p | p.2 = 0} : Set ((Circle × Circle) × ℝ)) := fun h =>
  h.not_exists_isClosedEmbedding TorusEnd.exists_isClosedEmbedding_level_zero

/-- **The open complement of a knot.**  Let `ν` be a tube in a Hausdorff space `M`, an open
embedding of `S¹ × ℂ`, around the knot `K = ν (S¹ × {0})`, as in `Knot.IsExterior`.  In the open
complement `M − K`, which has an end at the knot instead of a boundary torus, the peripheral
torus `ν (S¹ × {‖w‖ = 1})` is not essential: the punctured solid torus
`ν (S¹ × {0 < ‖w‖ ≤ 1})` is a closed product `T² × [0, ∞)` that starts at it.  This is the torus
that becomes the boundary of the exterior of `K`; in the complement of a hyperbolic knot it is
parallel to the cusp. -/
theorem not_isEssentialTorus_peripheral {M : Type*} [TopologicalSpace M] [T2Space M]
    {ν : Circle × ℂ → M} (hν : IsOpenEmbedding ν) :
    ¬ IsEssentialTorus
      ({x | (x : M) ∈ ν '' {p | ‖p.2‖ = 1}} : Set ↥(ν '' {p | p.2 = 0})ᶜ) := fun h =>
  h.not_exists_isClosedEmbedding (TorusEnd.exists_isClosedEmbedding_peripheral hν)

/-- A manifold with boundary.  Let `Σ` be the torus without the open square
`{(u, v) | Re u < 0, Re v < 0}`, a one-holed torus.  In the 3-manifold `Σ × S¹`, whose boundary
is the torus over the edge of the square, inside `{Re u ≤ 0, Re v ≤ 0}`, the vertical torus
`{u = 1}` over a meridian of `Σ` is essential: it has a product neighbourhood, is a retract, and
is not parallel to the boundary, because the circle `v ↦ (1, v)` cannot be deformed in `Σ` into
the edge of the square. -/
theorem isEssentialTorus_holedTorus_prod_circle :
    IsEssentialTorus
      ({p | p.1.1.1 = 1} :
        Set ({q : Circle × Circle // 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re} × Circle)) :=
  have := HoledTorus.compactSpace_surface
  isEssentialTorus_iff_collar.2 ⟨HoledTorus.isTopologicalManifold_surface_prod_circle,
    HoledTorus.exists_collar, HoledTorus.isLoopIncompressible_torus,
    HoledTorus.not_isBoundaryParallel_torus,
    TorusEnd.not_exists_isClosedEmbedding_of_compactSpace _⟩

/-- **An essential torus in an open manifold.**  Let `Σ°` be the torus without the closed square
`{(u, v) | Re u ≤ 0, Re v ≤ 0}`.  The open 3-manifold `Σ° × S¹` is the interior of the compact
manifold of `isEssentialTorus_holedTorus_prod_circle`; it is not compact
(`not_compactSpace_openHoledTorus_prod_circle`) and has no boundary, but an end over the hole.
The vertical torus `{u = 1}` over a meridian is still essential: it has a product neighbourhood,
is a retract, and is not parallel to the end, because a closed product `T² × [0, ∞)` that
starts at it would leave the compact set `{v = 1}` and so deform the circle `v ↦ (1, v)` to a
circle whose `v`-coordinate misses a value.  So the condition on ends removes the tori parallel
to an end, as the boundary condition does in the compact manifold, and not the others. -/
theorem isEssentialTorus_openHoledTorus_prod_circle :
    IsEssentialTorus
      ({p | p.1.1.1 = 1} :
        Set ({q : Circle × Circle // 0 < (q.1 : ℂ).re ∨ 0 < (q.2 : ℂ).re} × Circle)) :=
  isEssentialTorus_iff_collar.2 ⟨OpenHoledTorus.isTopologicalManifold,
    OpenHoledTorus.exists_collar, OpenHoledTorus.isLoopIncompressible_torus,
    OpenHoledTorus.not_isBoundaryParallel_torus, OpenHoledTorus.not_exists_isClosedEmbedding⟩

/-- The open manifold `Σ° × S¹` of `isEssentialTorus_openHoledTorus_prod_circle` is not compact:
essential tori are not confined to compact manifolds. -/
theorem not_compactSpace_openHoledTorus_prod_circle :
    ¬ CompactSpace ({q : Circle × Circle // 0 < (q.1 : ℂ).re ∨ 0 < (q.2 : ℂ).re} × Circle) :=
  OpenHoledTorus.not_compactSpace

/-- The middle torus `T² × {1 / 2}` of the thickened torus `T² × [0, 1]`, whose boundary is
`T² × {0, 1}`, is not essential: it is parallel to the boundary.  (It is incompressible.) -/
theorem not_isEssentialTorus_thickenedTorus :
    ¬ IsEssentialTorus ({p | (p.2 : ℝ) = 1 / 2} : Set ((Circle × Circle) × unitInterval)) :=
  fun h => h.not_isBoundaryParallel LevelTorus.isBoundaryParallel_level_half

/-- A boundary component is not essential: the end `T² × {0}` of the thickened torus
`T² × [0, 1]` is a torus, but it does not lie in the interior. -/
theorem not_isEssentialTorus_thickenedTorus_end :
    ¬ IsEssentialTorus ({p | p.2 = 0} : Set ((Circle × Circle) × unitInterval)) :=
  not_isEssentialTorus_of_subset_boundary fun p hp => by
    rw [TopManifold.boundary_torus_prod_unitInterval]
    exact Or.inl hp

/-- The standard torus `{‖z‖ = 1}` of the open solid torus `ℂ × S¹` (the complement of the
unknot), which has no boundary, is not essential: the disc `z ↦ (z, 1)` compresses it. -/
theorem not_isEssentialTorus_standardTorus :
    ¬ IsEssentialTorus ({p | ‖p.1‖ = 1} : Set (ℂ × Circle)) := fun h =>
  StandardTorus.not_isLoopIncompressible h.isLoopIncompressible

/-- A compressible torus in a closed 3-manifold.  In `S² × S¹` the torus over the equator
`x₀ = 0` of the sphere has a product neighbourhood, there is no boundary and, the space being
compact, no end; but a hemisphere times a point is a disc that compresses it, so it is not
essential. -/
theorem not_isEssentialTorus_equator_prod_circle :
    ¬ IsEssentialTorus ({q | (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0} :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) := fun h =>
  EquatorTorus.not_isLoopIncompressible h.isLoopIncompressible

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹` (the exterior of the unknot), whose
boundary is the torus of radius `1`, is not essential: it is parallel to the boundary. -/
theorem not_isEssentialTorus_innerTorus :
    ¬ IsEssentialTorus
      ({p | ‖(p.1 : ℂ)‖ = 1 / 2} : Set (Metric.closedBall (0 : ℂ) 1 × Circle)) := fun h =>
  h.not_isBoundaryParallel (by
    have h' : IsBoundaryParallelRel
        {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1}
        {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2} :=
      SolidTorus.isBoundaryParallelRel_torus_half
    rw [← TopManifold.boundary_solidTorus] at h'
    exact h')

/-- A torus of codimension two is not essential.  The torus `T² × {0}` of `T² × ℂ` is a retract
and there is no boundary, but it is not the middle level of a product neighbourhood: it does not
cut a neighbourhood of itself into two sides. -/
theorem not_isEssentialTorus_torus_prod_complex :
    ¬ IsEssentialTorus ({p | p.2 = 0} : Set ((Circle × Circle) × ℂ)) := fun h =>
  have := CodimensionTwo.locallyConnectedSpace_torus
  CodimensionTwo.not_exists_isOpenEmbedding_level_zero h.1

/-- The ambient space must be a 3-manifold.  The disjoint union of the 3-torus and the line `ℝ¹`
is not a manifold, its two pieces having different dimensions, so the torus `T² × {1}` of the
first piece is not essential there; in the 3-torus itself it is essential
(`isEssentialTorus_torus3`). -/
theorem not_isEssentialTorus_torus3_sum_line :
    ¬ IsEssentialTorus (Sum.inl '' {p : (Circle × Circle) × Circle | p.2 = 1} :
      Set ((Circle × Circle) × Circle ⊕ EuclideanSpace ℝ (Fin 1))) := fun h => by
  have h₁ := h.isTopologicalManifold.eq_of_mem_source
    (IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr :
      EuclideanSpace ℝ (Fin 1) → (Circle × Circle) × Circle ⊕ EuclideanSpace ℝ (Fin 1))).symm
    (x := Sum.inr 0) (by simp)
  omega

end Examples

end Manifold3
