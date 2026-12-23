/-
The compact piece of a surface cut off near its punctures by a regular level of a proper function.
-/
import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Skein.FiniteGeneration.EndTopology
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollar

/-!
# The compact piece cut off by a regular level

Let `F` be a surface with finitely many ends, each with a chart `e j` from the punctured plane
(`Surface.IsEndCharts`), and let `f` be a continuous function on `F` with compact sublevel sets.
For a level `c` above the values of `f` on the core (`Surface.IsEndLevel`) which has a bicollar
`D : Surface.LevelCollar o f c`, the level set is a finite union of circles, and in the chart of
each end exactly one of them cuts off the puncture (`Jordan.IsEndRegion.exists_frontier_farSide_eq`).
The complement of the punctured discs bounded by these circles is the *piece* `Surface.endPiece`:
a compact set whose frontier consists of one level circle for each end, and which is the region
`f ≤ c` near these circles.

## Main definitions

* `Surface.IsEndCharts e`: the charts `e j` of the ends.
* `Surface.IsEndLevel e f c`: the level `c` of `f` lies in the ends.
* `Surface.endRegion`, `Surface.endCurve`: the sublevel set seen in an end chart and the curve
  that cuts off the puncture.
* `Surface.endPiece e f c`: the compact piece cut off at the level `c`.
* `Surface.endAnnulus e f c c'`: the annulus of an end between the levels `c` and `c'`.
* `Surface.LevelCollar.circle`, `Surface.IsEndLevel.endComponent`: the circles of a bicollared
  level, and the component of the level manifold whose circle cuts off a puncture.

## Main results

* `Surface.IsEndLevel.isEndRegion`: the sublevel set seen in an end chart is a neighbourhood of
  infinity bounded by the level circles of the end.
* `Surface.IsEndLevel.exists_circle`: the curve that cuts off a puncture is a level circle.
* `Surface.IsEndLevel.isCompact_endPiece`, `Surface.IsEndLevel.frontier_endPiece`,
  `Surface.IsEndLevel.interior_endPiece`: the piece is compact, its frontier is the union of the
  circles that cut off the punctures.
* `Surface.IsEndLevel.β_mem_endPiece_iff`: the bicollar of the level enters the piece exactly for
  nonpositive times.
* `Surface.IsEndCharts.exists_forall_isEndLevel`,
  `Surface.IsEndCharts.exists_forall_subset_interior_endPiece`: all high levels lie in the ends,
  and the pieces exhaust the surface.
* `Surface.IsEndLevel.endPiece_subset_interior`, `Surface.IsEndLevel.endPiece_subset_union`: the
  pieces are nested, and the piece at a higher level is covered by the interior of the piece at a
  lower level and the annuli `Surface.endAnnulus` of the ends between the two levels.
* `Surface.IsEndLevel.nonempty_homeomorph_endAnnulus`: the annulus of an end between two levels
  is homeomorphic to `Circle × [0, 1]` (by the annulus theorem in the end chart).
* `Surface.IsEndLevel.isCompact_endAnnulus`, `Surface.IsEndLevel.frontier_endAnnulus_subset`,
  `Surface.IsEndLevel.β_mem_endAnnulus_iff`, `Surface.IsEndLevel.β_mem_endAnnulus_iff'`: the
  annulus is compact, its frontier lies in the two circles that cut off the puncture, and the
  bicollars of the two levels enter it exactly for nonnegative, respectively nonpositive, times.
-/

open scoped Manifold ContDiff Topology
open Set Metric Jordan

noncomputable section

namespace Surface

/-! ### End charts -/

section EndCharts

variable {F : Type*} [TopologicalSpace F] {ι : Type*}

/-- Charts of the ends of a space `F`: homeomorphisms `e j` of the punctured plane onto pairwise
disjoint open subsets of `F`, the neighbourhoods of the punctures, such that the complement of
the union of the images of the punctured discs of any given radius is compact, and every compact
subset of `F` misses the images of the punctured discs of some radius. -/
structure IsEndCharts (e : ι → OpenPartialHomeomorph ℂ F) : Prop where
  /-- The charts are defined on the punctured plane. -/
  source_eq : ∀ j, (e j).source = {0}ᶜ
  /-- The images of the charts are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (e i).target (e j).target
  /-- Off the images of the punctured discs of a given radius the space is compact. -/
  isCompact_compl : ∀ r : ℝ, 0 < r → IsCompact (⋃ j, e j '' (ball 0 r \ {0}))ᶜ
  /-- A compact set misses the images of small punctured discs. -/
  exists_disjoint : ∀ K : Set F, IsCompact K →
    ∃ r : ℝ, 0 < r ∧ ∀ j, Disjoint K (e j '' (ball 0 r \ {0}))

namespace IsEndCharts

variable {e : ι → OpenPartialHomeomorph ℂ F} (he : IsEndCharts e)
include he

/-- Every non-zero complex number lies in the source of each end chart. -/
theorem mem_source {j : ι} {z : ℂ} (hz : z ≠ 0) : z ∈ (e j).source := by
  rw [he.source_eq]
  exact hz

/-- An end chart sends every non-zero complex number into its target. -/
theorem mem_target {j : ι} {z : ℂ} (hz : z ≠ 0) : e j z ∈ (e j).target :=
  (e j).map_source (he.mem_source hz)

/-- A point of the source of an end chart is not zero. -/
theorem ne_zero_of_mem_source {j : ι} {z : ℂ} (hz : z ∈ (e j).source) : z ≠ 0 := by
  rw [he.source_eq] at hz
  exact hz

/-- Points of the punctured plane with the same image under two end charts are equal, and so
are the charts. -/
theorem eq_of_apply_eq {i j : ι} {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : e i z = e j w) :
    i = j ∧ z = w := by
  have hij : i = j := by
    by_contra hne
    exact (he.pairwise_disjoint hne).le_bot ⟨he.mem_target hz, h ▸ he.mem_target hw⟩
  subst hij
  exact ⟨rfl, (e i).injOn (he.mem_source hz) (he.mem_source hw) h⟩

/-- The image under an end chart of a closed bounded set of the plane, without the puncture,
is closed. -/
theorem isClosed_image [T2Space F] [LocallyCompactSpace F] (j : ι) {S : Set ℂ} (hS : IsClosed S)
    (hb : Bornology.IsBounded S) : IsClosed (e j '' (S \ {0})) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨r, hr, hdisj⟩ := he.exists_disjoint K hK
  have hcomp : IsCompact (S \ ball 0 r) :=
    Metric.isCompact_of_isClosed_isBounded (hS.sdiff isOpen_ball) (hb.subset sdiff_subset)
  have hsub : S \ ball 0 r ⊆ (e j).source := by
    intro z hz
    refine he.mem_source fun h0 => hz.2 ?_
    rw [h0]
    exact mem_ball_self hr
  have hcl : IsClosed (e j '' (S \ ball 0 r)) :=
    (hcomp.image_of_continuousOn ((e j).continuousOn.mono hsub)).isClosed
  have hx' : x ∈ e j '' (S \ ball 0 r) := by
    by_contra hcon
    have hN : (e j '' (S \ ball 0 r))ᶜ ∩ K ∈ 𝓝 x :=
      Filter.inter_mem (hcl.isOpen_compl.mem_nhds hcon) hKx
    obtain ⟨_, ⟨hy1, hy2⟩, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hx _ hN
    refine hy1 ⟨z, ⟨hz.1, fun hzr => ?_⟩, rfl⟩
    exact (hdisj j).le_bot ⟨hy2, z, ⟨hzr, hz.2⟩, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hx'
  refine ⟨z, ⟨hz.1, fun h0 => hz.2 ?_⟩, rfl⟩
  rw [mem_singleton_iff.1 h0]
  exact mem_ball_self hr

/-- The closure of the image under an end chart of a bounded set of the plane, without the
puncture, is the image of its closure, without the puncture. -/
theorem closure_image [T2Space F] [LocallyCompactSpace F] (j : ι) {S : Set ℂ}
    (hb : Bornology.IsBounded S) : closure (e j '' (S \ {0})) = e j '' (closure S \ {0}) := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal (image_mono (sdiff_subset_sdiff_left subset_closure))
      (he.isClosed_image j isClosed_closure hb.closure)
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := hz.2
    have hzcl : z ∈ closure (S \ {0}) := by
      have h1 := (isOpen_compl_singleton (x := (0 : ℂ))).inter_closure (t := S) ⟨hz0, hz.1⟩
      rwa [inter_comm] at h1
    exact ((e j).continuousAt (he.mem_source hz0)).continuousWithinAt.mem_closure_image hzcl

end IsEndCharts

end EndCharts

/-! ### The sublevel set seen in an end chart -/

section Region

variable {F : Type*} [TopologicalSpace F] {ι : Type*}

/-- The part of the sublevel set `f ≤ c` seen in the chart `e` of an end: the points `z ≠ 0` of
the plane with `f (e z) ≤ c`. -/
def endRegion (e : OpenPartialHomeomorph ℂ F) (f : F → ℝ) (c : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ f (e z) ≤ c}

/-- The curve that cuts off the puncture of an end at the level `c` of `f`, seen in the chart `e`
of the end: the frontier of the far side of the sublevel set. -/
def endCurve (e : OpenPartialHomeomorph ℂ F) (f : F → ℝ) (c : ℝ) : Set ℂ :=
  frontier (farSide (endRegion e f c))

/-- The curve that cuts off the puncture of an end, seen in the chart of the end, is a closed subset
of the plane. -/
theorem isClosed_endCurve (e : OpenPartialHomeomorph ℂ F) (f : F → ℝ) (c : ℝ) :
    IsClosed (endCurve e f c) :=
  isClosed_frontier

/-- The compact piece of `F` cut off at the level `c` of `f`: the complement of the punctured
discs that the curves cutting off the punctures bound in the end charts. -/
def endPiece (e : ι → OpenPartialHomeomorph ℂ F) (f : F → ℝ) (c : ℝ) : Set F :=
  (⋃ j, e j '' (inside (endCurve (e j) f c) \ {0}))ᶜ

/-- The annulus of an end between the levels `c` and `c'` of `f`: the image under the end chart
of the closed region between the curves cutting off the puncture at the two levels. -/
def endAnnulus (e : OpenPartialHomeomorph ℂ F) (f : F → ℝ) (c c' : ℝ) : Set F :=
  e '' (closure (inside (endCurve e f c)) \ inside (endCurve e f c'))

/-- The level `c` of the function `f` lies in the ends: `e` is a family of end charts, `f` is
continuous with compact sublevel set `f ≤ c`, and the region `c ≤ f` lies in the images of the
punctured unit discs of the charts. -/
structure IsEndLevel (e : ι → OpenPartialHomeomorph ℂ F) (f : F → ℝ) (c : ℝ) : Prop where
  /-- The charts are end charts. -/
  isEndCharts : IsEndCharts e
  /-- The function is continuous. -/
  continuous : Continuous f
  /-- The sublevel set is compact. -/
  isCompact : IsCompact (f ⁻¹' Iic c)
  /-- The superlevel set lies in the punctured unit discs of the ends. -/
  mem_iUnion : ∀ x, c ≤ f x → x ∈ ⋃ j, e j '' (ball 0 1 \ {0})

namespace IsEndLevel

variable {e : ι → OpenPartialHomeomorph ℂ F} {f : F → ℝ} {c : ℝ} (h : IsEndLevel e f c)
include h

/-- The sublevel set seen in an end chart is closed in the plane. -/
theorem isClosed_endRegion (j : ι) : IsClosed (endRegion (e j) f c) := by
  obtain ⟨r, hr, hdisj⟩ := h.isEndCharts.exists_disjoint _ h.isCompact
  have hopen : IsOpen (ball (0 : ℂ) r ∪ ((e j).source ∩ (f ∘ e j) ⁻¹' Ioi c)) :=
    isOpen_ball.union ((h.continuous.comp_continuousOn (e j).continuousOn).isOpen_inter_preimage
      (e j).open_source isOpen_Ioi)
  have heq : (endRegion (e j) f c)ᶜ = ball (0 : ℂ) r ∪ ((e j).source ∩ (f ∘ e j) ⁻¹' Ioi c) := by
    ext z
    constructor
    · intro hz
      by_cases hz0 : z = 0
      · exact Or.inl (hz0 ▸ mem_ball_self hr)
      · refine Or.inr ⟨h.isEndCharts.mem_source hz0, ?_⟩
        by_contra hle
        exact hz ⟨hz0, not_lt.1 hle⟩
    · rintro (hz | hz) hzA
      · exact (hdisj j).le_bot ⟨hzA.2, z, ⟨hz, hzA.1⟩, rfl⟩
      · exact absurd hzA.2 (not_le.2 hz.2)
  exact isOpen_compl_iff.1 (heq ▸ hopen)

/-- The complement of the sublevel set seen in an end chart lies in the unit disc. -/
theorem compl_endRegion_subset (j : ι) : (endRegion (e j) f c)ᶜ ⊆ ball 0 1 := by
  intro z hz
  by_contra hz1
  have hz0 : z ≠ 0 := fun h0 => hz1 (h0 ▸ mem_ball_self one_pos)
  refine hz ⟨hz0, ?_⟩
  by_contra hle
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h.mem_iUnion (e j z) (not_le.1 hle).le)
  obtain ⟨w, hw, hwz⟩ := hi
  obtain ⟨-, rfl⟩ := h.isEndCharts.eq_of_apply_eq hw.2 hz0 hwz
  exact hz1 hw.1

/-- At a level in the ends, the complement of the sublevel set seen in an end chart is bounded. -/
theorem isBounded_compl_endRegion (j : ι) : Bornology.IsBounded (endRegion (e j) f c)ᶜ :=
  isBounded_ball.subset (h.compl_endRegion_subset j)

/-- The points of the plane where `f < c` in an end chart are interior points of the sublevel
set seen in the chart. -/
theorem subset_interior_endRegion (j : ι) :
    {z | z ≠ 0 ∧ f (e j z) < c} ⊆ interior (endRegion (e j) f c) := by
  have hopen : IsOpen ((e j).source ∩ (f ∘ e j) ⁻¹' Iio c) :=
    (h.continuous.comp_continuousOn (e j).continuousOn).isOpen_inter_preimage
      (e j).open_source isOpen_Iio
  intro z hz
  refine mem_interior.2 ⟨_, fun w hw => ?_, hopen, h.isEndCharts.mem_source hz.1, hz.2⟩
  exact ⟨h.isEndCharts.ne_zero_of_mem_source hw.1, le_of_lt hw.2⟩

/-- The frontier of the sublevel set seen in an end chart lies in the level set. -/
theorem frontier_endRegion_subset (j : ι) :
    frontier (endRegion (e j) f c) ⊆ {z | z ≠ 0 ∧ f (e j z) = c} := by
  intro z hz
  have hzA : z ∈ endRegion (e j) f c := (h.isClosed_endRegion j).frontier_subset hz
  refine ⟨hzA.1, le_antisymm hzA.2 (not_lt.1 fun hlt => ?_)⟩
  exact hz.2 (h.subset_interior_endRegion j ⟨hzA.1, hlt⟩)

/-- The curve that cuts off the puncture lies in the level set. -/
theorem endCurve_subset (j : ι) : endCurve (e j) f c ⊆ {z | z ≠ 0 ∧ f (e j z) = c} :=
  (frontier_farSide_subset (h.isClosed_endRegion j) (h.isBounded_compl_endRegion j)).trans
    (h.frontier_endRegion_subset j)

/-- The curve that cuts off the puncture is compact. -/
theorem isCompact_endCurve (j : ι) : IsCompact (endCurve (e j) f c) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_frontier ?_
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
  have h1 : z ∈ frontier (endRegion (e j) f c) :=
    frontier_farSide_subset (h.isClosed_endRegion j) (h.isBounded_compl_endRegion j) hz
  rw [← frontier_compl] at h1
  exact closure_minimal ((h.compl_endRegion_subset j).trans ball_subset_closedBall)
    isClosed_closedBall h1.1

/-- The region `c ≤ f` lies in the images of the end charts. -/
theorem mem_iUnion_target {x : F} (hx : c ≤ f x) : x ∈ ⋃ j, (e j).target := by
  obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.1 (h.mem_iUnion x hx)
  exact Set.mem_iUnion.2 ⟨j, h.isEndCharts.mem_target hz.2⟩

/-- At a level in the ends, the inside of the curve that cuts off a puncture is bounded. -/
theorem isBounded_inside_endCurve (j : ι) :
    Bornology.IsBounded (inside (endCurve (e j) f c)) :=
  isBounded_inside (h.isCompact_endCurve j)

/-- The piece cut off at an end level is closed. -/
theorem isClosed_endPiece : IsClosed (endPiece e f c) := by
  refine isClosed_compl_iff.2 (isOpen_iUnion fun j => ?_)
  refine (e j).isOpen_image_of_subset_source
    ((isOpen_inside (isClosed_endCurve (e j) f c)).sdiff isClosed_singleton) ?_
  exact fun z hz => h.isEndCharts.mem_source hz.2

/-- The interior of the piece cut off at an end level is the complement of the closed punctured
discs bounded by the curves that cut off the punctures. -/
theorem interior_endPiece [T2Space F] [LocallyCompactSpace F] [Finite ι] :
    interior (endPiece e f c) =
      (⋃ j, e j '' (closure (inside (endCurve (e j) f c)) \ {0}))ᶜ := by
  rw [endPiece, interior_compl, closure_iUnion_of_finite]
  congr 1
  exact iUnion_congr fun j => h.isEndCharts.closure_image j (h.isBounded_inside_endCurve j)

/-- The piece cut off at a higher level is covered by the interior of the piece cut off at a
lower level and the annuli of the ends between the two levels. -/
theorem endPiece_subset_union [T2Space F] [LocallyCompactSpace F] [Finite ι] (c' : ℝ) :
    endPiece e f c' ⊆ interior (endPiece e f c) ∪ ⋃ j, endAnnulus (e j) f c c' := by
  intro x hx
  by_cases hxi : x ∈ interior (endPiece e f c)
  · exact Or.inl hxi
  · rw [h.interior_endPiece, mem_compl_iff, not_not] at hxi
    obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.1 hxi
    refine Or.inr (Set.mem_iUnion.2 ⟨j, z, ⟨hz.1, fun hzin => ?_⟩, rfl⟩)
    exact hx (Set.mem_iUnion.2 ⟨j, z, ⟨hzin, hz.2⟩, rfl⟩)


/-- A compact set that misses the images of the punctured discs of radius `r` lies in the
interior of the piece cut off at a level above the values of `f` off the images of the punctured
discs of radius `r / 2`. -/
theorem subset_interior_endPiece [T2Space F] [LocallyCompactSpace F] [Finite ι] {K : Set F}
    {r : ℝ} (hr : 0 < r) (hK : ∀ j, Disjoint K (e j '' (ball 0 r \ {0})))
    (hf : ∀ x, x ∉ ⋃ j, e j '' (ball 0 (r / 2) \ {0}) → f x < c) :
    K ⊆ interior (endPiece e f c) := by
  rw [h.interior_endPiece]
  intro x hxK hx
  obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
  refine (hK j).le_bot ⟨hxK, z, ⟨?_, hz.2⟩, rfl⟩
  have hσ : endCurve (e j) f c ⊆ closedBall 0 (r / 2) := by
    intro w hw
    by_contra hwr
    have hw' := h.endCurve_subset j hw
    refine (hf (e j w) ?_).ne hw'.2
    intro hmem
    obtain ⟨i, w', hw'', hww⟩ := Set.mem_iUnion.1 hmem
    obtain ⟨-, rfl⟩ := h.isEndCharts.eq_of_apply_eq hw''.2 hw'.1 hww
    exact hwr (ball_subset_closedBall hw''.1)
  exact closedBall_subset_ball (half_lt_self hr)
    (closure_minimal (inside_subset_closedBall hσ) isClosed_closedBall hz.1)

end IsEndLevel

variable {e : ι → OpenPartialHomeomorph ℂ F} {f : F → ℝ}

/-- All high levels of a continuous function with compact sublevel sets lie in the ends. -/
theorem IsEndCharts.exists_forall_isEndLevel (he : IsEndCharts e) (hf : Continuous f)
    (hproper : ∀ a, IsCompact (f ⁻¹' Iic a)) : ∃ c₀ : ℝ, ∀ c, c₀ < c → IsEndLevel e f c := by
  obtain ⟨M, hM⟩ := (he.isCompact_compl 1 one_pos).bddAbove_image hf.continuousOn
  refine ⟨M, fun c hc => ⟨he, hf, hproper c, fun x hx => ?_⟩⟩
  by_contra hx'
  exact absurd (hM (mem_image_of_mem f hx')) (not_le.2 (hc.trans_le hx))

/-- **The pieces exhaust the surface.**  Every compact set lies in the interior of the piece cut
off at any sufficiently high level in the ends. -/
theorem IsEndCharts.exists_forall_subset_interior_endPiece [T2Space F] [LocallyCompactSpace F]
    [Finite ι] (he : IsEndCharts e) (hf : Continuous f) {K : Set F} (hK : IsCompact K) :
    ∃ c₀ : ℝ, ∀ c, c₀ < c → IsEndLevel e f c → K ⊆ interior (endPiece e f c) := by
  obtain ⟨r, hr, hdisj⟩ := he.exists_disjoint K hK
  obtain ⟨M, hM⟩ := (he.isCompact_compl (r / 2) (half_pos hr)).bddAbove_image hf.continuousOn
  exact ⟨M, fun c hc h => h.subset_interior_endPiece hr hdisj fun x hx =>
    (hM (mem_image_of_mem f hx)).trans_lt hc⟩

end Region

/-! ### The circles of a bicollared level -/

section Collar

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ}

namespace LevelCollar

variable (D : LevelCollar o f c)

/-- The circle of the level set over a component of the level manifold of a bicollar. -/
def circle (C : ConnectedComponents D.L.carrier) : Set F :=
  D.β '' ({0} ×ˢ (ConnectedComponents.mk ⁻¹' {C}))

/-- The time `0` lies within the width `δ` of the bicollar. -/
theorem abs_zero_lt (y : D.L.carrier) : |((0 : ℝ), y).1| < D.δ := by
  rw [abs_zero]
  exact D.δ_pos

/-- At time `0` the bicollar lies on the level: `f (β (0, y)) = c`. -/
theorem f_β_zero (y : D.L.carrier) : f (D.β (0, y)) = c := by
  rw [D.f_β (0, y) (D.abs_zero_lt y), add_zero]

/-- The point `β (0, y)` of the level set lies on the circle over the component of `y`. -/
theorem mem_circle_mk (y : D.L.carrier) : D.β (0, y) ∈ D.circle (ConnectedComponents.mk y) :=
  ⟨(0, y), ⟨rfl, rfl⟩, rfl⟩

/-- The function `f` takes the value `c` on every circle of the level set. -/
theorem f_eq_of_mem_circle {C : ConnectedComponents D.L.carrier} {x : F} (hx : x ∈ D.circle C) :
    f x = c := by
  obtain ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ := hx
  obtain rfl : s = 0 := hs
  exact D.f_β_zero y

/-- Every point at which `f` takes the value `c` lies on one of the circles of the level set. -/
theorem exists_mem_circle {x : F} (hx : f x = c) : ∃ C, x ∈ D.circle C := by
  obtain ⟨⟨s, y⟩, hs, rfl⟩ := D.eq_iff_mem_image.1 hx
  obtain rfl : s = 0 := hs
  exact ⟨_, D.mem_circle_mk y⟩

/-- The circles over different components are disjoint. -/
theorem disjoint_circle {C C' : ConnectedComponents D.L.carrier} (hne : C ≠ C') :
    Disjoint (D.circle C) (D.circle C') := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩ ⟨⟨s', y'⟩, ⟨hs', hy'⟩, heq⟩
  obtain rfl : s = 0 := hs
  obtain rfl : s' = 0 := hs'
  have hyy : y' = y := (Prod.mk.inj (D.injOn_β (D.abs_zero_lt y') (D.abs_zero_lt y) heq)).2
  subst hyy
  exact hne (hy.symm.trans hy')

/-- Each circle of the level set is a Jordan curve: it is parametrised by the circle. -/
theorem exists_param (C : ConnectedComponents D.L.carrier) :
    ∃ γ : Circle → F, Continuous γ ∧ Function.Injective γ ∧ range γ = D.circle C := by
  obtain ⟨φ, hφ⟩ := BordismB.ClosedOrientedManifold.exists_isParam D.L C
  refine ⟨fun θ => D.β (0, φ θ), ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun θ => ?_
    exact ContinuousAt.comp (f := fun θ : Circle => ((0 : ℝ), φ θ))
      (D.continuousAt_β (D.abs_zero_lt (φ θ))) (continuous_const.prodMk φ.continuous).continuousAt
  · intro θ θ' hθ
    exact hφ.injective
      (Prod.mk.inj (D.injOn_β (D.abs_zero_lt (φ θ)) (D.abs_zero_lt (φ θ')) hθ)).2
  · ext x
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨(0, φ θ), ⟨rfl, by rw [← hφ.range_eq]; exact mem_range_self θ⟩, rfl⟩
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain rfl : s = 0 := hs
      rw [← hφ.range_eq] at hy
      obtain ⟨θ, rfl⟩ := hy
      exact ⟨θ, rfl⟩

/-- Each circle of the level set is preconnected. -/
theorem isPreconnected_circle (C : ConnectedComponents D.L.carrier) :
    IsPreconnected (D.circle C) := by
  obtain ⟨γ, hγ, -, hr⟩ := D.exists_param C
  rw [← hr]
  exact isPreconnected_range hγ

/-- The bicollar stays in a given neighbourhood of a point of the level set for small times. -/
theorem exists_pos_forall_β_mem (y : D.L.carrier) {N : Set F} (hN : N ∈ 𝓝 (D.β (0, y))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ D.δ ∧ ∀ s : ℝ, |s| < η → D.β (s, y) ∈ N := by
  have hcont : ContinuousAt (fun s : ℝ => D.β (s, y)) 0 :=
    ContinuousAt.comp (f := fun s : ℝ => (s, y)) (D.continuousAt_β (D.abs_zero_lt y))
      (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds hN)
  refine ⟨min η D.δ, lt_min hη D.δ_pos, min_le_right _ _, fun s hs => ?_⟩
  exact hball (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hs.trans_le (min_le_left _ _))

/-- The part of the bicollar over a component of the level manifold between two times is
connected. -/
theorem isPreconnected_image_Ioo (C : ConnectedComponents D.L.carrier) {a b : ℝ}
    (ha : -D.δ ≤ a) (hb : b ≤ D.δ) :
    IsPreconnected (D.β '' (Ioo a b ×ˢ (ConnectedComponents.mk ⁻¹' {C}))) := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
  have hpreC : IsPreconnected
      ((ConnectedComponents.mk : D.L.carrier → _) ⁻¹' {ConnectedComponents.mk y}) := by
    rw [connectedComponents_preimage_singleton]
    exact isPreconnected_connectedComponent
  exact (isPreconnected_Ioo.prod hpreC).image _ fun p hp =>
    (D.continuousAt_β (abs_lt.2 ⟨ha.trans_lt hp.1.1, hp.1.2.trans_le hb⟩)).continuousWithinAt

end LevelCollar

end Collar

/-! ### The level set in the end charts -/

section Piece

variable {F : Type*} [TopologicalSpace F] {ι : Type*} {e : ι → OpenPartialHomeomorph ℂ F}

/-- A connected set covered by the images of the end charts lies in the image of one chart. -/
theorem IsEndCharts.subset_target_of_mem (he : IsEndCharts e) {S : Set F}
    (hS : IsPreconnected S) (hsub : S ⊆ ⋃ j, (e j).target) {x : F} (hx : x ∈ S) {j : ι}
    (hxj : x ∈ (e j).target) : S ⊆ (e j).target := by
  have hV : IsOpen (⋃ i ∈ {i | i ≠ j}, (e i).target) :=
    isOpen_biUnion fun i _ => (e i).open_target
  have hdisj : Disjoint (e j).target (⋃ i ∈ {i | i ≠ j}, (e i).target) := by
    rw [disjoint_iUnion₂_right]
    exact fun i hi => he.pairwise_disjoint (Ne.symm hi)
  have hcov : S ⊆ (e j).target ∪ ⋃ i ∈ {i | i ≠ j}, (e i).target := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hy)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_biUnion hij hi)
  rcases hS.subset_or_subset (e j).open_target hV hdisj hcov with h1 | h2
  · exact h1
  · exact absurd (h2 hx) (disjoint_left.1 hdisj hxj)

/-- A connected set in the images of the end charts which misses the image of a set `K` of the
plane under the chart `e j`, and one of whose points is seen inside `K` in that chart, is seen
inside `K` in that chart. -/
theorem IsEndCharts.symm_image_subset_inside (he : IsEndCharts e) {S : Set F}
    (hS : IsPreconnected S) (hsub : S ⊆ ⋃ j, (e j).target) {j : ι} {K : Set ℂ}
    (hK : Disjoint S (e j '' K)) {x : F} (hx : x ∈ S) (hxj : x ∈ (e j).target)
    (hin : (e j).symm x ∈ inside K) : (e j).symm '' S ⊆ inside K := by
  have hSt := he.subset_target_of_mem hS hsub hx hxj
  refine subset_inside_of_isPreconnected (hS.image _ ((e j).symm.continuousOn.mono hSt)) ?_
    ⟨x, hx, rfl⟩ hin
  rw [Set.disjoint_left]
  rintro _ ⟨x', hx', rfl⟩ hq
  exact hK.le_bot ⟨hx', _, hq, (e j).right_inv (hSt hx')⟩

/-- A connected set in the images of the end charts which misses the image of a set `K` of the
plane under the chart `e j`, and one of whose points is seen outside `K` in that chart, is seen
outside `K` in that chart. -/
theorem IsEndCharts.symm_image_subset_outside (he : IsEndCharts e) {S : Set F}
    (hS : IsPreconnected S) (hsub : S ⊆ ⋃ j, (e j).target) {j : ι} {K : Set ℂ}
    (hK : Disjoint S (e j '' K)) {x : F} (hx : x ∈ S) (hxj : x ∈ (e j).target)
    (hout : (e j).symm x ∈ outside K) : (e j).symm '' S ⊆ outside K := by
  have hSt := he.subset_target_of_mem hS hsub hx hxj
  refine subset_outside_of_isPreconnected (hS.image _ ((e j).symm.continuousOn.mono hSt)) ?_
    ⟨x, hx, rfl⟩ hout
  rw [Set.disjoint_left]
  rintro _ ⟨x', hx', rfl⟩ hq
  exact hK.le_bot ⟨hx', _, hq, (e j).right_inv (hSt hx')⟩

variable [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ}

namespace IsEndLevel

variable (h : IsEndLevel e f c)
include h

/-- A circle of the level set that meets the image of an end chart lies in it. -/
theorem circle_subset_target (D : LevelCollar o f c) {C : ConnectedComponents D.L.carrier} {x : F}
    (hx : x ∈ D.circle C) {j : ι} (hxj : x ∈ (e j).target) : D.circle C ⊆ (e j).target :=
  h.isEndCharts.subset_target_of_mem (D.isPreconnected_circle C)
    (fun _ hy => h.mem_iUnion_target (D.f_eq_of_mem_circle hy).ge) hx hxj

/-- Through a point of the level set in an end chart passes a line of the bicollar, which for
small times stays in the image of any given neighbourhood of the point in the chart. -/
theorem exists_β_eq (D : LevelCollar o f c) {j : ι} {z : ℂ} (hz : z ≠ 0) (hfz : f (e j z) = c) :
    ∃ y : D.L.carrier, D.β (0, y) = e j z ∧ ∀ t ∈ 𝓝 z, ∃ η : ℝ, 0 < η ∧ η ≤ D.δ ∧
      ∀ s : ℝ, |s| < η → ∃ w ∈ t, w ≠ 0 ∧ e j w = D.β (s, y) := by
  obtain ⟨⟨s, y⟩, hs, hy⟩ := D.eq_iff_mem_image.1 hfz
  obtain rfl : s = 0 := hs
  refine ⟨y, hy, fun t ht => ?_⟩
  have hzs := h.isEndCharts.mem_source (j := j) hz
  have hopen : IsOpen (e j '' (interior t ∩ (e j).source)) :=
    (e j).isOpen_image_of_subset_source (isOpen_interior.inter (e j).open_source)
      inter_subset_right
  have hN : e j '' (interior t ∩ (e j).source) ∈ 𝓝 (D.β (0, y)) :=
    hopen.mem_nhds ⟨z, ⟨mem_interior_iff_mem_nhds.2 ht, hzs⟩, hy.symm⟩
  obtain ⟨η, hη, hηδ, hmem⟩ := D.exists_pos_forall_β_mem y hN
  refine ⟨η, hη, hηδ, fun s hs => ?_⟩
  obtain ⟨w, hw, hws⟩ := hmem s hs
  exact ⟨w, interior_subset hw.1, h.isEndCharts.ne_zero_of_mem_source hw.2, hws⟩

/-- A point of the level set is not an interior point of the sublevel set seen in a chart. -/
theorem notMem_interior_endRegion (D : LevelCollar o f c) {j : ι} {z : ℂ} (hz : z ≠ 0)
    (hfz : f (e j z) = c) :
    z ∉ interior (endRegion (e j) f c) := by
  intro hint
  obtain ⟨y, -, hy⟩ := h.exists_β_eq D hz hfz
  obtain ⟨η, hη, hηδ, hmem⟩ := hy _ (isOpen_interior.mem_nhds hint)
  have hs : |η / 2| < η := by
    rw [abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  obtain ⟨w, hw, -, hws⟩ := hmem (η / 2) hs
  have h1 : f (e j w) ≤ c := (interior_subset hw).2
  rw [hws, D.f_β (η / 2, y) (hs.trans_le hηδ)] at h1
  have h2 : (0 : ℝ) < η / 2 := half_pos hη
  simp only at h1
  linarith

/-- A point of the level set is a limit of interior points of the sublevel set seen in a
chart. -/
theorem mem_closure_interior_endRegion (D : LevelCollar o f c) {j : ι} {z : ℂ} (hz : z ≠ 0)
    (hfz : f (e j z) = c) :
    z ∈ closure (interior (endRegion (e j) f c)) := by
  obtain ⟨y, -, hy⟩ := h.exists_β_eq D hz hfz
  refine mem_closure_iff_nhds.2 fun t ht => ?_
  obtain ⟨η, hη, hηδ, hmem⟩ := hy t ht
  have hs : |-(η / 2)| < η := by
    rw [abs_neg, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  obtain ⟨w, hw, hw0, hws⟩ := hmem (-(η / 2)) hs
  refine ⟨w, hw, h.subset_interior_endRegion j ⟨hw0, ?_⟩⟩
  rw [hws, D.f_β (-(η / 2), y) (hs.trans_le hηδ)]
  have h2 : (0 : ℝ) < η / 2 := half_pos hη
  simp only
  linarith

/-- The sublevel set of a bicollared level in the ends, seen in an end chart, is a neighbourhood
of infinity whose boundary curves are the circles of the level set in the image of the chart. -/
theorem isEndRegion (D : LevelCollar o f c) (j : ι) :
    IsEndRegion (endRegion (e j) f c)
      (fun C : {C : ConnectedComponents D.L.carrier // D.circle C ⊆ (e j).target} =>
        (e j).symm '' D.circle C) := by
  have he := h.isEndCharts
  refine ⟨h.isClosed_endRegion j, fun h0 => h0.1 rfl, h.isBounded_compl_endRegion j, ?_, ?_,
    ?_, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    obtain ⟨γ, hγ, hinj, hr⟩ := D.exists_param C
    have hmem : ∀ θ, γ θ ∈ (e j).target := fun θ => hC (hr ▸ mem_range_self θ)
    refine ⟨fun θ => (e j).symm (γ θ), (e j).symm.continuousOn.comp_continuous hγ hmem,
      fun θ θ' hθ => hinj ((e j).symm.injOn (hmem θ) (hmem θ') hθ), ?_⟩
    show range ((e j).symm ∘ γ) = (e j).symm '' D.circle C
    rw [range_comp, hr]
  · rintro ⟨C, hC⟩ ⟨C', hC'⟩ hne
    show Disjoint ((e j).symm '' D.circle C) ((e j).symm '' D.circle C')
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
    have hxx : x' = x := (e j).symm.injOn (hC' hx') (hC hx) heq
    subst hxx
    have hCC : C = C' := by
      by_contra hne'
      exact (D.disjoint_circle hne').le_bot ⟨hx, hx'⟩
    exact hne (Subtype.ext hCC)
  · ext z
    constructor
    · intro hz
      obtain ⟨hz0, hfz⟩ := h.frontier_endRegion_subset j hz
      obtain ⟨C, hC⟩ := D.exists_mem_circle hfz
      exact Set.mem_iUnion.2 ⟨⟨C, h.circle_subset_target D hC (he.mem_target hz0)⟩, e j z, hC,
        (e j).left_inv (he.mem_source hz0)⟩
    · intro hz
      obtain ⟨⟨C, hCsub⟩, x, hx, rfl⟩ := Set.mem_iUnion.1 hz
      have hxt : x ∈ (e j).target := hCsub hx
      have hz0 : (e j).symm x ≠ 0 := he.ne_zero_of_mem_source ((e j).map_target hxt)
      have hfz : f (e j ((e j).symm x)) = c := by
        rw [(e j).right_inv hxt]
        exact D.f_eq_of_mem_circle hx
      exact ⟨subset_closure ⟨hz0, hfz.le⟩, h.notMem_interior_endRegion D hz0 hfz⟩
  · intro z hz
    obtain ⟨hz0, hfz⟩ := h.frontier_endRegion_subset j hz
    exact h.mem_closure_interior_endRegion D hz0 hfz
  · intro z hz
    obtain ⟨hz0, hfz⟩ := h.frontier_endRegion_subset j hz
    obtain ⟨y, hy, -⟩ := h.exists_β_eq D hz0 hfz
    have htarget : (e j).target ∈ 𝓝 (D.β (0, y)) :=
      (e j).open_target.mem_nhds (hy ▸ he.mem_target hz0)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1
      ((D.continuousAt_β (D.abs_zero_lt y)).preimage_mem_nhds htarget)
    obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhds_iff.1 hu
    have hlc : LocallyConnectedSpace D.L.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) D.L.carrier
    obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVv⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.1 hv
    set η : ℝ := min η₀ D.δ with hηdef
    have hη : 0 < η := lt_min hη₀ D.δ_pos
    have hP : ∀ p ∈ Ioo (-η) η ×ˢ V, |p.1| < D.δ := fun p hp =>
      (abs_lt.2 hp.1).trans_le (min_le_right _ _)
    have hPt : ∀ p ∈ Ioo (-η) η ×ˢ V, D.β p ∈ (e j).target := by
      intro p hp
      refine huv ⟨hball ?_, hVv hp.2⟩
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.2 hp.1).trans_le (min_le_left _ _)
    have hchar : ∀ p ∈ Ioo (-η) η ×ˢ V, (e j).symm (D.β p) ≠ 0 ∧
        f (e j ((e j).symm (D.β p))) = c + p.1 := fun p hp =>
      ⟨he.ne_zero_of_mem_source ((e j).map_target (hPt p hp)), by
        rw [(e j).right_inv (hPt p hp), D.f_β p (hP p hp)]⟩
    have hBopen : IsOpen (D.β '' (Ioo (-η) η ×ˢ V)) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      exact D.image_mem_nhds (hP p hp) ((isOpen_Ioo.prod hVo).mem_nhds hp)
    have hBsub : D.β '' (Ioo (-η) η ×ˢ V) ⊆ (e j).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact hPt p hp
    have hpre : ∀ a b : ℝ, -η ≤ a → b ≤ η →
        IsPreconnected ((e j).symm '' (D.β '' (Ioo a b ×ˢ V))) := by
      intro a b ha hb
      have hsub : Ioo a b ×ˢ V ⊆ Ioo (-η) η ×ˢ V :=
        prod_mono (Ioo_subset_Ioo ha hb) subset_rfl
      refine ((isPreconnected_Ioo.prod hVc.isPreconnected).image _ fun p hp =>
        (D.continuousAt_β (hP p (hsub hp))).continuousWithinAt).image _
        ((e j).symm.continuousOn.mono ?_)
      rintro _ ⟨p, hp, rfl⟩
      exact hPt p (hsub hp)
    refine ⟨(e j).symm '' (D.β '' (Ioo (-η) η ×ˢ V)),
      (e j).symm.isOpen_image_of_subset_source hBopen hBsub, ?_, ?_, ?_⟩
    · exact ⟨D.β (0, y), ⟨(0, y), ⟨⟨neg_lt_zero.2 hη, hη⟩, hyV⟩, rfl⟩, by
        rw [hy, (e j).left_inv (he.mem_source hz0)]⟩
    · have heq : (e j).symm '' (D.β '' (Ioo (-η) η ×ˢ V)) \ endRegion (e j) f c =
          (e j).symm '' (D.β '' (Ioo 0 η ×ˢ V)) := by
        ext w
        constructor
        · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hwA⟩
          refine ⟨_, ⟨p, ⟨⟨?_, hp.1.2⟩, hp.2⟩, rfl⟩, rfl⟩
          by_contra hle
          refine hwA ⟨(hchar p hp).1, ?_⟩
          rw [(hchar p hp).2]
          linarith [not_lt.1 hle]
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hp' : p ∈ Ioo (-η) η ×ˢ V :=
            ⟨⟨(neg_lt_zero.2 hη).trans hp.1.1, hp.1.2⟩, hp.2⟩
          refine ⟨⟨_, ⟨p, hp', rfl⟩, rfl⟩, fun hwA => ?_⟩
          have h1 := hwA.2
          rw [(hchar p hp').2] at h1
          linarith [hp.1.1]
      rw [heq]
      exact hpre 0 η (neg_nonpos.2 hη.le) le_rfl
    · have heq : (e j).symm '' (D.β '' (Ioo (-η) η ×ˢ V)) ∩ interior (endRegion (e j) f c) =
          (e j).symm '' (D.β '' (Ioo (-η) 0 ×ˢ V)) := by
        ext w
        constructor
        · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hwA⟩
          refine ⟨_, ⟨p, ⟨⟨hp.1.1, ?_⟩, hp.2⟩, rfl⟩, rfl⟩
          have h1 := (interior_subset hwA).2
          rw [(hchar p hp).2] at h1
          refine lt_of_le_of_ne (by linarith) fun h0 => ?_
          refine h.notMem_interior_endRegion D (hchar p hp).1 ?_ hwA
          rw [(hchar p hp).2, h0, add_zero]
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hp' : p ∈ Ioo (-η) η ×ˢ V :=
            ⟨⟨hp.1.1, hp.1.2.trans hη⟩, hp.2⟩
          refine ⟨⟨_, ⟨p, hp', rfl⟩, rfl⟩, h.subset_interior_endRegion j ⟨(hchar p hp').1, ?_⟩⟩
          rw [(hchar p hp').2]
          linarith [hp.1.2]
      rw [heq]
      exact hpre (-η) 0 le_rfl hη.le

/-- **The circle that cuts off a puncture.**  At a bicollared level in the ends, the curve that
cuts off the puncture of an end is, in the end chart, one of the circles of the level set.  It is
a Jordan curve with the puncture inside, and near the curve its inside is the region `c < f`. -/
theorem exists_circle (D : LevelCollar o f c) (j : ι) :
    ∃ C : ConnectedComponents D.L.carrier, D.circle C ⊆ (e j).target ∧
      endCurve (e j) f c = (e j).symm '' D.circle C ∧ IsJordanCurve (endCurve (e j) f c) ∧
      (0 : ℂ) ∈ inside (endCurve (e j) f c) ∧
      ∀ x ∈ endCurve (e j) f c, ∃ N : Set ℂ, IsOpen N ∧ x ∈ N ∧
        N ∩ inside (endCurve (e j) f c) = N \ endRegion (e j) f c := by
  have hreg := h.isEndRegion D j
  obtain ⟨⟨C, hC⟩, hfr, -, -, h0, hN⟩ := hreg.exists_frontier_farSide_eq
  have hcurve : endCurve (e j) f c = (e j).symm '' D.circle C := hfr
  refine ⟨C, hC, hcurve, ?_, ?_, ?_⟩
  · rw [hcurve]
    exact hreg.isJordanCurve ⟨C, hC⟩
  · rw [hcurve]
    exact h0
  · rw [hcurve]
    exact hN

/-- The component of the level manifold of a bicollar whose circle cuts off the puncture `j`. -/
def endComponent (D : LevelCollar o f c) (j : ι) : ConnectedComponents D.L.carrier :=
  Classical.choose (h.exists_circle D j)

/-- The circle over the component chosen for the puncture `j` lies in the target of the end chart `e
j`. -/
theorem circle_endComponent_subset (D : LevelCollar o f c) (j : ι) :
    D.circle (h.endComponent D j) ⊆ (e j).target :=
  (Classical.choose_spec (h.exists_circle D j)).1

/-- The curve that cuts off the puncture `j` is the image under the inverse of the end chart `e j`
of the circle over the component chosen for `j`. -/
theorem endCurve_eq (D : LevelCollar o f c) (j : ι) :
    endCurve (e j) f c = (e j).symm '' D.circle (h.endComponent D j) :=
  (Classical.choose_spec (h.exists_circle D j)).2.1

/-- At a bicollared level in the ends, the curve that cuts off a puncture is a Jordan curve. -/
theorem isJordanCurve_endCurve (D : LevelCollar o f c) (j : ι) :
    IsJordanCurve (endCurve (e j) f c) :=
  (Classical.choose_spec (h.exists_circle D j)).2.2.1

/-- At a bicollared level in the ends, the puncture lies inside the curve that cuts it off. -/
theorem zero_mem_inside_endCurve (D : LevelCollar o f c) (j : ι) :
    (0 : ℂ) ∈ inside (endCurve (e j) f c) :=
  (Classical.choose_spec (h.exists_circle D j)).2.2.2.1

/-- At a bicollared level in the ends, every point of the curve that cuts off a puncture has an open
neighbourhood in which the inside of the curve is the complement of the sublevel set seen in the end
chart. -/
theorem exists_nhds_inter_inside_endCurve (D : LevelCollar o f c) (j : ι) :
    ∀ x ∈ endCurve (e j) f c, ∃ N : Set ℂ, IsOpen N ∧ x ∈ N ∧
      N ∩ inside (endCurve (e j) f c) = N \ endRegion (e j) f c :=
  (Classical.choose_spec (h.exists_circle D j)).2.2.2.2

/-- The image under the end chart of the curve that cuts off the puncture is the circle of the
level set over the chosen component. -/
theorem image_endCurve (D : LevelCollar o f c) (j : ι) :
    e j '' endCurve (e j) f c = D.circle (h.endComponent D j) := by
  rw [h.endCurve_eq D j]
  ext x
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    rwa [(e j).right_inv (h.circle_endComponent_subset D j hx')]
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, (e j).right_inv (h.circle_endComponent_subset D j hx)⟩

/-- The piece cut off at a bicollared level in the ends is compact. -/
theorem isCompact_endPiece [Finite ι] (D : LevelCollar o f c) : IsCompact (endPiece e f c) := by
  have hnhds : ⋂ j, inside (endCurve (e j) f c) ∈ 𝓝 (0 : ℂ) :=
    Filter.iInter_mem.2 fun j =>
      (isOpen_inside (isClosed_endCurve (e j) f c)).mem_nhds (h.zero_mem_inside_endCurve D j)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine (h.isEndCharts.isCompact_compl r hr).of_isClosed_subset h.isClosed_endPiece ?_
  refine compl_subset_compl.2 (iUnion_mono fun j => image_mono ?_)
  exact fun z hz => ⟨mem_iInter.1 (hball hz.1) j, hz.2⟩

/-- The frontier of the piece cut off at a bicollared level in the ends is the union of the
circles that cut off the punctures. -/
theorem frontier_endPiece [T2Space F] [LocallyCompactSpace F] [Finite ι]
    (D : LevelCollar o f c) :
    frontier (endPiece e f c) = ⋃ j, D.circle (h.endComponent D j) := by
  ext x
  rw [h.isClosed_endPiece.frontier_eq, mem_sdiff, h.interior_endPiece]
  simp only [endPiece, mem_compl_iff, not_not, Set.mem_iUnion]
  constructor
  · rintro ⟨hx, j, z, hz, rfl⟩
    have hzcl : z ∈ inside (endCurve (e j) f c) ∪ endCurve (e j) f c :=
      (h.isJordanCurve_endCurve D j).closure_inside ▸ hz.1
    rcases hzcl with hzin | hzσ
    · exact absurd ⟨j, z, ⟨hzin, hz.2⟩, rfl⟩ hx
    · exact ⟨j, h.image_endCurve D j ▸ mem_image_of_mem _ hzσ⟩
  · rintro ⟨j, hxj⟩
    rw [← h.image_endCurve D j] at hxj
    obtain ⟨z, hz, rfl⟩ := hxj
    have hz0 : z ≠ 0 := (h.endCurve_subset j hz).1
    refine ⟨?_, j, z, ⟨?_, hz0⟩, rfl⟩
    · rintro ⟨i, w, hw, hwz⟩
      obtain ⟨rfl, rfl⟩ := h.isEndCharts.eq_of_apply_eq hw.2 hz0 hwz
      exact (disjoint_inside _).le_bot ⟨hw.1, hz⟩
    · rw [(h.isJordanCurve_endCurve D j).closure_inside]
      exact Or.inr hz

/-- The bicollar over the circle that cuts off a puncture, seen in the end chart: its zero
section is the curve that cuts off the puncture, and for small times it stays in any given
neighbourhood of the point on the curve. -/
theorem exists_forall_symm_β_mem (D : LevelCollar o f c) {j : ι} {y : D.L.carrier}
    (hy : ConnectedComponents.mk y = h.endComponent D j) :
    (e j).symm (D.β (0, y)) ∈ endCurve (e j) f c ∧
      ∀ t ∈ 𝓝 ((e j).symm (D.β (0, y))), ∃ η : ℝ, 0 < η ∧ η ≤ D.δ ∧
        ∀ s : ℝ, |s| < η → D.β (s, y) ∈ (e j).target ∧ (e j).symm (D.β (s, y)) ∈ t := by
  have he := h.isEndCharts
  have hx₀ : D.β (0, y) ∈ D.circle (h.endComponent D j) := hy ▸ D.mem_circle_mk y
  have hx₀t : D.β (0, y) ∈ (e j).target := h.circle_endComponent_subset D j hx₀
  have hz₀σ : (e j).symm (D.β (0, y)) ∈ endCurve (e j) f c := by
    rw [h.endCurve_eq D j]
    exact mem_image_of_mem _ hx₀
  refine ⟨hz₀σ, fun t ht => ?_⟩
  obtain ⟨y', hy', hline⟩ := h.exists_β_eq D (h.endCurve_subset j hz₀σ).1
    (h.endCurve_subset j hz₀σ).2
  rw [(e j).right_inv hx₀t] at hy'
  obtain rfl : y = y' :=
    (Prod.mk.inj (D.injOn_β (D.abs_zero_lt y) (D.abs_zero_lt y') hy'.symm)).2
  obtain ⟨η, hη, hηδ, hmem⟩ := hline t ht
  refine ⟨η, hη, hηδ, fun s hs => ?_⟩
  obtain ⟨w, hwt, hw0, hw⟩ := hmem s hs
  rw [← hw]
  exact ⟨he.mem_target hw0, by rwa [(e j).left_inv (he.mem_source hw0)]⟩

/-- For positive times the bicollar over the circle that cuts off a puncture runs, in the end
chart, inside the curve that cuts off the puncture. -/
theorem symm_β_mem_inside (D : LevelCollar o f c) {j : ι} {y : D.L.carrier}
    (hy : ConnectedComponents.mk y = h.endComponent D j) {s : ℝ} (hs0 : 0 < s) (hs : s < D.δ) :
    D.β (s, y) ∈ (e j).target ∧ (e j).symm (D.β (s, y)) ∈ inside (endCurve (e j) f c) := by
  have he := h.isEndCharts
  obtain ⟨hz₀σ, hline⟩ := h.exists_forall_symm_β_mem D hy
  obtain ⟨N, hNo, hz₀N, hNeq⟩ := h.exists_nhds_inter_inside_endCurve D j _ hz₀σ
  obtain ⟨η, hη, hηδ, hmem⟩ := hline N (hNo.mem_nhds hz₀N)
  have hη2 : (0 : ℝ) < η / 2 := half_pos hη
  have hη2' : η / 2 < η := half_lt_self hη
  have hTδ : ∀ p ∈ Ioo 0 D.δ ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j}),
      |p.1| < D.δ := fun p hp => abs_lt.2 ⟨(neg_lt_zero.2 D.δ_pos).trans hp.1.1, hp.1.2⟩
  have hT := D.isPreconnected_image_Ioo (h.endComponent D j) (neg_nonpos.2 D.δ_pos.le) le_rfl
  have hTsub : D.β '' (Ioo 0 D.δ ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j})) ⊆
      ⋃ i, (e i).target := by
    rintro _ ⟨p, hp, rfl⟩
    refine h.mem_iUnion_target ?_
    rw [D.f_β p (hTδ p hp)]
    linarith [hp.1.1]
  have hTσ : Disjoint (D.β '' (Ioo 0 D.δ ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j})))
      (e j '' endCurve (e j) f c) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hzp⟩
    have h1 := (h.endCurve_subset j hz).2
    rw [hzp, D.f_β p (hTδ p hp)] at h1
    linarith [hp.1.1]
  have hs₁ : |η / 2| < η := by rwa [abs_of_pos hη2]
  obtain ⟨hwt, hwN⟩ := hmem (η / 2) hs₁
  have hwT : D.β (η / 2, y) ∈
      D.β '' (Ioo 0 D.δ ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j})) :=
    ⟨(η / 2, y), ⟨⟨hη2, hη2'.trans_le hηδ⟩, hy⟩, rfl⟩
  have hwin : (e j).symm (D.β (η / 2, y)) ∈ inside (endCurve (e j) f c) := by
    have hwNA : (e j).symm (D.β (η / 2, y)) ∈ N \ endRegion (e j) f c := by
      refine ⟨hwN, fun hA => ?_⟩
      have h1 := hA.2
      rw [(e j).right_inv hwt, D.f_β (η / 2, y) (hs₁.trans_le hηδ)] at h1
      simp only at h1
      linarith
    rw [← hNeq] at hwNA
    exact hwNA.2
  have hsT : D.β (s, y) ∈
      D.β '' (Ioo 0 D.δ ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j})) :=
    ⟨(s, y), ⟨⟨hs0, hs⟩, hy⟩, rfl⟩
  exact ⟨he.subset_target_of_mem hT hTsub hwT hwt hsT,
    he.symm_image_subset_inside hT hTsub hTσ hwT hwt hwin ⟨_, hsT, rfl⟩⟩

/-- **The piece is the region `f ≤ c` near its boundary circles.**  Along the circle that cuts
off a puncture, the bicollar of the level enters the piece exactly for nonpositive times. -/
theorem β_mem_endPiece_iff [T2Space F] [LocallyCompactSpace F] [Finite ι]
    (D : LevelCollar o f c) {j : ι} {y : D.L.carrier}
    (hy : ConnectedComponents.mk y = h.endComponent D j) {s : ℝ} (hs : |s| < D.δ) :
    D.β (s, y) ∈ endPiece e f c ↔ s ≤ 0 := by
  have he := h.isEndCharts
  have hx₀ : D.β (0, y) ∈ D.circle (h.endComponent D j) := hy ▸ D.mem_circle_mk y
  obtain ⟨z₀, hz₀σ, hz₀⟩ : ∃ z₀ ∈ endCurve (e j) f c, e j z₀ = D.β (0, y) := by
    rw [← h.image_endCurve D j] at hx₀
    exact hx₀
  have hz₀0 : z₀ ≠ 0 := (h.endCurve_subset j hz₀σ).1
  obtain ⟨N, hNo, hz₀N, hNeq⟩ := h.exists_nhds_inter_inside_endCurve D j z₀ hz₀σ
  obtain ⟨y', hy', hline⟩ := h.exists_β_eq D hz₀0 (h.endCurve_subset j hz₀σ).2
  obtain rfl : y = y' :=
    (Prod.mk.inj (D.injOn_β (D.abs_zero_lt y) (D.abs_zero_lt y') (hz₀.symm.trans hy'.symm))).2
  obtain ⟨η, hη, hηδ, hmem⟩ := hline N (hNo.mem_nhds hz₀N)
  have hpreC : IsPreconnected (ConnectedComponents.mk ⁻¹' {h.endComponent D j}) := by
    rw [← hy, connectedComponents_preimage_singleton]
    exact isPreconnected_connectedComponent
  have hfσ : ∀ z ∈ endCurve (e j) f c, f (e j z) = c := fun z hz => (h.endCurve_subset j hz).2
  have hη2 : (0 : ℝ) < η / 2 := half_pos hη
  have hη2' : η / 2 < η := half_lt_self hη
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · -- negative times stay in the piece
    have hTδ : ∀ p ∈ Ioo (-D.δ) 0 ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j}),
        |p.1| < D.δ := fun p hp => abs_lt.2 ⟨hp.1.1, hp.1.2.trans D.δ_pos⟩
    have hT : IsPreconnected
        (D.β '' (Ioo (-D.δ) 0 ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j}))) :=
      (isPreconnected_Ioo.prod hpreC).image _ fun p hp =>
        (D.continuousAt_β (hTδ p hp)).continuousWithinAt
    have hTfr : Disjoint
        (D.β '' (Ioo (-D.δ) 0 ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j})))
        (frontier (endPiece e f c)) := by
      rw [h.frontier_endPiece D, Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      have h1 := D.f_eq_of_mem_circle hi
      rw [D.f_β p (hTδ p hp)] at h1
      linarith [hp.1.2]
    have hcov : D.β '' (Ioo (-D.δ) 0 ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j})) ⊆
        interior (endPiece e f c) ∪ (endPiece e f c)ᶜ := by
      intro x hx
      by_cases hxW : x ∈ endPiece e f c
      · refine Or.inl ?_
        by_contra hxi
        exact hTfr.le_bot ⟨hx, by rw [h.isClosed_endPiece.frontier_eq]; exact ⟨hxW, hxi⟩⟩
      · exact Or.inr hxW
    have hs₂ : |-(η / 2)| < η := by rwa [abs_neg, abs_of_pos hη2]
    obtain ⟨w, hwN, hw0, hw⟩ := hmem (-(η / 2)) hs₂
    have hwT : D.β (-(η / 2), y) ∈
        D.β '' (Ioo (-D.δ) 0 ×ˢ (ConnectedComponents.mk ⁻¹' {h.endComponent D j})) :=
      ⟨(-(η / 2), y), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
    have hwA : w ∈ endRegion (e j) f c := by
      refine ⟨hw0, ?_⟩
      rw [hw, D.f_β (-(η / 2), y) (hs₂.trans_le hηδ)]
      simp only
      linarith
    have hwin : w ∉ inside (endCurve (e j) f c) := by
      intro hin
      have hwNi : w ∈ N ∩ inside (endCurve (e j) f c) := ⟨hwN, hin⟩
      rw [hNeq] at hwNi
      exact hwNi.2 hwA
    have hwW : D.β (-(η / 2), y) ∈ endPiece e f c := by
      intro hmem'
      obtain ⟨i, w', hw', hw'w⟩ := Set.mem_iUnion.1 hmem'
      rw [← hw] at hw'w
      obtain ⟨rfl, rfl⟩ := he.eq_of_apply_eq hw'.2 hw0 hw'w
      exact hwin hw'.1
    rcases hT.subset_or_subset isOpen_interior h.isClosed_endPiece.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcov with h1 | h2
    · exact iff_of_true (interior_subset (h1 ⟨(s, y), ⟨⟨(abs_lt.1 hs).1, hs0⟩, hy⟩, rfl⟩)) hs0.le
    · exact absurd hwW (h2 hwT)
  · -- the circle itself is in the piece
    refine iff_of_true (h.isClosed_endPiece.frontier_subset ?_) le_rfl
    rw [h.frontier_endPiece D]
    exact Set.mem_iUnion.2 ⟨j, hx₀⟩
  · -- positive times leave the piece
    obtain ⟨ht, hin⟩ := h.symm_β_mem_inside D hy hs0 (abs_lt.1 hs).2
    refine iff_of_false (fun hW => ?_) (not_le.2 hs0)
    have hW' : D.β (s, y) ∉ ⋃ j, e j '' (inside (endCurve (e j) f c) \ {0}) := hW
    exact hW' (Set.mem_iUnion.2 ⟨j, (e j).symm (D.β (s, y)),
      ⟨hin, he.ne_zero_of_mem_source ((e j).map_target ht)⟩, (e j).right_inv ht⟩)

/-- A point of the piece cut off at a bicollared level where `f` is below the level is an
interior point of the piece. -/
theorem mem_interior_endPiece_of_lt [T2Space F] [LocallyCompactSpace F] [Finite ι]
    (D : LevelCollar o f c) {x : F} (hx : x ∈ endPiece e f c) (hfx : f x < c) :
    x ∈ interior (endPiece e f c) := by
  by_contra hxi
  have hfr : x ∈ frontier (endPiece e f c) := by
    rw [h.isClosed_endPiece.frontier_eq]
    exact ⟨hx, hxi⟩
  rw [h.frontier_endPiece D] at hfr
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hfr
  exact hfx.ne (D.f_eq_of_mem_circle hj)

/-! ### Two levels: nested pieces and the annuli between them -/

section TwoLevels

variable {c' : ℝ} (h' : IsEndLevel e f c')
include h'

/-- The curve cutting off a puncture at a higher level lies inside the one at a lower level. -/
theorem endCurve_subset_inside (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c')
    (j : ι) : endCurve (e j) f c' ⊆ inside (endCurve (e j) f c) := by
  refine (h.isEndRegion D j).frontier_farSide_subset_inside (h'.isEndRegion D' j) ?_ ?_
  · exact fun z hz => ⟨hz.1, hz.2.trans hcc.le⟩
  · rw [Set.disjoint_left]
    intro z hz hz'
    have h1 := (h.frontier_endRegion_subset j hz).2
    have h2 := (h'.frontier_endRegion_subset j hz').2
    linarith

/-- The closed disc bounded by the curve cutting off a puncture at a higher level lies inside
the curve at a lower level. -/
theorem closure_inside_endCurve_subset (D : LevelCollar o f c) (D' : LevelCollar o f c')
    (hcc : c < c') (j : ι) :
    closure (inside (endCurve (e j) f c')) ⊆ inside (endCurve (e j) f c) := by
  have hJ := h.isJordanCurve_endCurve D j
  have hJ' := h'.isJordanCurve_endCurve D' j
  have hsub := h.endCurve_subset_inside h' D D' hcc j
  have hcell : cell (endCurve (e j) f c') ⊆ cell (endCurve (e j) f c) :=
    hJ.cell_subset_of_subset_inside hJ' hsub
  rw [hJ'.closure_inside]
  refine union_subset ?_ hsub
  have h1 : inside (endCurve (e j) f c') ⊆ interior (cell (endCurve (e j) f c)) :=
    interior_maximal ((inside_subset_cell _).trans hcell) hJ'.isOpen_inside
  rwa [hJ.interior_cell] at h1

/-- The curve cutting off a puncture at a lower level lies outside the one at a higher level. -/
theorem endCurve_subset_outside (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c')
    (j : ι) : endCurve (e j) f c ⊆ outside (endCurve (e j) f c') := by
  intro z hz
  have hzin : z ∉ closure (inside (endCurve (e j) f c')) := fun hzc =>
    (disjoint_inside _).le_bot ⟨h.closure_inside_endCurve_subset h' D D' hcc j hzc, hz⟩
  rw [(h'.isJordanCurve_endCurve D' j).closure_inside] at hzin
  rcases mem_inside_or_mem_outside (fun hz' => hzin (Or.inr hz')) with h1 | h1
  · exact absurd (Or.inl h1) hzin
  · exact h1

/-- **The pieces are nested.**  The piece cut off at a level lies in the interior of the piece
cut off at a higher level. -/
theorem endPiece_subset_interior [T2Space F] [LocallyCompactSpace F] [Finite ι]
    (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c') :
    endPiece e f c ⊆ interior (endPiece e f c') := by
  rw [h'.interior_endPiece, endPiece]
  refine compl_subset_compl.2 (iUnion_mono fun j => image_mono ?_)
  exact fun z hz => ⟨h.closure_inside_endCurve_subset h' D D' hcc j hz.1, hz.2⟩

omit h in
/-- The annulus of an end between two levels lies in the image of the end chart. -/
theorem endAnnulus_subset_target (D' : LevelCollar o f c') (j : ι) :
    endAnnulus (e j) f c c' ⊆ (e j).target := by
  rintro _ ⟨z, hz, rfl⟩
  exact h'.isEndCharts.mem_target fun h0 => hz.2 (h0 ▸ h'.zero_mem_inside_endCurve D' j)

/-- The annulus of an end between two levels is compact. -/
theorem isCompact_endAnnulus (D' : LevelCollar o f c') (j : ι) :
    IsCompact (endAnnulus (e j) f c c') := by
  have hcomp : IsCompact (closure (inside (endCurve (e j) f c)) \ inside (endCurve (e j) f c')) :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_closure.sdiff (isOpen_inside (isClosed_endCurve (e j) f c')))
      ((h.isBounded_inside_endCurve j).closure.subset sdiff_subset)
  refine hcomp.image_of_continuousOn ((e j).continuousOn.mono fun z hz => ?_)
  exact h'.isEndCharts.mem_source fun h0 => hz.2 (h0 ▸ h'.zero_mem_inside_endCurve D' j)

/-- **The annulus of an end between two levels is an annulus**: it is homeomorphic to the
product of the circle and the unit interval. -/
theorem nonempty_homeomorph_endAnnulus [T2Space F] (D : LevelCollar o f c)
    (D' : LevelCollar o f c') (hcc : c < c') (j : ι) :
    Nonempty (endAnnulus (e j) f c c' ≃ₜ Circle × Icc (0 : ℝ) 1) := by
  obtain ⟨γ, hγ, hγinj, hγr⟩ := h'.isJordanCurve_endCurve D' j
  have h0 : (0 : ℂ) ∈ inside (range γ) := hγr ▸ h'.zero_mem_inside_endCurve D' j
  have h01 : range γ ⊆ inside (endCurve (e j) f c) :=
    hγr ▸ h.endCurve_subset_inside h' D D' hcc j
  obtain ⟨G, hGc, hGi, hGim, -, -⟩ :=
    exists_annulus_map_nested hγ hγinj h0 (h.isJordanCurve_endCurve D j) h01
  rw [hγr, ← (h.isJordanCurve_endCurve D j).closure_inside] at hGc hGi hGim
  set R : Set ℂ := closure (inside (endCurve (e j) f c)) \ inside (endCurve (e j) f c') with hR
  have hRs : R ⊆ (e j).source := fun z hz =>
    h'.isEndCharts.mem_source fun h0 => hz.2 (h0 ▸ h'.zero_mem_inside_endCurve D' j)
  have hRc : IsCompact R :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_closure.sdiff (isOpen_inside (isClosed_endCurve (e j) f c')))
      ((h.isBounded_inside_endCurve j).closure.subset sdiff_subset)
  have : CompactSpace R := isCompact_iff_compactSpace.1 hRc
  -- the chart maps the region homeomorphically onto the annulus
  let φ : R → endAnnulus (e j) f c c' := fun z => ⟨e j z, mem_image_of_mem _ z.2⟩
  have hφc : Continuous φ :=
    Continuous.subtype_mk (((e j).continuousOn.mono hRs).domRestrict) _
  have hφb : Function.Bijective φ := by
    refine ⟨fun z z' hzz => Subtype.ext ?_, ?_⟩
    · exact (e j).injOn (hRs z.2) (hRs z'.2) (congrArg Subtype.val hzz)
    · rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  -- the annulus map maps the region homeomorphically onto the cylinder
  have hGmem : ∀ z : R, (G z).2 ∈ Icc (0 : ℝ) 1 := fun z =>
    (hGim ▸ mem_image_of_mem G z.2 : G z ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1).2
  let ψ : R → Circle × Icc (0 : ℝ) 1 := fun z => ((G z).1, ⟨(G z).2, hGmem z⟩)
  have hψc : Continuous ψ :=
    (continuous_fst.comp hGc.domRestrict).prodMk
      (Continuous.subtype_mk (continuous_snd.comp hGc.domRestrict) _)
  have hψb : Function.Bijective ψ := by
    refine ⟨fun z z' hzz => Subtype.ext (hGi z.2 z'.2 ?_), ?_⟩
    · have h1 : (G z).1 = (G z').1 :=
        congrArg (fun q : Circle × Icc (0 : ℝ) 1 => q.1) hzz
      have h2 : (G z).2 = (G z').2 :=
        congrArg (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ)) hzz
      exact Prod.ext h1 h2
    · rintro ⟨θ, t⟩
      have hmem : (θ, (t : ℝ)) ∈ G '' R := by
        rw [hGim]
        exact ⟨mem_univ _, t.2⟩
      obtain ⟨z, hz, hGz⟩ := hmem
      refine ⟨⟨z, hz⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
      · show (G z).1 = θ
        exact congrArg Prod.fst hGz
      · show (G z).2 = (t : ℝ)
        exact congrArg Prod.snd hGz
  exact ⟨((isHomeomorph_iff_continuous_bijective.2 ⟨hφc, hφb⟩).homeomorph φ).symm.trans
    ((isHomeomorph_iff_continuous_bijective.2 ⟨hψc, hψb⟩).homeomorph ψ)⟩

omit h in
/-- The annuli of different ends are disjoint. -/
theorem disjoint_endAnnulus (D' : LevelCollar o f c') {i j : ι} (hij : i ≠ j) :
    Disjoint (endAnnulus (e i) f c c') (endAnnulus (e j) f c c') :=
  (h'.isEndCharts.pairwise_disjoint hij).mono (h'.endAnnulus_subset_target D' i)
    (h'.endAnnulus_subset_target D' j)

/-- The frontier of the annulus of an end between two levels lies in the two circles that cut
off the puncture at these levels. -/
theorem frontier_endAnnulus_subset [T2Space F] (D : LevelCollar o f c) (D' : LevelCollar o f c')
    (j : ι) : frontier (endAnnulus (e j) f c c') ⊆
      D.circle (h.endComponent D j) ∪ D'.circle (h'.endComponent D' j) := by
  intro x hx
  rw [(h.isCompact_endAnnulus h' D' j).isClosed.frontier_eq] at hx
  obtain ⟨⟨z, hz, rfl⟩, hxi⟩ := hx
  have hz1 := hz.1
  rw [(h.isJordanCurve_endCurve D j).closure_inside] at hz1
  rcases hz1 with hzin | hzσ
  · by_cases hzσ' : z ∈ endCurve (e j) f c'
    · exact Or.inr (h'.image_endCurve D' j ▸ mem_image_of_mem _ hzσ')
    · exfalso
      have hzout : z ∈ outside (endCurve (e j) f c') :=
        (mem_inside_or_mem_outside hzσ').resolve_left hz.2
      refine hxi (mem_interior.2 ⟨e j '' (inside (endCurve (e j) f c) ∩
        outside (endCurve (e j) f c')), ?_, ?_, mem_image_of_mem _ ⟨hzin, hzout⟩⟩)
      · exact image_mono fun w hw => ⟨subset_closure hw.1, fun hin =>
          (disjoint_inside_outside _).le_bot ⟨hin, hw.2⟩⟩
      · refine (e j).isOpen_image_of_subset_source
          ((isOpen_inside (isClosed_endCurve _ _ _)).inter
            (isOpen_outside (isClosed_endCurve _ _ _))) fun w hw => ?_
        exact h'.isEndCharts.mem_source fun h0 => (disjoint_inside_outside _).le_bot
          ⟨h0 ▸ h'.zero_mem_inside_endCurve D' j, hw.2⟩
  · exact Or.inl (h.image_endCurve D j ▸ mem_image_of_mem _ hzσ)

/-- **The annulus lies above the lower level near its inner circle.**  Along the circle that
cuts off a puncture at the lower level, the bicollar of that level enters the annulus exactly
for nonnegative times. -/
theorem β_mem_endAnnulus_iff [T2Space F] [LocallyCompactSpace F] [Finite ι]
    (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c') {j : ι} {y : D.L.carrier}
    (hy : ConnectedComponents.mk y = h.endComponent D j) {s : ℝ} (hs : |s| < D.δ)
    (hsc : s < c' - c) : D.β (s, y) ∈ endAnnulus (e j) f c c' ↔ 0 ≤ s := by
  have he := h.isEndCharts
  obtain ⟨hz₀σ, hline⟩ := h.exists_forall_symm_β_mem D hy
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · refine iff_of_false ?_ (not_le.2 hs0)
    rintro ⟨z, hz, hzs⟩
    have hW : D.β (s, y) ∈ endPiece e f c := (h.β_mem_endPiece_iff D hy hs).2 hs0.le
    have hz0 : z ≠ 0 := fun h0 => hz.2 (h0 ▸ h'.zero_mem_inside_endCurve D' j)
    have hz1 := hz.1
    rw [(h.isJordanCurve_endCurve D j).closure_inside] at hz1
    rcases hz1 with hzin | hzσ
    · exact hW (Set.mem_iUnion.2 ⟨j, z, ⟨hzin, hz0⟩, hzs⟩)
    · have h1 := (h.endCurve_subset j hzσ).2
      rw [hzs, D.f_β (s, y) hs] at h1
      simp only at h1
      linarith
  · refine iff_of_true ?_ le_rfl
    have hx₀t : D.β (0, y) ∈ (e j).target :=
      h.circle_endComponent_subset D j (hy ▸ D.mem_circle_mk y)
    refine ⟨(e j).symm (D.β (0, y)), ⟨?_, fun hin => ?_⟩, (e j).right_inv hx₀t⟩
    · rw [(h.isJordanCurve_endCurve D j).closure_inside]
      exact Or.inr hz₀σ
    · exact (disjoint_inside_outside _).le_bot
        ⟨hin, h.endCurve_subset_outside h' D D' hcc j hz₀σ⟩
  · refine iff_of_true ?_ hs0.le
    obtain ⟨ht, hin⟩ := h.symm_β_mem_inside D hy hs0 (abs_lt.1 hs).2
    refine ⟨(e j).symm (D.β (s, y)), ⟨subset_closure hin, fun hin' => ?_⟩, (e j).right_inv ht⟩
    -- the half collar below the higher level stays outside the higher curve
    have hb0 : 0 < min D.δ (c' - c) := lt_min D.δ_pos (sub_pos.2 hcc)
    have hb : s < min D.δ (c' - c) := lt_min (abs_lt.1 hs).2 hsc
    have hTδ : ∀ p ∈ Ioo 0 (min D.δ (c' - c)) ×ˢ
        (ConnectedComponents.mk ⁻¹' {h.endComponent D j}), |p.1| < D.δ := fun p hp =>
      abs_lt.2 ⟨(neg_lt_zero.2 D.δ_pos).trans hp.1.1, hp.1.2.trans_le (min_le_left _ _)⟩
    have hT := D.isPreconnected_image_Ioo (h.endComponent D j) (a := 0)
      (b := min D.δ (c' - c)) (neg_nonpos.2 D.δ_pos.le) (min_le_left _ _)
    have hTsub : D.β '' (Ioo 0 (min D.δ (c' - c)) ×ˢ
        (ConnectedComponents.mk ⁻¹' {h.endComponent D j})) ⊆ ⋃ i, (e i).target := by
      rintro _ ⟨p, hp, rfl⟩
      refine h.mem_iUnion_target ?_
      rw [D.f_β p (hTδ p hp)]
      linarith [hp.1.1]
    have hTσ' : Disjoint (D.β '' (Ioo 0 (min D.δ (c' - c)) ×ˢ
        (ConnectedComponents.mk ⁻¹' {h.endComponent D j}))) (e j '' endCurve (e j) f c') := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hzp⟩
      have h1 := (h'.endCurve_subset j hz).2
      rw [hzp, D.f_β p (hTδ p hp)] at h1
      have h2 := hp.1.2.trans_le (min_le_right _ _)
      linarith
    obtain ⟨η, hη, hηδ, hmem⟩ := hline (outside (endCurve (e j) f c'))
      ((isOpen_outside (isClosed_endCurve _ _ _)).mem_nhds
        (h.endCurve_subset_outside h' D D' hcc j hz₀σ))
    have hpos : 0 < min η (min D.δ (c' - c)) := lt_min hη hb0
    have hs₁η : |min η (min D.δ (c' - c)) / 2| < η := by
      rw [abs_of_pos (half_pos hpos)]
      exact (half_lt_self hpos).trans_le (min_le_left _ _)
    have hs₁b : min η (min D.δ (c' - c)) / 2 < min D.δ (c' - c) :=
      (half_lt_self hpos).trans_le (min_le_right _ _)
    obtain ⟨hwt, hwout⟩ := hmem _ hs₁η
    have hout := he.symm_image_subset_outside hT hTsub hTσ'
      (x := D.β (min η (min D.δ (c' - c)) / 2, y)) ⟨(_, y), ⟨⟨half_pos hpos, hs₁b⟩, hy⟩, rfl⟩
      hwt hwout ⟨_, ⟨(s, y), ⟨⟨hs0, hb⟩, hy⟩, rfl⟩, rfl⟩
    exact (disjoint_inside_outside _).le_bot ⟨hin', hout⟩

/-- **The annulus lies below the higher level near its outer circle.**  Along the circle that
cuts off a puncture at the higher level, the bicollar of that level enters the annulus exactly
for nonpositive times. -/
theorem β_mem_endAnnulus_iff' [T2Space F] [LocallyCompactSpace F] [Finite ι]
    (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c') {j : ι}
    {y : D'.L.carrier} (hy : ConnectedComponents.mk y = h'.endComponent D' j) {s : ℝ}
    (hs : |s| < D'.δ) (hsc : c - c' < s) : D'.β (s, y) ∈ endAnnulus (e j) f c c' ↔ s ≤ 0 := by
  have he := h.isEndCharts
  obtain ⟨hz₀σ, hline⟩ := h'.exists_forall_symm_β_mem D' hy
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · refine iff_of_true ?_ hs0.le
    have hW : D'.β (s, y) ∈ endPiece e f c' := (h'.β_mem_endPiece_iff D' hy hs).2 hs0.le
    have ha : max (-D'.δ) (c - c') < s := max_lt (abs_lt.1 hs).1 hsc
    have ha0 : max (-D'.δ) (c - c') < 0 := ha.trans hs0
    have hTδ : ∀ p ∈ Ioo (max (-D'.δ) (c - c')) 0 ×ˢ
        (ConnectedComponents.mk ⁻¹' {h'.endComponent D' j}), |p.1| < D'.δ := fun p hp =>
      abs_lt.2 ⟨(le_max_left _ _).trans_lt hp.1.1, hp.1.2.trans D'.δ_pos⟩
    have hT := D'.isPreconnected_image_Ioo (h'.endComponent D' j)
      (a := max (-D'.δ) (c - c')) (b := 0) (le_max_left _ _) D'.δ_pos.le
    have hTsub : D'.β '' (Ioo (max (-D'.δ) (c - c')) 0 ×ˢ
        (ConnectedComponents.mk ⁻¹' {h'.endComponent D' j})) ⊆ ⋃ i, (e i).target := by
      rintro _ ⟨p, hp, rfl⟩
      refine h.mem_iUnion_target ?_
      rw [D'.f_β p (hTδ p hp)]
      have h2 := (le_max_right (-D'.δ) (c - c')).trans_lt hp.1.1
      linarith
    have hTσ : Disjoint (D'.β '' (Ioo (max (-D'.δ) (c - c')) 0 ×ˢ
        (ConnectedComponents.mk ⁻¹' {h'.endComponent D' j}))) (e j '' endCurve (e j) f c) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hzp⟩
      have h1 := (h.endCurve_subset j hz).2
      rw [hzp, D'.f_β p (hTδ p hp)] at h1
      have h2 := (le_max_right (-D'.δ) (c - c')).trans_lt hp.1.1
      linarith
    obtain ⟨η, hη, hηδ, hmem⟩ := hline (inside (endCurve (e j) f c))
      ((isOpen_inside (isClosed_endCurve _ _ _)).mem_nhds
        (h.endCurve_subset_inside h' D D' hcc j hz₀σ))
    have hpos : 0 < min η (-max (-D'.δ) (c - c')) := lt_min hη (neg_pos.2 ha0)
    have hs₁η : |-(min η (-max (-D'.δ) (c - c')) / 2)| < η := by
      rw [abs_neg, abs_of_pos (half_pos hpos)]
      exact (half_lt_self hpos).trans_le (min_le_left _ _)
    have hs₁a : max (-D'.δ) (c - c') < -(min η (-max (-D'.δ) (c - c')) / 2) := by
      have h2 := (half_lt_self hpos).trans_le (min_le_right η (-max (-D'.δ) (c - c')))
      linarith
    obtain ⟨hwt, hwin⟩ := hmem _ hs₁η
    have hwT : D'.β (-(min η (-max (-D'.δ) (c - c')) / 2), y) ∈
        D'.β '' (Ioo (max (-D'.δ) (c - c')) 0 ×ˢ
          (ConnectedComponents.mk ⁻¹' {h'.endComponent D' j})) :=
      ⟨(_, y), ⟨⟨hs₁a, neg_lt_zero.2 (half_pos hpos)⟩, hy⟩, rfl⟩
    have hsT : D'.β (s, y) ∈ D'.β '' (Ioo (max (-D'.δ) (c - c')) 0 ×ˢ
        (ConnectedComponents.mk ⁻¹' {h'.endComponent D' j})) :=
      ⟨(s, y), ⟨⟨ha, hs0⟩, hy⟩, rfl⟩
    have hst := he.subset_target_of_mem hT hTsub hwT hwt hsT
    have hin := he.symm_image_subset_inside hT hTsub hTσ hwT hwt hwin ⟨_, hsT, rfl⟩
    refine ⟨(e j).symm (D'.β (s, y)), ⟨subset_closure hin, fun hin' => ?_⟩, (e j).right_inv hst⟩
    exact hW (Set.mem_iUnion.2 ⟨j, _,
      ⟨hin', he.ne_zero_of_mem_source ((e j).map_target hst)⟩, (e j).right_inv hst⟩)
  · refine iff_of_true ?_ le_rfl
    have hx₀t : D'.β (0, y) ∈ (e j).target :=
      h'.circle_endComponent_subset D' j (hy ▸ D'.mem_circle_mk y)
    refine ⟨(e j).symm (D'.β (0, y)),
      ⟨subset_closure (h.endCurve_subset_inside h' D D' hcc j hz₀σ), fun hin => ?_⟩,
      (e j).right_inv hx₀t⟩
    exact (disjoint_inside _).le_bot ⟨hin, hz₀σ⟩
  · refine iff_of_false ?_ (not_le.2 hs0)
    obtain ⟨ht, hin⟩ := h'.symm_β_mem_inside D' hy hs0 (abs_lt.1 hs).2
    rintro ⟨z, hz, hzs⟩
    have hz0 : z ≠ 0 := fun h0 => hz.2 (h0 ▸ h'.zero_mem_inside_endCurve D' j)
    have hzz : (e j).symm (D'.β (s, y)) = z := by
      rw [← hzs, (e j).left_inv (he.mem_source hz0)]
    exact hz.2 (hzz ▸ hin)

omit h in
/-- The annulus of an end between two levels lies in the piece cut off at the higher level. -/
theorem endAnnulus_subset_endPiece (D' : LevelCollar o f c') (j : ι) :
    endAnnulus (e j) f c c' ⊆ endPiece e f c' := by
  rintro _ ⟨z, hz, rfl⟩ hmem
  have hz0 : z ≠ 0 := fun h0 => hz.2 (h0 ▸ h'.zero_mem_inside_endCurve D' j)
  obtain ⟨i, w, hw, hwz⟩ := Set.mem_iUnion.1 hmem
  obtain ⟨rfl, rfl⟩ := h'.isEndCharts.eq_of_apply_eq hw.2 hz0 hwz
  exact hz.2 hw.1

/-- The bicollar over the circle that cuts off a puncture at the lower level stays, for small
nonnegative times, in the interior of the piece cut off at the higher level. -/
theorem β_mem_interior_endPiece [T2Space F] [LocallyCompactSpace F] [Finite ι]
    (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c') {j : ι} {y : D.L.carrier}
    (hy : ConnectedComponents.mk y = h.endComponent D j) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < D.δ)
    (htc : t < c' - c) : D.β (t, y) ∈ interior (endPiece e f c') := by
  have habs : |t| < D.δ := by rwa [abs_of_nonneg ht0]
  refine h'.mem_interior_endPiece_of_lt D' (h'.endAnnulus_subset_endPiece D' j
    ((h.β_mem_endAnnulus_iff h' D D' hcc hy habs htc).2 ht0)) ?_
  rw [D.f_β (t, y) habs]
  simp only
  linarith

end TwoLevels

end IsEndLevel

end Piece

end Surface
