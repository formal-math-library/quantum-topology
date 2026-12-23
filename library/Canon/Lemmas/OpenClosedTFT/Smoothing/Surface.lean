/-
The smooth surface obtained by opening the corners of a surface with corners.
-/
import Canon.Lemmas.OpenClosedTFT.Smoothing.CornerModels
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.OpenClosedBordism.Corner

/-!
# Opening the corners of a surface

Let `W` be a surface with corners and let finitely many collars of boundary intervals be given,
with pairwise disjoint ranges, such that every corner of `W` is the image of a corner of one of
them.  The same space is then a smooth surface with boundary: away from the corners the smooth
structure is that of `W`, and on the range of a collar the collar followed by
`OpenClosedTFT.stripHomeomorph` is a chart.

## Main definitions

* `OpenClosedTFT.CornerOpenings W ι`: the collars.
* `OpenClosedTFT.CornerOpenings.Opened`: the smooth surface, the space `W` with the new atlas.
* `OpenClosedTFT.CornerOpenings.opened`: the half plane charts around the opened intervals.

## Main results

* `OpenClosedTFT.CornerOpenings.isLocalDiffeomorphAt_toOpened`: away from the corners nothing
  changes.
* `OpenClosedTFT.CornerOpenings.isLocalDiffeomorph_opened`: the half plane charts are local
  diffeomorphisms.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT


universe u

/-- Collars of boundary intervals of a surface with corners which contain all corners. -/
structure CornerOpenings (W : Type u) [TopologicalSpace W]
    [ChartedSpace QuarterSpace W] (ι : Type*) where
  /-- The collar of the interval `i`. -/
  collar : ι → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → W
  /-- The collars are local diffeomorphisms. -/
  isLocalDiffeomorph_collar : ∀ i,
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ (collar i)
  /-- The collars are injective. -/
  injective_collar : ∀ i, Injective (collar i)
  /-- Different collars have disjoint ranges. -/
  disjoint_range : Pairwise fun i j => Disjoint (range (collar i)) (range (collar j))
  /-- Every corner of the surface is a corner of one of the collars. -/
  exists_corner : ∀ x : W, Manifold.IsCornerPoint x →
    ∃ i, ∃ p ∈ stripCorners, collar i p = x

namespace CornerOpenings

variable {W : Type u} [TopologicalSpace W] [ChartedSpace QuarterSpace W] {ι : Type*}
  (C : CornerOpenings W ι)

/-- The corners of the collar of the unit interval are two points. -/
theorem finite_stripCorners : stripCorners.Finite := by
  have h : stripCorners ⊆ {stripPoint 0, stripPoint 1} := by
    rintro p (h | h)
    · exact Or.inl (by rw [← h, stripPoint_stripCoord])
    · exact Or.inr (by rw [← h, stripPoint_stripCoord]; rfl)
  exact (Set.toFinite _).subset h

/-- The points which are no corners of the collars. -/
def regular : Set W := (⋃ i, C.collar i '' stripCorners)ᶜ

/-- The regular points form an open set. -/
theorem isOpen_regular [Finite ι] [T1Space W] : IsOpen C.regular :=
  ((Set.finite_iUnion fun _ => finite_stripCorners.image _).isClosed).isOpen_compl

/-- At a regular point the coordinates of the preferred chart do not both vanish. -/
theorem quadrantCoord_ne_zero {x : W} (hx : x ∈ C.regular) :
    quadrantCoord (chartAt QuarterSpace x x) ≠ 0 := fun h => by
  have h0 : Manifold.IsCornerPoint x := by
    have h2 : halfLineCoord (chartAt QuarterSpace x x).1 = 0 := congrArg Complex.im h
    have h1 : halfLineCoord (chartAt QuarterSpace x x).2 = 0 := congrArg Complex.re h
    exact Prod.ext (Manifold.eq_zero_of_apply_zero h2) (Manifold.eq_zero_of_apply_zero h1)
  obtain ⟨i, p, hp, hpx⟩ := C.exists_corner x h0
  exact hx (mem_iUnion.2 ⟨i, p, hp, hpx⟩)

/-- A point of the range of a collar which is regular is no corner of it. -/
theorem notMem_stripCorners {i : ι} {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1}
    (hp : C.collar i p ∈ C.regular) : p ∉ stripCorners :=
  fun h => hp (mem_iUnion.2 ⟨i, p, h, rfl⟩)

/-- The smooth surface with opened corners: the space `W` with a new atlas. -/
def Opened (_C : CornerOpenings W ι) : Type u := W

instance : TopologicalSpace C.Opened := inferInstanceAs (TopologicalSpace W)

instance [T2Space W] : T2Space C.Opened := inferInstanceAs (T2Space W)

instance [CompactSpace W] : CompactSpace C.Opened := inferInstanceAs (CompactSpace W)

/-- The identity of the space, to the opened surface. -/
def toOpened (x : W) : C.Opened := x

/-- The identity of the space, from the opened surface. -/
def ofOpened (z : C.Opened) : W := z

/-- The collar of `i` as an open embedding. -/
theorem isOpenEmbedding_collar (i : ι) : IsOpenEmbedding (C.collar i) :=
  (C.isLocalDiffeomorph_collar i).isLocalHomeomorph.isOpenEmbedding_of_injective
    (C.injective_collar i)

/-- The half plane chart around the opened interval `i`, as an embedding. -/
def opened (i : ι) (y : EuclideanHalfSpace 2) : C.Opened := C.collar i (stripHomeomorph.symm y)

/-- The half plane chart takes the opened collar point to the collar point. -/
theorem opened_stripHomeomorph (i : ι) (p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    C.opened i (stripHomeomorph p) = C.toOpened (C.collar i p) := by
  rw [opened, Homeomorph.symm_apply_apply]
  rfl

/-- The half plane charts are open embeddings. -/
theorem isOpenEmbedding_opened (i : ι) : IsOpenEmbedding (C.opened i) :=
  (C.isOpenEmbedding_collar i).comp stripHomeomorph.symm.isOpenEmbedding

/-- The chart at a regular point. -/
def regularChart [Finite ι] [T1Space W] (x : W) :
    OpenPartialHomeomorph C.Opened (EuclideanHalfSpace 2) :=
  ((chartAt QuarterSpace x).restrOpen
    (C.regular ∩ ((chartAt QuarterSpace x).source ∩
      (chartAt QuarterSpace x) ⁻¹' {q | quadrantCoord q ≠ 0}))
    (C.isOpen_regular.inter ((chartAt QuarterSpace x).isOpen_inter_preimage
      (isOpen_ne_fun contMDiff_quadrantCoord.continuous continuous_const)))).trans
    squareHomeomorph.toOpenPartialHomeomorph

/-- The chart around the opened interval `i`. -/
def collarChart (i : ι) : OpenPartialHomeomorph C.Opened (EuclideanHalfSpace 2) :=
  haveI : Nonempty (EuclideanHalfSpace 2) := ⟨⟨0, le_rfl⟩⟩
  ((C.isOpenEmbedding_opened i).toOpenPartialHomeomorph (C.opened i)).symm

/-- The source of the chart at a regular point. -/
theorem mem_regularChart_source [Finite ι] [T1Space W] {x z : W} :
    C.toOpened z ∈ (C.regularChart x).source ↔ z ∈ (chartAt QuarterSpace x).source ∧
      z ∈ C.regular ∧ quadrantCoord (chartAt QuarterSpace x z) ≠ 0 := by
  simp [regularChart, toOpened]
  exact ⟨fun ⟨a, b, _, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨a, b, a, d⟩⟩

/-- The source of the chart around an opened interval is the range of its collar. -/
theorem collarChart_source (i : ι) : (C.collarChart i).source = range (C.opened i) :=
  (C.isOpenEmbedding_opened i).toOpenPartialHomeomorph_target (C.opened i)

/-- The chart around an opened interval inverts the half plane chart. -/
theorem collarChart_opened (i : ι) (y : EuclideanHalfSpace 2) :
    C.collarChart i (C.opened i y) = y :=
  haveI : Nonempty (EuclideanHalfSpace 2) := ⟨⟨0, le_rfl⟩⟩
  (C.isOpenEmbedding_opened i).toOpenPartialHomeomorph_left_inv (C.opened i)

variable [Finite ι] [T1Space W]

open Classical in
/-- The preferred chart of the opened surface. -/
def openedChartAt (z : C.Opened) : OpenPartialHomeomorph C.Opened (EuclideanHalfSpace 2) :=
  if h : (z : W) ∈ C.regular then C.regularChart z
  else C.collarChart (mem_iUnion.1 (not_not.1 h)).choose

/-- The atlas of the opened surface. -/
instance chartedSpace : ChartedSpace (EuclideanHalfSpace 2) C.Opened where
  atlas := range C.regularChart ∪ range C.collarChart
  chartAt := C.openedChartAt
  mem_chart_source z := by
    unfold openedChartAt
    split_ifs with h
    · exact (C.mem_regularChart_source (z := z)).2
        ⟨mem_chart_source _ _, h, C.quadrantCoord_ne_zero h⟩
    · obtain ⟨p, -, hp⟩ := (mem_iUnion.1 (not_not.1 h)).choose_spec
      rw [collarChart_source]
      exact ⟨stripHomeomorph p, (C.opened_stripHomeomorph _ p).trans hp⟩
  chart_mem_atlas z := by
    unfold openedChartAt
    split_ifs with h
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)

variable [IsManifold Manifold.quarterPlane ∞ W]

/-- At regular points the charts of the atlas are local diffeomorphisms of `W`. -/
theorem isLocalDiffeomorphAt_chart {e : OpenPartialHomeomorph C.Opened (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) C.Opened) {z : W}
    (hz : C.toOpened z ∈ e.source) (hr : z ∈ C.regular) :
    IsLocalDiffeomorphAt Manifold.quarterPlane (𝓡∂ 2) ∞ (fun w => e (C.toOpened w)) z := by
  rcases he with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨h1, -, h3⟩ := C.mem_regularChart_source.1 hz
    have hc : IsLocalDiffeomorphAt Manifold.quarterPlane Manifold.quarterPlane ∞ (chartAt
        QuarterSpace x) z :=
      ⟨{ (chartAt QuarterSpace x).toPartialEquiv with
          open_source := (chartAt QuarterSpace x).open_source
          open_target := (chartAt QuarterSpace x).open_target
          contMDiffOn_toFun := contMDiffOn_chart
          contMDiffOn_invFun := contMDiffOn_chart_symm }, h1, fun _ _ => rfl⟩
    exact hc.comp (K := 𝓡∂ 2) (P := EuclideanHalfSpace 2)
      (isLocalDiffeomorphAt_squareHomeomorph h3)
  · rw [collarChart_source] at hz
    obtain ⟨y, hy⟩ := hz
    have hzp : C.collar i (stripHomeomorph.symm y) = z := hy
    have hp : stripHomeomorph.symm y ∉ stripCorners := C.notMem_stripCorners (hzp ▸ hr)
    rw [← hzp]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (C.isLocalDiffeomorph_collar i _) (isLocalDiffeomorphAt_stripHomeomorph hp)
      (Eventually.of_forall fun q => ?_)
    exact (congrArg (C.collarChart i) (C.opened_stripHomeomorph i q).symm).trans
      (C.collarChart_opened i _)

omit [IsManifold Manifold.quarterPlane ∞ W] in
/-- A chart of the atlas which contains a point that is no regular point is the chart around
its interval. -/
theorem eq_collarChart_of_notMem {e : OpenPartialHomeomorph C.Opened (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) C.Opened) {z : W}
    (hz : C.toOpened z ∈ e.source) {i : ι} {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1}
    (hp : p ∈ stripCorners) (hpz : C.collar i p = z) : e = C.collarChart i := by
  rcases he with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · exact absurd (C.mem_regularChart_source.1 hz).2.1
      (fun h => h (mem_iUnion.2 ⟨i, p, hp, hpz⟩))
  · rw [collarChart_source] at hz
    obtain ⟨y, hy⟩ := hz
    by_contra hne
    have hij : j ≠ i := fun h => hne (by rw [h])
    exact Set.disjoint_left.1 (C.disjoint_range hij) ⟨_, hy⟩ ⟨p, hpz⟩

/-- The changes of charts of the opened surface are smooth. -/
theorem contMDiffOn_chart_change
    {e e' : OpenPartialHomeomorph C.Opened (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) C.Opened)
    (he' : e' ∈ atlas (EuclideanHalfSpace 2) C.Opened) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm.trans e') (e.symm.trans e').source := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [OpenPartialHomeomorph.trans_source] at hy
  obtain ⟨hy1, hy2⟩ := hy
  rw [OpenPartialHomeomorph.symm_source] at hy1
  set z : W := e.symm y with hzdef
  have hz1 : C.toOpened z ∈ e.source := e.map_target hy1
  by_cases hr : z ∈ C.regular
  · have h1 := C.isLocalDiffeomorphAt_chart he hz1 hr
    have h2 := C.isLocalDiffeomorphAt_chart he' hy2 hr
    have hez : e (C.toOpened z) = y := e.right_inv hy1
    rw [← hez]
    refine h1.contMDiffAt_comp_iff.1 (h2.contMDiffAt.congr_of_eventuallyEq ?_)
    have hev : ∀ᶠ w in 𝓝 z, C.toOpened w ∈ e.source := e.open_source.mem_nhds hz1
    filter_upwards [hev] with w hw
    change e' (e.symm (e (C.toOpened w))) = e' (C.toOpened w)
    rw [e.left_inv hw]
  · obtain ⟨i, p, hp, hpz⟩ := mem_iUnion.1 (not_not.1 hr)
    obtain rfl := C.eq_collarChart_of_notMem he hz1 hp hpz
    obtain rfl := C.eq_collarChart_of_notMem he' hy2 hp hpz
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(C.collarChart i).open_target.mem_nhds hy1] with w hw
    exact (C.collarChart i).right_inv hw

/-- The opened surface is a smooth manifold with boundary. -/
instance isManifold : IsManifold (𝓡∂ 2) ∞ C.Opened := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rw [← contMDiffOn_iff_contDiffOn]
  refine (ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞)).comp_contMDiffOn
    ((C.contMDiffOn_chart_change he he').comp
      ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).mono inter_subset_right) fun y hy => hy.1)

/-- **Away from the corners the opened surface is `W`.** -/
theorem isLocalDiffeomorphAt_toOpened {z : W} (hr : z ∈ C.regular) :
    IsLocalDiffeomorphAt Manifold.quarterPlane (𝓡∂ 2) ∞ C.toOpened z := by
  set e := chartAt (EuclideanHalfSpace 2) (C.toOpened z) with hedef
  have hz : C.toOpened z ∈ e.source := mem_chart_source _ _
  have hc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm (e (C.toOpened z)) :=
    ⟨{ e.symm.toPartialEquiv with
        open_source := e.open_target
        open_target := e.open_source
        contMDiffOn_toFun := contMDiffOn_chart_symm
        contMDiffOn_invFun := contMDiffOn_chart }, e.map_source hz, fun _ _ => rfl⟩
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((C.isLocalDiffeomorphAt_chart (chart_mem_atlas _ _) hz hr).comp (K := 𝓡∂ 2)
      (P := C.Opened) hc) ?_
  filter_upwards [(e.open_source.mem_nhds hz : _ ∈ 𝓝 z)] with w hw
  exact e.left_inv hw

/-- **The half plane charts around the opened intervals are local diffeomorphisms.** -/
theorem isLocalDiffeomorph_opened (i : ι) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (C.opened i) := by
  have he : C.collarChart i ∈ atlas (EuclideanHalfSpace 2) C.Opened :=
    Or.inr (mem_range_self i)
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := ∞) he
  have htgt : (C.collarChart i).target = univ :=
    (C.isOpenEmbedding_opened i).toOpenPartialHomeomorph_source (C.opened i)
  intro y
  refine ⟨{ (C.collarChart i).symm.toPartialEquiv with
      open_source := (C.collarChart i).open_target
      open_target := (C.collarChart i).open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hm
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hm }, ?_, fun q _ => rfl⟩
  change y ∈ (C.collarChart i).target
  rw [htgt]
  trivial

omit [Finite ι] [T1Space W] [IsManifold Manifold.quarterPlane ∞ W] in
/-- The half plane charts are injective. -/
theorem injective_opened (i : ι) : Injective (C.opened i) :=
  (C.injective_collar i).comp stripHomeomorph.symm.injective

omit [Finite ι] [T1Space W] [IsManifold Manifold.quarterPlane ∞ W] in
/-- The half plane charts of different intervals have disjoint ranges. -/
theorem disjoint_range_opened :
    Pairwise fun i j => Disjoint (range (C.opened i)) (range (C.opened j)) := fun _ _ hij =>
  (C.disjoint_range hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

end CornerOpenings

end OpenClosedTFT
