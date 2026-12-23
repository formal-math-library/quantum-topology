/-
Subsets of a manifold that are manifolds by smooth coordinates.
-/
import Canon.Lemmas.Manifold.DomainChart
import Canon.Lemmas.Manifold.OpenCoverAtlas

/-!
# Subsets of a manifold with smooth coordinates

A subset `K` of a manifold `W` with boundary or corners is itself a manifold, with any boundary or
corners of its own, as soon as it has smooth coordinates near each of its points: an open part of
`K` is identified with an open subset of a model by a map which is smooth on `K` and has a smooth
inverse.  The inclusion of `K` in `W` is then smooth, and a map into `K` is smooth as soon as it
is so as a map into `W`.

## Main definitions

* `Manifold.RegionChart J I K`: smooth coordinates on an open part of `K`, with values in the model
  `J`.
* `Manifold.RegionChart.chartedSpace`: the atlas on `K` given by such coordinates.
* `Manifold.RegionChart.ofDomainChart`: coordinates of `K` found in a chart of `W`.

## Main results

* `Manifold.RegionChart.isManifold`, `Manifold.RegionChart.contMDiff_val`.
* `Manifold.RegionChart.contMDiffWithinAt_of_comp_val`: maps into `K`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- Smooth coordinates on the part `K ∩ source` of the subset `K` of the manifold `W`: a map which
is smooth on this part and identifies it with an open subset of the model `J`, with a smooth
inverse. -/
structure RegionChart (J : ModelWithCorners ℝ F G) (I : ModelWithCorners ℝ E H) (K : Set W) where
  /-- The open subset of the manifold on whose points in `K` the coordinates are used. -/
  source : Set W
  /-- The open subset of the model in which the coordinates take their values. -/
  domain : Set G
  /-- The coordinates of a point. -/
  coord : W → G
  /-- The point with given coordinates. -/
  param : G → W
  isOpen_source : IsOpen source
  isOpen_domain : IsOpen domain
  contMDiffOn_coord : ContMDiffOn I J ∞ coord (K ∩ source)
  contMDiffOn_param : ContMDiffOn J I ∞ param domain
  coord_mem : ∀ x ∈ K ∩ source, coord x ∈ domain
  param_mem : ∀ z ∈ domain, param z ∈ K ∩ source
  param_coord : ∀ x ∈ K ∩ source, param (coord x) = x
  coord_param : ∀ z ∈ domain, coord (param z) = z

namespace RegionChart

variable {J : ModelWithCorners ℝ F G} {I : ModelWithCorners ℝ E H} {K : Set W}
  (h : ∀ x : K, ∃ c : RegionChart J I K, (x : W) ∈ c.source)

/-- Coordinates near a given point. -/
def piece (x : K) : RegionChart J I K := (h x).choose

theorem mem_piece (x : K) : (x : W) ∈ K ∩ (piece h x).source := ⟨x.2, (h x).choose_spec⟩

open Classical in
/-- The inverse of the coordinates near a given point as a map into `K`. -/
def toPart (x : K) (z : G) : K :=
  if hz : z ∈ (piece h x).domain then ⟨(piece h x).param z, ((piece h x).param_mem z hz).1⟩ else x

theorem val_toPart (x : K) {z : G} (hz : z ∈ (piece h x).domain) :
    (toPart h x z : W) = (piece h x).param z := by
  simp [toPart, hz]

theorem toPart_coord (x : K) {y : K} (hy : (y : W) ∈ (piece h x).source) :
    toPart h x ((piece h x).coord y) = y :=
  Subtype.ext ((val_toPart h x ((piece h x).coord_mem y ⟨y.2, hy⟩)).trans
    ((piece h x).param_coord y ⟨y.2, hy⟩))

/-- The coordinates cover the subset, with smooth changes of coordinates. -/
theorem isOpenCoverAtlas :
    IsOpenCoverAtlas J ∞ (fun x : K => (piece h x).domain) (toPart h) where
  isOpen x := (piece h x).isOpen_domain
  injOn x a ha b hb e := by
    have e' := congrArg (fun y : K => (piece h x).coord y) e
    simp only [val_toPart h x ha, val_toPart h x hb] at e'
    rwa [(piece h x).coord_param a ha, (piece h x).coord_param b hb] at e'
  continuousOn x := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (piece h x).contMDiffOn_param.continuousOn.congr fun z hz => val_toPart h x hz
  isOpenMap x := by
    set c := piece h x
    refine isOpenMap_iff_nhds_le.2 fun a s hs => ?_
    have ha : (toPart h x a : W) ∈ K ∩ c.source := val_toPart h x a.2 ▸ c.param_mem a a.2
    have hc : ContinuousAt (fun y : K => c.coord y) (toPart h x a) :=
      ((c.contMDiffOn_coord.continuousOn _ ha).comp (f := (Subtype.val : K → W))
        (s := Subtype.val ⁻¹' c.source) continuous_subtype_val.continuousWithinAt
        fun y hy => ⟨y.2, hy⟩).continuousAt
        ((c.isOpen_source.preimage continuous_subtype_val).mem_nhds ha.2)
    rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    have hca : c.coord (toPart h x a) = a := by rw [val_toPart h x a.2, c.coord_param a a.2]
    filter_upwards [hc.preimage_mem_nhds (hca.symm ▸ ht),
      (c.isOpen_source.preimage continuous_subtype_val).mem_nhds ha.2] with y hy hyd
    have := @hts ⟨c.coord y, c.coord_mem y ⟨y.2, hyd⟩⟩ hy
    rwa [mem_preimage, Set.domRestrict_apply, toPart_coord h x hyd] at this
  cover x := ⟨x, (piece h x).coord x, (piece h x).coord_mem x (mem_piece h x),
    toPart_coord h x (mem_piece h x).2⟩
  compatible i j a ha b hb e := by
    set c := piece h i
    set d := piece h j
    have hpa : c.param a ∈ K ∩ d.source := by
      rw [← val_toPart h i ha, e, val_toPart h j hb]
      exact d.param_mem b hb
    have hev : ∀ᶠ z in 𝓝 a, z ∈ c.domain ∧ c.param z ∈ d.source :=
      (c.isOpen_domain.eventually_mem ha).and ((c.contMDiffOn_param.contMDiffAt
        (c.isOpen_domain.mem_nhds ha)).continuousAt.eventually (d.isOpen_source.mem_nhds hpa.2))
    refine ⟨d.coord ∘ c.param, ContMDiffWithinAt.contMDiffAt
      (s := {z | z ∈ c.domain ∧ c.param z ∈ d.source}) ((d.contMDiffOn_coord _ hpa).comp a
        ((c.contMDiffOn_param a ha).mono fun z hz => hz.1)
        fun z hz => ⟨(c.param_mem z hz.1).1, hz.2⟩) hev, ?_, ?_⟩
    · rw [comp_apply, ← val_toPart h i ha, e, val_toPart h j hb, d.coord_param b hb]
    · filter_upwards [hev] with z hz
      have hm : c.param z ∈ K ∩ d.source := ⟨(c.param_mem z hz.1).1, hz.2⟩
      refine ⟨d.coord_mem _ hm, Subtype.ext ?_⟩
      rw [comp_apply, val_toPart h j (d.coord_mem _ hm), d.param_coord _ hm, val_toPart h i hz.1]

variable [Nonempty G]

/-- The atlas given by smooth coordinates near all points of a subset. -/
@[instance_reducible]
def chartedSpace : ChartedSpace G K := (isOpenCoverAtlas h).chartedSpace

/-- **A subset with smooth coordinates near all its points is a manifold.** -/
theorem isManifold :
    letI := chartedSpace h
    IsManifold J ∞ K :=
  (isOpenCoverAtlas h).isManifold

/-- The coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_toPart (x : K) {z : G} (hz : z ∈ (piece h x).domain) :
    letI := chartedSpace h
    IsLocalDiffeomorphAt J J ∞ (toPart h x) z :=
  (isOpenCoverAtlas h).isLocalDiffeomorphAt x hz

/-- **The inclusion is smooth.** -/
theorem contMDiff_val :
    letI := chartedSpace h
    ContMDiff J I ∞ (Subtype.val : K → W) := by
  let _ := chartedSpace h
  intro x
  set c := piece h x
  have hz := c.coord_mem x (mem_piece h x)
  have hd := isLocalDiffeomorphAt_toPart h x hz
  have hx : toPart h x (c.coord x) = x := toPart_coord h x (mem_piece h x).2
  have h1 : ContMDiffAt J I ∞ (Subtype.val ∘ toPart h x) (c.coord x) :=
    (c.contMDiffOn_param.contMDiffAt (c.isOpen_domain.mem_nhds hz)).congr_of_eventuallyEq
      ((c.isOpen_domain.eventually_mem hz).mono fun z hz => val_toPart h x hz)
  rw [← hd.localInverse_left_inv hd.localInverse_mem_target] at h1
  have h3 := h1.comp _ hd.localInverse_contMDiffAt
  have h4 := hd.localInverse_eventuallyEq_right
  rw [hx] at h3 h4
  exact h3.congr_of_eventuallyEq (h4.mono fun y hy => (congrArg Subtype.val hy).symm)

/-- **A map into the subset is smooth** as soon as it is so as a map into the manifold. -/
theorem contMDiffWithinAt_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {f : P → K} {s : Set P} {p : P}
    (hf : ContMDiffWithinAt I' I ∞ (Subtype.val ∘ f) s p) :
    letI := chartedSpace h
    ContMDiffWithinAt I' J ∞ f s p := by
  let _ := chartedSpace h
  set c := piece h (f p)
  have hm := mem_piece h (f p)
  have hev : ∀ᶠ q in 𝓝[s] p, (f q : W) ∈ c.source :=
    hf.continuousWithinAt.eventually (c.isOpen_source.mem_nhds hm.2)
  have h2 : ContMDiffWithinAt I' J ∞ (c.coord ∘ Subtype.val ∘ f) (s ∩ {q | (f q : W) ∈ c.source})
      p := (c.contMDiffOn_coord (f p) hm).comp (f := Subtype.val ∘ f) p
    (hf.mono inter_subset_left) fun q hq => ⟨(f q).2, hq.2⟩
  have h3 := ((isLocalDiffeomorphAt_toPart h (f p)
    (c.coord_mem _ hm)).contMDiffAt.comp_contMDiffWithinAt p h2).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin hev)
  exact h3.congr_of_eventuallyEq (hev.mono fun q hq => (toPart_coord h (f p) hq).symm)
    (toPart_coord h (f p) hm.2).symm

end RegionChart

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {J : ModelWithCorners ℝ F G}
  {I : ModelWithCorners ℝ E H} {K : Set W}

/-- Smooth coordinates of a subset read in a chart of the manifold, as coordinates of the subset. -/
def RegionChart.ofDomainChart [IsManifold I ∞ W] {x : W}
    (c : DomainChart J ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' K)) :
    RegionChart J I K :=
  have hm : ∀ y ∈ K ∩ ((extChartAt I x).source ∩ extChartAt I x ⁻¹' c.source), extChartAt I x y ∈
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' K) ∩ c.source := fun y hy =>
    ⟨⟨(extChartAt I x).map_source hy.2.1, by
      rw [mem_preimage, (extChartAt I x).left_inv hy.2.1]; exact hy.1⟩, hy.2.2⟩
  have hJ : ∀ y ∈ K ∩ ((extChartAt I x).source ∩ extChartAt I x ⁻¹' c.source),
      J (J.symm (c.coord (extChartAt I x y))) = c.coord (extChartAt I x y) := fun y hy =>
    J.right_inv (c.coord_mem _ (hm y hy)).2
  { source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' c.source
    domain := J ⁻¹' c.domain
    coord := fun y => J.symm (c.coord (extChartAt I x y))
    param := fun z => (extChartAt I x).symm (c.param (J z))
    isOpen_source := isOpen_extChartAt_preimage' x c.isOpen_source
    isOpen_domain := c.isOpen_domain.preimage J.continuous
    contMDiffOn_coord := J.contMDiffOn_symm.comp (c.contDiffOn_coord.contMDiffOn.comp
      ((contMDiffOn_extChartAt (x := x)).mono fun y hy => by
        rw [← extChartAt_source (I := I)]; exact hy.2.1) fun y hy => hy.2.2)
      fun y hy => (c.coord_mem _ (hm y hy)).2
    contMDiffOn_param := (contMDiffOn_extChartAt_symm x).comp (c.contDiffOn_param.contMDiffOn.comp
      J.contMDiff.contMDiffOn fun _ hz => hz) fun z hz => (c.param_mem _ ⟨hz, mem_range_self z⟩).1.1
    coord_mem := fun y hy => by
      rw [mem_preimage, hJ y hy]
      exact (c.coord_mem _ (hm y hy)).1
    param_mem := fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := c.param_mem _ ⟨hz, mem_range_self z⟩
      refine ⟨h2, (extChartAt I x).map_target h1, ?_⟩
      rw [mem_preimage, (extChartAt I x).right_inv h1]
      exact h3
    param_coord := fun y hy => by
      rw [hJ y hy, c.param_coord _ (hm y hy), (extChartAt I x).left_inv hy.2.1]
    coord_param := fun z hz => by
      rw [(extChartAt I x).right_inv (c.param_mem _ ⟨hz, mem_range_self z⟩).1.1,
        c.coord_param _ ⟨hz, mem_range_self z⟩, J.left_inv] }

end Domain
end Manifold
