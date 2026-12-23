/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChart

/-!
# Connected components of a wall curve

A wall curve `W` of a surface (`Skein.IsWallCurve`) is locally an arc: near each of its points it
is the line where the first coordinate of a chart onto the plane vanishes.  Hence its connected
components are open in `W`, and the relation "the two points lie in the same connected component
of `W`" is closed.  The heights of the wall points of a tangle are compared over one component
of the wall; these lemmas are what compactness arguments about such comparisons use.

The statements come in two forms: for a wall curve (`Skein.IsWallCurve`, on a surface), and for
a closed set all of whose points lie in the domain of a wall chart (`Skein.KRel.IsWallChart`),
the form in which the position lemmas take the wall.

## Main results

* `Skein.IsWallCurve.exists_isOpen_inter_subset_connectedComponentIn`: every point of `W` has an
  open neighbourhood whose part in `W` lies in the component of the point.
* `Skein.IsWallCurve.eventually_connectedComponentIn_eq`: the points of `W` near a point of `W`
  have the same component.
* `Skein.IsWallCurve.isClosed_setOf_connectedComponentIn_eq`,
  `Skein.KRel.isClosed_setOf_connectedComponentIn_eq_of_isWallChart`: the set of the pairs of
  points of `W` in one component is closed.
* `Skein.IsWallCurve.connectedComponentIn_eq_of_tendsto`: limits of pairs of points of `W` in
  one component lie in one component.
* `Skein.IsWallCurve.eventually_connectedComponentIn_ne`: points of `W` near two points of
  different components have different components.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein

section Generic

variable {S : Type*} [TopologicalSpace S] {W : Set S}

/-- If a chart onto the plane shows `W` as the line where the first coordinate vanishes, the
part of `W` in the domain of the chart lies in one connected component of `W`. -/
theorem inter_source_subset_connectedComponentIn
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (het : e.target = univ)
    (hwall : ∀ y ∈ e.source, (y ∈ W ↔ e y 0 = 0)) {x : S} (hx : x ∈ W) (hxe : x ∈ e.source) :
    W ∩ e.source ⊆ connectedComponentIn W x := by
  have hline : IsPreconnected {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
    have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
      intro v hv w hw a b _ _ _
      have hv' : v 0 = 0 := hv
      have hw' : w 0 = 0 := hw
      show (a • v + b • w) 0 = 0
      simp [hv', hw']
    exact hconv.isPreconnected
  have himage : W ∩ e.source = e.symm '' {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
    ext y
    constructor
    · rintro ⟨hyW, hye⟩
      exact ⟨e y, (hwall y hye).1 hyW, e.left_inv hye⟩
    · rintro ⟨v, hv, rfl⟩
      have hvt : v ∈ e.target := het ▸ mem_univ v
      have hsrc : e.symm v ∈ e.source := e.map_target hvt
      refine ⟨(hwall _ hsrc).2 ?_, hsrc⟩
      rw [e.right_inv hvt]
      exact hv
  have hpre : IsPreconnected (W ∩ e.source) := by
    rw [himage]
    refine hline.image _ (e.continuousOn_symm.mono fun v _ => ?_)
    exact het ▸ mem_univ v
  exact hpre.subset_connectedComponentIn ⟨hx, hxe⟩ inter_subset_left

/-- If every point of `W` has an open neighbourhood whose part in `W` lies in the connected
component of the point, the points of `W` near a point of `W` lie in its component. -/
theorem eventually_connectedComponentIn_eq_of_locallyConnected
    (hloc : ∀ x ∈ W, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ W ∩ U ⊆ connectedComponentIn W x) {x : S}
    (hx : x ∈ W) :
    ∀ᶠ y in 𝓝 x, y ∈ W → connectedComponentIn W y = connectedComponentIn W x := by
  obtain ⟨U, hU, hxU, hsub⟩ := hloc x hx
  filter_upwards [hU.mem_nhds hxU] with y hyU hyW
  exact (connectedComponentIn_eq (hsub ⟨hyW, hyU⟩)).symm

/-- If `W` is closed and every point of `W` has an open neighbourhood whose part in `W` lies in
the connected component of the point, the pairs of points of `W` which lie in one connected
component of `W` form a closed subset of the product. -/
theorem isClosed_setOf_connectedComponentIn_eq_of_locallyConnected (hW : IsClosed W)
    (hloc : ∀ x ∈ W, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ W ∩ U ⊆ connectedComponentIn W x) :
    IsClosed {p : S × S | p.1 ∈ W ∧ p.2 ∈ W ∧
      connectedComponentIn W p.1 = connectedComponentIn W p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hp
  by_cases hx : x ∈ W
  · by_cases hy : y ∈ W
    · have hne : connectedComponentIn W x ≠ connectedComponentIn W y := fun h => hp ⟨hx, hy, h⟩
      have h1 : ∀ᶠ q : S × S in 𝓝 (x, y),
          q.1 ∈ W → connectedComponentIn W q.1 = connectedComponentIn W x :=
        (eventually_connectedComponentIn_eq_of_locallyConnected hloc hx).prod_inl_nhds y
      have h2 : ∀ᶠ q : S × S in 𝓝 (x, y),
          q.2 ∈ W → connectedComponentIn W q.2 = connectedComponentIn W y :=
        (eventually_connectedComponentIn_eq_of_locallyConnected hloc hy).prod_inr_nhds x
      filter_upwards [h1, h2] with q hq1 hq2 hq
      exact hne (by rw [← hq1 hq.1, ← hq2 hq.2.1, hq.2.2])
    · have h : ∀ᶠ q : S × S in 𝓝 (x, y), q.2 ∉ W :=
        (hW.isOpen_compl.eventually_mem hy).prod_inr_nhds x
      filter_upwards [h] with q hq hq'
      exact hq hq'.2.1
  · have h : ∀ᶠ q : S × S in 𝓝 (x, y), q.1 ∉ W :=
      (hW.isOpen_compl.eventually_mem hx).prod_inl_nhds y
    filter_upwards [h] with q hq hq'
    exact hq hq'.1

end Generic

namespace IsWallCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {W : Set S}

/-- A wall curve is locally connected at each of its points: every point `x` of `W` has an open
neighbourhood whose part in `W` lies in the connected component of `x` in `W`. -/
theorem exists_isOpen_inter_subset_connectedComponentIn (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) {x : S} (hx : x ∈ W) :
    ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ W ∩ U ⊆ connectedComponentIn W x := by
  obtain ⟨e, hxe, -, -, het, -, -, -, hwall⟩ :=
    hW.exists_openPartialHomeomorph hE hx Filter.univ_mem
  exact ⟨e.source, e.open_source, hxe, inter_source_subset_connectedComponentIn het hwall hx hxe⟩

/-- The points of a wall curve near one of its points lie in the connected component of that
point. -/
theorem eventually_connectedComponentIn_eq (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) {x : S} (hx : x ∈ W) :
    ∀ᶠ y in 𝓝 x, y ∈ W → connectedComponentIn W y = connectedComponentIn W x :=
  eventually_connectedComponentIn_eq_of_locallyConnected
    (fun _ hy => hW.exists_isOpen_inter_subset_connectedComponentIn hE hy) hx

/-- The connected components of a wall curve are open in it: the part of the wall curve in a
suitable open set of the surface is the component of a given point. -/
theorem exists_isOpen_inter_eq_connectedComponentIn (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) (x : S) :
    ∃ U : Set S, IsOpen U ∧ W ∩ U = connectedComponentIn W x := by
  choose! U hU hxU hsub using fun y (hy : y ∈ W) =>
    hW.exists_isOpen_inter_subset_connectedComponentIn hE hy
  refine ⟨⋃ y ∈ connectedComponentIn W x, U y, isOpen_biUnion fun y hy =>
    hU y (connectedComponentIn_subset W x hy), Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro z ⟨hzW, hz⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    have hyW : y ∈ W := connectedComponentIn_subset W x hy
    rw [connectedComponentIn_eq hy]
    exact hsub y hyW ⟨hzW, hzy⟩
  · have hyW : y ∈ W := connectedComponentIn_subset W x hy
    exact ⟨hyW, mem_iUnion₂.2 ⟨y, hy, hxU y hyW⟩⟩

/-- For a wall curve `W`, the pairs of points of `W` which lie in one connected component of `W`
form a closed subset of the product. -/
theorem isClosed_setOf_connectedComponentIn_eq (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) :
    IsClosed {p : S × S | p.1 ∈ W ∧ p.2 ∈ W ∧
      connectedComponentIn W p.1 = connectedComponentIn W p.2} :=
  isClosed_setOf_connectedComponentIn_eq_of_locallyConnected hW.isClosed
    fun _ hx => hW.exists_isOpen_inter_subset_connectedComponentIn hE hx

/-- **Limits of points over one component of the wall.**  If `f` and `g` tend to `x` and `y`
along a filter, and frequently take values in one connected component of the wall curve `W`,
then `x` and `y` lie in `W`, in one connected component. -/
theorem connectedComponentIn_eq_of_tendsto (hW : IsWallCurve I W) (hE : Module.finrank ℝ E = 2)
    {ι : Type*} {l : Filter ι} {f g : ι → S} {x y : S} (hf : Tendsto f l (𝓝 x))
    (hg : Tendsto g l (𝓝 y))
    (h : ∃ᶠ i in l, f i ∈ W ∧ g i ∈ W ∧
      connectedComponentIn W (f i) = connectedComponentIn W (g i)) :
    x ∈ W ∧ y ∈ W ∧ connectedComponentIn W x = connectedComponentIn W y := by
  have hfg : Tendsto (fun i => (f i, g i)) l (𝓝 (x, y)) := hf.prodMk_nhds hg
  exact (hW.isClosed_setOf_connectedComponentIn_eq hE).mem_of_frequently_of_tendsto h hfg

/-- Points of a wall curve near two of its points which lie in different connected components
lie in different connected components. -/
theorem eventually_connectedComponentIn_ne (hW : IsWallCurve I W) (hE : Module.finrank ℝ E = 2)
    {x y : S} (hx : x ∈ W) (hy : y ∈ W)
    (hne : connectedComponentIn W x ≠ connectedComponentIn W y) :
    ∀ᶠ q : S × S in 𝓝 (x, y), q.1 ∈ W → q.2 ∈ W →
      connectedComponentIn W q.1 ≠ connectedComponentIn W q.2 := by
  have h1 : ∀ᶠ q : S × S in 𝓝 (x, y),
      q.1 ∈ W → connectedComponentIn W q.1 = connectedComponentIn W x :=
    (hW.eventually_connectedComponentIn_eq hE hx).prod_inl_nhds y
  have h2 : ∀ᶠ q : S × S in 𝓝 (x, y),
      q.2 ∈ W → connectedComponentIn W q.2 = connectedComponentIn W y :=
    (hW.eventually_connectedComponentIn_eq hE hy).prod_inr_nhds x
  filter_upwards [h1, h2] with q hq1 hq2 hqW1 hqW2
  rw [hq1 hqW1, hq2 hqW2]
  exact hne

end IsWallCurve

namespace KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}

/-- A set all of whose points lie in the domain of a wall chart is locally connected at each of
its points. -/
theorem exists_isOpen_inter_subset_connectedComponentIn_of_isWallChart
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {x : S} (hx : x ∈ W) :
    ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ W ∩ U ⊆ connectedComponentIn W x := by
  obtain ⟨e, ψ, hψ, hxe⟩ := hchart x hx
  exact ⟨e.source, e.open_source, hxe,
    inter_source_subset_connectedComponentIn hψ.isFibreChart.target_eq hψ.mem_wall_iff hx hxe⟩

/-- For a closed set `W` all of whose points lie in the domain of a wall chart, the pairs of
points of `W` which lie in one connected component of `W` form a closed subset of the
product. -/
theorem isClosed_setOf_connectedComponentIn_eq_of_isWallChart (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) :
    IsClosed {p : S × S | p.1 ∈ W ∧ p.2 ∈ W ∧
      connectedComponentIn W p.1 = connectedComponentIn W p.2} :=
  isClosed_setOf_connectedComponentIn_eq_of_locallyConnected hW
    fun _ hx => exists_isOpen_inter_subset_connectedComponentIn_of_isWallChart hchart hx

end KRel

end Skein
