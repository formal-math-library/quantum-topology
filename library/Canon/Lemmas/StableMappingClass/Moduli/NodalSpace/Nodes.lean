/-
The nodes of a complex curve and the fibres of its normalisation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Normalisation

/-!
# The nodes of a complex curve

The normalisation of a complex curve with nodes has one point over each smooth point and two points
over each node.

## Main definition

* `StableMappingClass.NodalSpace.nodes`: the nodes of a curve.

## Main results

* `StableMappingClass.NodalSpace.IsNormalisation.mem_nodes_iff`: the nodes are the points with more
  than one point of the normalisation over them.
* `StableMappingClass.NodalSpace.IsNormalisation.exists_pair`: there are two points over a node.
* `StableMappingClass.NodalSpace.IsNormalisation.finite_nodes`, `compactSpace`: a compact curve has
  finitely many nodes and a compact normalisation.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

variable {X S : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace S] {ν : X → S}
  {c : OpenPartialHomeomorph S Node} {i j : Bool} {x y : X}

/-- The branch of a curve that a point of its normalisation gives. -/
theorem IsAxialAt.map_nhds (h : IsAxialAt ν c i x) (hν : ContinuousAt ν x) (hx : ν x ∈ c.source) :
    map ν (𝓝 x) = map (fun z => c.symm (axis i z)) (𝓝 (coord i (c (ν x)))) := by
  obtain ⟨φ, hφ, hxφ, hφx, -, hs⟩ := h.eventually_symm hν hx
  have h1 := φ.symm.map_nhds_eq (φ.map_source hxφ)
  rw [← hφx, Filter.map_congr hs, ← comp_def, ← map_map, h1, φ.left_inv hxφ]

/-- A map is a coordinate on only one axis. -/
theorem IsAxialAt.eq (h : IsAxialAt ν c i x) (h' : IsAxialAt ν c j x) : i = j := by
  by_contra hij
  obtain ⟨φ, -, hx, h⟩ := h
  obtain ⟨φ', -, -, h'⟩ := h'
  have h1 : ∀ᶠ z in 𝓝 (φ x), z = 0 := by
    rw [← φ.map_nhds_eq hx, eventually_map]
    filter_upwards [h, h'] with y h1 h2
    rw [← coord_axis i (φ y), ← h1, h2, coord_axis_of_ne hij]
  have h2 : φ x = 0 := h1.self_of_nhds
  rw [h2] at h1
  obtain ⟨z, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  exact h4 h3

variable (S) in
/-- The **nodes** of a complex curve: the points that a chart sends to the origin. -/
def nodes [ChartedSpace Node S] : Set S :=
  {q | ∃ c ∈ atlas Node S, q ∈ c.source ∧ ∀ i, coord i (c q) = 0}

namespace IsNormalisation

variable [ChartedSpace Node S] {q : S}

/-- Two points of the normalisation over the same point lie on different axes. -/
theorem eq_of_isAxialAt (hν : IsNormalisation ν) (hx : IsAxialAt ν c i x) (hy : IsAxialAt ν c i y)
    (hxy : ν x = ν y) (hc : ν x ∈ c.source) : x = y :=
  hν.injective (by
    simp only
    rw [hx.map_nhds hν.continuous.continuousAt hc,
      hy.map_nhds hν.continuous.continuousAt (hxy ▸ hc), hxy])

/-- A point with two points over it is the origin in each chart. -/
theorem coord_eq_zero (hν : IsNormalisation ν) (hc : c ∈ atlas Node S) (hx : ν x ∈ c.source)
    (hxy : ν x = ν y) (hne : x ≠ y) (i : Bool) : coord i (c (ν x)) = 0 := by
  obtain ⟨j, hj⟩ := hν.isAxialAt c hc x hx
  obtain ⟨k, hk⟩ := hν.isAxialAt c hc y (hxy ▸ hx)
  have hjk : j ≠ k := by
    rintro rfl
    exact hne (hν.eq_of_isAxialAt hj hk hxy hx)
  obtain ⟨φ, -, -, h⟩ := hj
  obtain ⟨φ', -, -, h'⟩ := hk
  by_cases hij : i = j
  · rw [hxy, h'.self_of_nhds, coord_axis_of_ne (hij ▸ hjk)]
  · rw [h.self_of_nhds, coord_axis_of_ne hij]

/-- **The nodes are the points with more than one point of the normalisation over them.** -/
theorem mem_nodes_iff (hν : IsNormalisation ν) : ν x ∈ nodes S ↔ ∃ y, y ≠ x ∧ ν y = ν x := by
  constructor
  · rintro ⟨c, hc, hx, h0⟩
    obtain ⟨i, hi⟩ := hν.isAxialAt c hc x hx
    obtain ⟨y, hyx, hy⟩ := exists_isAxialAt hν.isClosedMap hν.surjective (hν.isAxialAt c hc) hx
      (i := !i) (h0 _)
    refine ⟨y, ?_, hyx⟩
    rintro rfl
    simpa using hi.eq hy
  · rintro ⟨y, hne, hyx⟩
    exact ⟨chartAt Node (ν x), chart_mem_atlas Node _, mem_chart_source Node _,
      hν.coord_eq_zero (chart_mem_atlas Node _) (mem_chart_source Node _) hyx.symm hne.symm⟩

/-- **There are two points of the normalisation over a node.** -/
theorem exists_pair (hν : IsNormalisation ν) (hq : q ∈ nodes S) :
    ∃ a b, a ≠ b ∧ ν a = q ∧ ν b = q ∧ ∀ x, ν x = q → x = a ∨ x = b := by
  obtain ⟨a, rfl⟩ := hν.surjective q
  obtain ⟨b, hne, hb⟩ := hν.mem_nodes_iff.1 hq
  refine ⟨a, b, hne.symm, rfl, hb, fun x hx => ?_⟩
  let c := chartAt Node (ν a)
  have hc : c ∈ atlas Node S := chart_mem_atlas Node _
  have ha : ν a ∈ c.source := mem_chart_source Node _
  obtain ⟨i, hi⟩ := hν.isAxialAt c hc a ha
  obtain ⟨j, hj⟩ := hν.isAxialAt c hc b (hb ▸ ha)
  obtain ⟨k, hk⟩ := hν.isAxialAt c hc x (hx ▸ ha)
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hν.eq_of_isAxialAt hj hi hb (hb ▸ ha))
  by_cases hik : i = k
  · exact Or.inl (hν.eq_of_isAxialAt hk (hik ▸ hi) hx (hx ▸ ha))
  · obtain rfl : j = k := by cases i <;> cases j <;> cases k <;> simp_all
    exact Or.inr (hν.eq_of_isAxialAt hk hj (hx.trans hb.symm) (hx ▸ ha))

/-- The fibres of the normalisation are finite. -/
theorem finite_fibre (hν : IsNormalisation ν) (q : S) : (ν ⁻¹' {q}).Finite := by
  obtain ⟨x, rfl⟩ := hν.surjective q
  by_cases h : ν x ∈ nodes S
  · obtain ⟨a, b, -, -, -, hab⟩ := hν.exists_pair h
    exact (toFinite {a, b}).subset fun y hy => hab y hy
  · refine (finite_singleton x).subset fun y hy => ?_
    by_contra hne
    exact h (hν.mem_nodes_iff.2 ⟨y, hne, hy⟩)

/-- The normalisation of a compact curve is compact. -/
theorem compactSpace [CompactSpace S] (hν : IsNormalisation ν) : CompactSpace X := by
  have h := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hν.continuous, hν.isClosedMap, fun q => (hν.finite_fibre q).isCompact⟩
  exact ⟨by simpa using h.isCompact_preimage isCompact_univ⟩

/-- The nodes are isolated. -/
theorem eventually_notMem_nodes (hν : IsNormalisation ν) (q : S) :
    ∀ᶠ r in 𝓝[≠] q, r ∉ nodes S := by
  let c := chartAt Node q
  have hq : q ∈ c.source := mem_chart_source Node q
  have key : ∀ r ∈ c.source, r ∈ nodes S → ∀ i, coord i (c r) = 0 := by
    intro r hr hrn
    obtain ⟨x, rfl⟩ := hν.surjective r
    obtain ⟨y, hne, hy⟩ := hν.mem_nodes_iff.1 hrn
    exact hν.coord_eq_zero (chart_mem_atlas Node q) hr hy.symm hne.symm
  by_cases h : ∀ i, coord i (c q) = 0
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hq), self_mem_nhdsWithin]
      with r hr hne hrn
    refine hne (c.injOn hr hq (Subtype.ext (Prod.ext ?_ ?_)))
    exacts [(key r hr hrn false).trans (h false).symm, (key r hr hrn true).trans (h true).symm]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [c.open_source.mem_nhds hq, ((continuous_coord i).continuousAt.comp
      (c.continuousAt hq)).eventually_ne hi] with r hr hri hrn
    exact hri (key r hr hrn i)

/-- **A compact curve has finitely many nodes.** -/
theorem finite_nodes [CompactSpace S] (hν : IsNormalisation ν) : (nodes S).Finite := by
  by_contra h
  obtain ⟨q, -, hq⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_univ
    (subset_univ _)
  exact (accPt_iff_frequently_nhdsNE.1 hq) (hν.eventually_notMem_nodes q)

end IsNormalisation

end StableMappingClass.NodalSpace
