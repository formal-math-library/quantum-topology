/-
The irreducible locus of the representation space of a surface group is a smooth manifold in
trace coordinates.
-/
import Canon.Lemmas.SU2Rep.Liouville

/-!
# Trace charts of the irreducible locus of a surface group

A chart by trace functions in the sense of `SU2Rep.TraceChart` (an open set of parameters, a
smooth family of irreducible representations on which `n` trace functions are the coordinates
of the parameter, with an open set of classes) gives a trace chart of the irreducible locus in
the sense of `SU2Rep.HasTraceCharts.IsTraceChart`.

* `SU2Rep.TraceChart.exists_isTraceChart`: the trace chart of the irreducible locus defined by
  a chart by trace functions, around a class of its image.
* `SU2Rep.hasTraceCharts_of_forall_exists_traceChart`: if every irreducible class lies in the
  image of such a chart with `n` parameters, the irreducible locus is a smooth manifold of
  dimension `n` in trace coordinates.
* `SU2Rep.IsStandardGenerators.hasTraceCharts`: for a group with standard generators of genus
  `g`, the fundamental group of a closed oriented surface of genus `g`, the irreducible locus is
  a smooth manifold of dimension `6 g - 6` in trace coordinates.
-/

open Matrix Topology
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- A chart by trace functions defines a trace chart of the irreducible locus around every
class of its image: the coordinates are the trace functions of the chart, the domain is the set
of the classes of the chart, and the image is the set of the parameters. -/
theorem TraceChart.exists_isTraceChart (c : TraceChart Γ n) (x : irreducibleLocus Γ)
    (hx : x.1 ∈ c.image) :
    ∃ e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n)),
      HasTraceCharts.IsTraceChart e ∧ x ∈ e.source ∧ e.source = Subtype.val ⁻¹' c.image ∧
        e.target = c.V ∧ ∀ z, e z = traceCoord c.γ z := by
  classical
  set inv : EuclideanSpace ℝ (Fin n) → irreducibleLocus Γ := fun y =>
    if hy : y ∈ c.V then ⟨RepSpace.mk (c.σ y), c.image_subset (c.mk_mem_image hy)⟩ else x
    with hinv
  have hinv_val : ∀ y ∈ c.V, (inv y).1 = RepSpace.mk (c.σ y) := fun y hy => by
    rw [hinv]
    simp only [dif_pos hy]
  let e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun z => c.coord z.1
      invFun := inv
      source := Subtype.val ⁻¹' c.image
      target := c.V
      map_source' := fun z hz => c.coord_mem hz
      map_target' := fun y hy => by
        change (inv y).1 ∈ c.image
        rw [hinv_val y hy]
        exact c.mk_mem_image hy
      left_inv' := fun z hz => by
        refine Subtype.ext ?_
        rw [hinv_val _ (c.coord_mem hz)]
        exact c.mk_coord hz
      right_inv' := fun y hy => by
        rw [hinv_val y hy]
        exact c.coord_mk hy
      open_source := c.isOpen_image.preimage continuous_subtype_val
      open_target := c.isOpen_V
      continuousOn_toFun := (c.continuous_coord.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        exact c.continuousOn_mk.congr fun y hy => hinv_val y hy }
  refine ⟨e, ⟨⟨c.γ, fun z _ => rfl⟩, fun δ => ?_⟩, hx, rfl, rfl, fun z => rfl⟩
  refine (contDiffOn_re_trace c.contDiffOn δ).congr fun y hy => ?_
  change RepSpace.trace δ (inv y).1 = _
  rw [hinv_val y hy, repSpaceTrace_mk]

/-- If every class of irreducible representations of `Γ` lies in the image of a chart by `n`
trace functions, the irreducible locus of `Γ` is a smooth manifold of dimension `n` in trace
coordinates. -/
theorem hasTraceCharts_of_forall_exists_traceChart
    (h : ∀ x ∈ irreducibleLocus Γ, ∃ c : TraceChart Γ n, x ∈ c.image) : HasTraceCharts Γ n := by
  refine ⟨fun x => ?_⟩
  obtain ⟨c, hc⟩ := h x.1 x.2
  obtain ⟨e, he, hxe, -⟩ := c.exists_isTraceChart x hc
  exact ⟨e, he, hxe⟩

/-- **The irreducible locus of a surface group is a smooth manifold.**  For a group `Γ` with
standard generators of genus `g`, the irreducible locus of the representation space of `Γ` is a
smooth manifold of dimension `6 g - 6` on which the trace functions are smooth and serve as
local coordinates. -/
theorem IsStandardGenerators.hasTraceCharts {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) : HasTraceCharts Γ (6 * g - 6) := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  refine hasTraceCharts_of_forall_exists_traceChart fun x hx => ?_
  rw [← hc] at hx
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
  exact ⟨c m, hm⟩

end SU2Rep
