import Canon.Lemmas.Port.Manifold.HalfSpace
import Canon.Lemmas.Port.Topology.LocalDimension
import Canon.Lemmas.Port.Manifold.Topological
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Instances.RatLemmas

/-!
# Topological manifolds: charts, invariance and first examples

Interior and boundary are invariant under local homeomorphisms, a Euclidean chart yields a
half-space chart, and charted spaces on `ℝⁿ` or on the half-space are topological manifolds.
-/

noncomputable section

namespace Port

open Set Topology WithLp Function Manifold

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem OpenPartialHomeomorph.mem_manifoldInterior_iff (e : OpenPartialHomeomorph M N) {x : M}
    (hx : x ∈ e.source) : x ∈ manifoldInterior n M ↔ e x ∈ manifoldInterior n N := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.symm.trans c, ?_⟩
    simp [e.map_source hx, e.left_inv hx, hc]
  · rintro ⟨c, hc⟩
    refine ⟨e.trans c, ?_⟩
    simp [hx, hc]

theorem OpenPartialHomeomorph.mem_manifoldBoundary_iff (e : OpenPartialHomeomorph M N) {x : M}
    (hx : x ∈ e.source) : x ∈ manifoldBoundary n M ↔ e x ∈ manifoldBoundary n N :=
  not_congr (OpenPartialHomeomorph.mem_manifoldInterior_iff e hx)

theorem image_manifoldBoundary (h : M ≃ₜ N) :
    h '' manifoldBoundary n M = manifoldBoundary n N := by
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [h.injective.mem_set_image]
  exact OpenPartialHomeomorph.mem_manifoldBoundary_iff h.toOpenPartialHomeomorph (mem_univ x)

theorem image_manifoldInterior (h : M ≃ₜ N) :
    h '' manifoldInterior n M = manifoldInterior n N := by
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [h.injective.mem_set_image]
  exact OpenPartialHomeomorph.mem_manifoldInterior_iff h.toOpenPartialHomeomorph (mem_univ x)

theorem isOpen_manifoldInterior : IsOpen (manifoldInterior n M) := by
  refine isOpen_iff_forall_mem_open.2 fun x ⟨e, hx⟩ ↦
    ⟨e.source, fun y hy ↦ ⟨e, hy⟩, e.open_source, hx⟩

theorem isClosed_manifoldBoundary : IsClosed (manifoldBoundary n M) :=
  isOpen_manifoldInterior.isClosed_compl

theorem manifoldBoundary_eq_empty_iff :
    manifoldBoundary n M = ∅ ↔ manifoldInterior n M = univ := by
  simp [manifoldBoundary]

/-- A manifold with charts to the whole model space consists of interior points. -/
theorem manifoldInterior_eq_univ_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    manifoldInterior n M = univ :=
  eq_univ_of_forall fun x ↦
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source (EuclideanSpace ℝ (Fin n)) x⟩

variable [NeZero n]

theorem exists_halfSpace_chart_of_mem_manifoldInterior {x : M} (hx : x ∈ manifoldInterior n M) :
    ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ e.source := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨c.trans euclideanToHalfSpace, by simp [hc]⟩

theorem mem_manifoldInterior_of_pos {y : EuclideanHalfSpace n} (hy : 0 < y.val 0) :
    y ∈ manifoldInterior n (EuclideanHalfSpace n) :=
  ⟨euclideanToHalfSpace.symm, by simpa using hy⟩

theorem isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ [T2Space M]
    [SecondCountableTopology M] (h : manifoldInterior n M = univ) :
    IsTopologicalManifoldWithBoundary n M :=
  ⟨inferInstance, inferInstance, fun x ↦
    exists_halfSpace_chart_of_mem_manifoldInterior (h ▸ mem_univ x)⟩

theorem IsClosedTopologicalManifold.isTopologicalManifoldWithBoundary
    (h : IsClosedTopologicalManifold n M) : IsTopologicalManifoldWithBoundary n M :=
  have := h.t2Space
  have := h.secondCountable
  isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ h.interior_eq_univ

theorem isTopologicalManifoldWithBoundary_of_chartedSpace [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] : IsTopologicalManifoldWithBoundary n M :=
  ⟨inferInstance, inferInstance, fun x ↦
    ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source (EuclideanHalfSpace n) x⟩⟩

theorem IsTopologicalManifoldWithBoundary.of_homeomorph
    (h : IsTopologicalManifoldWithBoundary n M) (f : M ≃ₜ N) :
    IsTopologicalManifoldWithBoundary n N := by
  have := h.t2Space
  have := h.secondCountable
  refine ⟨f.t2Space, f.symm.secondCountableTopology, fun y ↦ ?_⟩
  obtain ⟨e, he⟩ := h.exists_chart (f.symm y)
  exact ⟨f.symm.toOpenPartialHomeomorph.trans e, by simp [he]⟩

/-- A point on the bounding hyperplane of the half-space has no Euclidean neighbourhood. -/
theorem not_mem_manifoldInterior_of_eq_zero {p : EuclideanHalfSpace n} (hp : p.val 0 = 0) :
    p ∉ manifoldInterior n (EuclideanHalfSpace n) :=
  fun ⟨e, he⟩ ↦ notMem_source_of_apply_zero_eq_zero e hp he

theorem mem_manifoldBoundary_halfSpace_iff {p : EuclideanHalfSpace n} :
    p ∈ manifoldBoundary n (EuclideanHalfSpace n) ↔ p.val 0 = 0 :=
  ⟨fun h ↦ (p.2.eq_or_lt).elim Eq.symm fun h' ↦ absurd (mem_manifoldInterior_of_pos h') h,
    not_mem_manifoldInterior_of_eq_zero⟩

/-- A boundary point is exactly one that some half-space chart sends to the hyperplane. -/
theorem IsTopologicalManifoldWithBoundary.mem_manifoldBoundary_iff
    (h : IsTopologicalManifoldWithBoundary n M) {x : M} :
    x ∈ manifoldBoundary n M ↔
      ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ e.source ∧ (e x).val 0 = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨e, he, h0⟩ ↦ (OpenPartialHomeomorph.mem_manifoldBoundary_iff e he).2
    (mem_manifoldBoundary_halfSpace_iff.2 h0)⟩
  obtain ⟨e, he⟩ := h.exists_chart x
  exact ⟨e, he, mem_manifoldBoundary_halfSpace_iff.1
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e he).1 hx)⟩

/-- For a manifold modelled on the half-space the boundary is that of the model with corners. -/
theorem manifoldBoundary_eq_boundary [ChartedSpace (EuclideanHalfSpace n) M] :
    manifoldBoundary n M = (𝓡∂ n).boundary M := by
  ext x
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff (chartAt (EuclideanHalfSpace n) x)
    (mem_chart_source (EuclideanHalfSpace n) x), mem_manifoldBoundary_halfSpace_iff]
  change _ ↔ extChartAt (𝓡∂ n) x x ∈ frontier (range (𝓡∂ n))
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm]

end Port
