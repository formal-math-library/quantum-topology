import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace
import Canon.Other.Proofs.Lemmas.Topology.LocalDimension
import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Instances.RatLemmas

/-!
# Topological manifolds: charts, invariance and first examples

Interior and boundary are invariant under local homeomorphisms, a Euclidean chart yields a
half-space chart, and charted spaces on `ℝⁿ` or on the half-space are topological manifolds.
-/

noncomputable section

namespace Canon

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

theorem manifoldInterior_eq_univ_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    manifoldInterior n M = univ :=
  eq_univ_of_forall fun x ↦
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source (EuclideanSpace ℝ (Fin n)) x⟩

theorem manifoldBoundary_euclideanSpace : manifoldBoundary n (EuclideanSpace ℝ (Fin n)) = ∅ :=
  manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace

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

/-- The rationals are not a 1-manifold. -/
theorem not_isTopologicalManifoldWithBoundary_rat : ¬ IsTopologicalManifoldWithBoundary 1 ℚ := by
  intro h
  obtain ⟨e, he⟩ := h.exists_chart 0
  let γ : ℝ → EuclideanHalfSpace 1 := fun t ↦
    ⟨(e 0).val + EuclideanSpace.single 0 |t|, by simpa using add_nonneg (e 0).2 (abs_nonneg t)⟩
  have hγ : Continuous γ := (continuous_const.add ((PiLp.continuous_toLp 2 _).comp
    (continuous_single (A := fun _ : Fin 1 ↦ ℝ) 0 |>.comp continuous_abs))).subtype_mk _
  have h0 : γ 0 = e 0 := Subtype.ext (by simp [γ])
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hγ.continuousAt.preimage_mem_nhds (h0 ▸ e.open_target.mem_nhds (e.map_source he) :
      e.target ∈ 𝓝 (γ 0)))
  have hmem : (δ : ℝ) ∈ Metric.closedBall (0 : ℝ) δ := by simp [abs_of_pos hδ]
  have hconn : IsPreconnected (e.symm '' (γ '' Metric.closedBall (0 : ℝ) δ)) := by
    refine ((convex_closedBall _ _).isPreconnected.image γ hγ.continuousOn).image _
      (e.continuousOn_symm.mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact hsub ht
  have heq : e.symm (γ δ) = e.symm (γ 0) :=
    hconn.subsingleton ⟨_, ⟨δ, hmem, rfl⟩, rfl⟩ ⟨_, ⟨0, Metric.mem_closedBall_self hδ.le, rfl⟩, rfl⟩
  have := congr_arg (fun z : EuclideanHalfSpace 1 ↦ z.val 0)
    (e.symm.injOn (hsub hmem) (hsub (Metric.mem_closedBall_self hδ.le)) heq)
  simp [γ, hδ.ne'] at this

end Canon
