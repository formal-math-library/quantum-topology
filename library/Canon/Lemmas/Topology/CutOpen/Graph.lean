/-
Graphs in surfaces, by plane charts in which they are made of rays.
-/
import Canon.Lemmas.Topology.CutOpen.Rays

/-!
# Graphs in surfaces

A graph in a surface is a closed set that is made of finitely many rays in a plane chart around each
of its points.

## Main definitions

* `Topology.IsGraphIn Γ V`: the closed set `Γ` is a graph in a surface, with vertices in `V`.
* `Topology.bentLine ζ ζ'`: the line made of two rays.

## Main results

* `Topology.IsGraphIn.isClosed`, `Topology.IsGraphIn.isClosed_vertices`: graphs are closed, and so
  are their sets of vertices.
* `Topology.IsGraphIn.finite_vertices`: in a compact surface they have finitely many vertices.
* `Topology.isClosedEmbedding_bentLine`: the bent line is a line in the plane.
* `Topology.IsClosedEmbedding.isCutOpen`: a closed part is cut open along its complement.
* `Topology.IsCutOpen.locallyConnectedSpace`: spaces cut open are locally connected.
-/

open Set Filter

namespace Topology

/-- Every nonzero complex number lies on a ray. -/
theorem exists_ray {z : ℂ} (hz : z ≠ 0) : ∃ (ζ : Circle) (r : ℝ), 0 < r ∧ z = r * ζ :=
  ⟨Circle.exp z.arg, ‖z‖, norm_pos_iff.2 hz, by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

/-- A locally connected closed part is cut open along its complement. -/
theorem IsClosedEmbedding.isCutOpen {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [LocallyConnectedSpace Z] {i : Z → X} (hi : IsClosedEmbedding i) : IsCutOpen (range i) i where
  isProperMap := hi.isProperMap
  finite_fiber x := Set.Subsingleton.finite fun _ ha _ hb =>
    hi.injective ((mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hb).symm)
  bijOn := ⟨fun _ h => h, hi.injective.injOn, fun x ⟨z, hz⟩ => ⟨z, mem_range_self z, hz⟩⟩
  dense := by simp
  exists_isPreconnected y V hV := by
    obtain ⟨U, hUV, hU, hyU, hUc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› y V hV
    exact ⟨U, hU.mem_nhds hyU, hUV, by simpa using hUc.isPreconnected⟩

/-- Spaces cut open are locally connected. -/
theorem IsCutOpen.locallyConnectedSpace {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {R : Set X} {π : Z → X} (h : IsCutOpen R π) : LocallyConnectedSpace Z := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun z V hV => ?_
  obtain ⟨U, hU, hUV, hc⟩ := h.exists_isPreconnected z V hV
  refine ⟨U ∩ closure (U ∩ π ⁻¹' R), mem_of_superset (interior_mem_nhds.2 hU) fun y hy => ?_,
    hc.subset_closure (fun y hy => ⟨hy.1, subset_closure hy⟩) inter_subset_right,
    inter_subset_left.trans hUV⟩
  exact ⟨interior_subset hy, closure_mono (inter_subset_inter_left _ interior_subset)
    (h.dense.open_subset_closure_inter isOpen_interior hy)⟩

section BentLine

variable {ζ ζ' : Circle} {u : ℝ}

/-- The line made of the rays of `ζ`, for the negative numbers, and of `ζ'`. -/
def bentLine (ζ ζ' : Circle) (u : ℝ) : ℂ := (max u 0 : ℝ) * ζ' + (max (-u) 0 : ℝ) * ζ

theorem bentLine_of_nonneg (hu : 0 ≤ u) : bentLine ζ ζ' u = u * ζ' := by
  simp [bentLine, hu]

theorem bentLine_neg (hu : 0 ≤ u) : bentLine ζ ζ' (-u) = u * ζ := by
  simp [bentLine, hu]

@[fun_prop]
theorem continuous_bentLine : Continuous (bentLine ζ ζ') := by
  unfold bentLine
  fun_prop

theorem norm_bentLine : ‖bentLine ζ ζ' u‖ = |u| := by
  rcases le_total 0 u with hu | hu
  · simp [bentLine_of_nonneg hu, Circle.norm_coe]
  · have := bentLine_neg (ζ := ζ) (ζ' := ζ') (neg_nonneg.2 hu)
    rw [neg_neg] at this
    simp [this, Circle.norm_coe]

theorem bentLine_injective (h : ζ ≠ ζ') : Function.Injective (bentLine ζ ζ') := by
  have h0 {r : ℝ} (hr : 0 ≤ r) (e : bentLine ζ ζ' (-r) = bentLine ζ ζ' r) : r = 0 := by
    rw [bentLine_neg hr, bentLine_of_nonneg hr] at e
    by_contra h0
    exact h (eq_and_eq_of_mul_circle_eq (hr.lt_of_ne' h0) hr e).2
  intro u v e
  rcases abs_eq_abs.1 (by rw [← norm_bentLine, e, norm_bentLine] : |u| = |v|) with h1 | rfl
  · exact h1
  rcases le_total 0 v with hv | hv
  · rw [h0 hv e, neg_zero]
  · rw [neg_eq_zero.1 (h0 (neg_nonneg.2 hv) (by rw [neg_neg, e])), neg_zero]

/-- The bent line is a line in the plane. -/
theorem isClosedEmbedding_bentLine (h : ζ ≠ ζ') : IsClosedEmbedding (bentLine ζ ζ') := by
  refine .of_continuous_injective_isClosedMap continuous_bentLine (bentLine_injective h)
    (IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_bentLine, ?_⟩))
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_bentLine]
  exact tendsto_norm_cobounded_atTop

theorem mul_mem_range_bentLine {r : ℝ} (hr : 0 < r) {ξ : Circle} :
    (r * ξ : ℂ) ∈ range (bentLine ζ ζ') ↔ ξ ∈ ({ζ, ζ'} : Set Circle) := by
  constructor
  · rintro ⟨u, hu⟩
    rcases le_total 0 u with h | h
    · rw [bentLine_of_nonneg h] at hu
      exact .inr (eq_and_eq_of_mul_circle_eq hr h hu.symm).2
    · rw [← neg_neg u, bentLine_neg (neg_nonneg.2 h)] at hu
      exact .inl (eq_and_eq_of_mul_circle_eq hr (neg_nonneg.2 h) hu.symm).2
  · rintro (rfl | rfl)
    · exact ⟨-r, bentLine_neg hr.le⟩
    · exact ⟨r, bentLine_of_nonneg hr.le⟩

end BentLine

variable {X : Type*} [TopologicalSpace X] {Γ V : Set X}

/-- The set `Γ` is a graph in the surface `X` with vertices in `V`: every point is the centre of a
plane chart without further vertices in which `Γ` is made of finitely many rays, of none off `Γ` and
of two at the points of `Γ` that are no vertices. -/
structure IsGraphIn (Γ V : Set X) : Prop where
  exists_chart : ∀ x, ∃ (F : Set Circle) (ψ : ℂ → X), F.Finite ∧ IsOpenEmbedding ψ ∧ ψ 0 = x ∧
    (∀ (ζ : Circle) (r : ℝ), 0 < r → (ψ (r * ζ) ∈ Γ ↔ ζ ∈ F)) ∧ (x ∈ Γ ↔ F.Nonempty) ∧
    (x ∈ Γ → x ∉ V → F.ncard = 2) ∧ ∀ z ≠ 0, ψ z ∉ V

/-- A graph is closed. -/
theorem IsGraphIn.isClosed (h : IsGraphIn Γ V) : IsClosed Γ := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨F, ψ, -, hψ, hψx, hψF, hne, -⟩ := h.exists_chart x
  refine mem_of_superset (hψ.isOpen_range.mem_nhds ⟨0, hψx⟩) ?_
  rintro _ ⟨z, rfl⟩ hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact hx (hψx ▸ hz)
  · obtain ⟨ζ, r, hr, rfl⟩ := exists_ray hz0
    exact hx (hne.2 ⟨ζ, (hψF ζ r hr).1 hz⟩)

/-- The vertices form a closed set. -/
theorem IsGraphIn.isClosed_vertices (h : IsGraphIn Γ V) : IsClosed V := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨F, ψ, -, hψ, hψx, -, -, -, hV⟩ := h.exists_chart x
  refine mem_of_superset (hψ.isOpen_range.mem_nhds ⟨0, hψx⟩) ?_
  rintro _ ⟨z, rfl⟩ hz
  rcases eq_or_ne z 0 with rfl | hz0
  exacts [hx (hψx ▸ hz), hV z hz0 hz]

/-- A compact surface has finitely many vertices. -/
theorem IsGraphIn.finite_vertices [CompactSpace X] (h : IsGraphIn Γ V) : V.Finite := by
  choose F ψ _ hψ hψx _ _ _ hV using h.exists_chart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => range (ψ x))
    (fun x => (hψ x).isOpen_range) fun x _ => mem_iUnion.2 ⟨x, 0, hψx x⟩
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨y, hy, z, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  rcases eq_or_ne z 0 with rfl | hz
  · rwa [hψx]
  · exact absurd hx (hV y z hz)

end Topology
