import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The interior near a boundary point

Every point of a manifold with boundary has arbitrarily small neighbourhoods that meet the
interior in a non-empty connected set.

## Main results

* `Canon.exists_nhds_isPreconnected_inter_interior`: the neighbourhoods;
* `Canon.mem_connectedComponentIn_interior`: components of the interior.
-/

noncomputable section

open Set Metric
open Filter (inter_mem univ_mem)
open scoped Manifold Topology ContDiff

namespace Canon

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- Small neighbourhoods meet the interior in non-empty connected sets. -/
theorem exists_nhds_isPreconnected_inter_interior (x : M) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, N ⊆ V ∧ (N ∩ J.interior M).Nonempty ∧ IsPreconnected (N ∩ J.interior M) := by
  set φ := extChartAt J x
  obtain ⟨r, hr, hball⟩ := mem_nhdsWithin_iff.1 (inter_mem
    (extChartAt_target_mem_nhdsWithin x)
    (by simpa using
      extChartAt_preimage_mem_nhdsWithin (s := univ) (I := J) (by rwa [nhdsWithin_univ])))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r ∩ V, inter_mem (inter_mem
    (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))) hV,
    inter_subset_right, ?_⟩
  set B := ball (φ x) r ∩ interior (range J)
  have hBsub : B ⊆ φ.target ∩ φ.symm ⁻¹' V := fun y hy => hball ⟨hy.1, interior_subset hy.2⟩
  have hint : ∀ y ∈ φ.source, y ∈ J.interior M ↔ φ y ∈ interior (range J) := fun y hy => by
    have hys : y ∈ (chartAt H x).source := by simpa [φ] using hy
    exact (J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hys).trans
      ⟨fun h => (chartAt H x).interior_extend_target_subset_interior_range h, fun h =>
        (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hys) h⟩
  have himage : φ.source ∩ φ ⁻¹' ball (φ x) r ∩ V ∩ J.interior M = φ.symm '' B := by
    ext y
    constructor
    · rintro ⟨⟨⟨hys, hyb⟩, -⟩, hyi⟩
      exact ⟨φ y, ⟨hyb, (hint y hys).1 hyi⟩, φ.left_inv hys⟩
    · rintro ⟨z, hzB, rfl⟩
      have hz := hBsub hzB
      have hzs := φ.map_target hz.1
      refine ⟨⟨⟨hzs, ?_⟩, hz.2⟩, (hint _ hzs).2 (by rw [φ.right_inv hz.1]; exact hzB.2)⟩
      rw [mem_preimage, φ.right_inv hz.1]; exact hzB.1
  rw [himage]
  refine ⟨Nonempty.image _ ?_,
    ((convex_ball _ r).inter J.convex_range.interior).isPreconnected.image
    _ ((continuousOn_extChartAt_symm x).mono fun z hz => (hBsub hz).1)⟩
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_nhds.1 (J.range_subset_closure_interior
    (extChartAt_target_subset_range x (mem_extChartAt_target x))) _ (ball_mem_nhds (φ x) hr)
  exact ⟨y, hy, hyb⟩

/-- Every point is a limit of interior points. -/
theorem mem_closure_interior (x : M) : x ∈ closure (J.interior M) :=
  mem_closure_iff_nhds.2 fun _ hV =>
    let ⟨_, _, hNV, ⟨y, hyN, hyi⟩, _⟩ := exists_nhds_isPreconnected_inter_interior (J := J) x hV
    ⟨y, hNV hyN, hyi⟩

/-- Interior points of one component are in one component of the interior. -/
theorem mem_connectedComponentIn_interior {x y : M} (hx : x ∈ J.interior M) (hy : y ∈ J.interior M)
    (h : y ∈ connectedComponent x) : y ∈ connectedComponentIn (J.interior M) x := by
  choose N hN _ hne hc using fun z : M =>
    exists_nhds_isPreconnected_inter_interior (J := J) z (univ_mem : univ ∈ 𝓝 z)
  set k : M → Set M := fun z => connectedComponentIn (J.interior M) (hne z).some with hk
  have hmem : ∀ z w, w ∈ N z ∩ J.interior M → k z = connectedComponentIn (J.interior M) w :=
    fun z w hw => connectedComponentIn_eq
      ((hc z).subset_connectedComponentIn (hne z).some_mem inter_subset_right hw)
  have hloc : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq k).2 fun z => by
    filter_upwards [eventually_eventually_nhds.2 (hN z)] with z' hz'
    obtain ⟨w, ⟨hwN, hwN'⟩, hwi⟩ := mem_closure_iff_nhds.1 (mem_closure_interior (J := J) z')
      _ (inter_mem hz' (hN z'))
    rw [hmem z w ⟨hwN, hwi⟩, hmem z' w ⟨hwN', hwi⟩]
  have he := hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent h
    mem_connectedComponent
  rw [hmem y y ⟨mem_of_mem_nhds (hN y), hy⟩, hmem x x ⟨mem_of_mem_nhds (hN x), hx⟩] at he
  exact he ▸ mem_connectedComponentIn hy

end Canon
