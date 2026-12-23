/-
Changes of coordinates of tangent vectors, and cutoff functions.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Smooth changes of tangent coordinates and cutoff functions

## Main results

* `Manifold.contMDiffAt_tangentCoordChange`: changes of coordinates of tangent vectors are smooth.
* `Manifold.exists_contMDiff_cutoff`: cutoff functions which are one near a closed set.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The changes of coordinates of tangent vectors are smooth where both charts are defined. -/
theorem contMDiffAt_tangentCoordChange {c d x : M} (hc : x ∈ (extChartAt I c).source)
    (hd : x ∈ (extChartAt I d).source) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (tangentCoordChange I c d) x := by
  have : IsManifold I (∞ + 1) M := inferInstanceAs (IsManifold I ∞ M)
  have h := (tangentBundleCore I M).contMDiffOn_coordChange (n := ∞) I
    (h := tangentBundleCore.isContMDiff) (achart _ c) (achart _ d)
  simp only [tangentBundleCore_baseSet, coe_achart, ← extChartAt_source I] at h
  exact h.contMDiffAt
    (((isOpen_extChartAt_source c).inter (isOpen_extChartAt_source d)).mem_nhds ⟨hc, hd⟩)

omit [IsManifold I ∞ M] in
/-- A product with a function is smooth if the other factor is smooth on its support. -/
theorem contMDiffAt_smul_of_tsupport {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : M → ℝ} {g : M → K} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hg : x ∈ tsupport f → ContMDiffAt I 𝓘(ℝ, K) ∞ g x) :
    ContMDiffAt I 𝓘(ℝ, K) ∞ (fun y => f y • g y) x := by
  by_cases hx : x ∈ tsupport f
  · exact hf.smul (hg hx)
  · refine (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    rw [hy, Pi.zero_apply, zero_smul]

/-- The coordinates in the chart at `c` read in the chart at `x`. -/
theorem contMDiffAt_coordChange_comp {c x : M} (hc : x ∈ (extChartAt I c).source) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => (tangentCoordChange I y c y).comp (tangentCoordChange I x y y)) x := by
  refine (contMDiffAt_tangentCoordChange (mem_extChartAt_source x) hc).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x, extChartAt_source_mem_nhds' hc]
    with y hy hy'
  ext v
  exact tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy'⟩

/-- The inverse coordinates of the chart at `c` read in the chart at `x`. -/
theorem contMDiffAt_comp_coordChange {c x : M} (hc : x ∈ (extChartAt I c).source) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => (tangentCoordChange I y x y).comp (tangentCoordChange I c y y)) x := by
  refine (contMDiffAt_tangentCoordChange hc (mem_extChartAt_source x)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x, extChartAt_source_mem_nhds' hc]
    with y hy hy'
  ext v
  exact tangentCoordChange_comp ⟨⟨hy', mem_extChartAt_source y⟩, hy⟩

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- A cutoff which is one near a closed set, with support in a given open set around it. -/
theorem exists_contMDiff_cutoff {s U : Set M} (hs : IsClosed s) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ tsupport f ⊆ U ∧ ∀ᶠ x in 𝓝ˢ s, f x = 1 := by
  obtain ⟨V, hV, hsV, hVU⟩ := normal_exists_closure_subset hs hU hsU
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I hs
    (hsV.trans (interior_maximal Subset.rfl hV))
  refine ⟨f, f.contMDiff, (closure_mono fun x hx => ?_).trans hVU, hf1⟩
  by_contra h
  exact hx (hf0 x h)

end Manifold
