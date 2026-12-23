/-
The boundary of a manifold modelled on a half-space: short paths and tangent vectors.
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Analysis.Convex.PathConnected

/-!
# Paths and derivatives along the boundary

Near a boundary point the boundary points are joined to it by short paths inside the boundary,
and a function that is constant on the nearby boundary points has derivative zero on the vectors
tangent to the boundary, those whose first coordinate in the chart at the point is zero.

## Main results

* `Manifold.HalfSpace.eventually_joinedIn_boundary`: the short paths.
* `Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary`: the vanishing of the derivative.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- A segment of the bounding hyperplane near the coordinates of a boundary point consists of
coordinates of boundary points. -/
theorem extChartAt_symm_mem_boundary {x : M} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡∂ n) x).target) (hz0 : z 0 = 0) :
    (extChartAt (𝓡∂ n) x).symm z ∈ (𝓡∂ n).boundary M := by
  have hs : (extChartAt (𝓡∂ n) x).symm z ∈ (chartAt (EuclideanHalfSpace n) x).source := by
    rw [← extChartAt_source (I := 𝓡∂ n)]
    exact (extChartAt (𝓡∂ n) x).map_target hz
  refine (isBoundaryPoint_iff_extChartAt_apply_zero hs).2 ?_
  rw [(extChartAt (𝓡∂ n) x).right_inv hz, hz0]

/-- The boundary points near a boundary point are joined to it inside the boundary and a given
neighbourhood. -/
theorem eventually_joinedIn_boundary {x : M} (hx : x ∈ (𝓡∂ n).boundary M) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∀ᶠ w in 𝓝 x, w ∈ (𝓡∂ n).boundary M → JoinedIn (U ∩ (𝓡∂ n).boundary M) x w := by
  set e := extChartAt (𝓡∂ n) x with he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) x)
      (show e.symm ⁻¹' U ∈ 𝓝[range (𝓡∂ n)] (e x) from mem_map.1
        ((map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ n) x).symm ▸ hU)))
  set P : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (e x) r ∩ {u | u 0 = 0}
  have hPsub : ∀ u ∈ P, u ∈ e.target ∧ e.symm u ∈ U := fun u hu => by
    refine (fun h => ⟨h.1, h.2⟩) (hball ⟨hu.1, ?_⟩)
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hu.2.ge
  have hx0 : e x ∈ P :=
    ⟨Metric.mem_ball_self hr, (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1
      hx⟩
  have hP : IsPathConnected P :=
    ((convex_ball _ _).inter ((convex_singleton (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap)).isPathConnected ⟨_, hx0⟩
  have himg := hP.image' ((continuousOn_extChartAt_symm x).mono fun u hu => (hPsub u hu).1)
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ n) x,
    (continuousAt_extChartAt (I := 𝓡∂ n) x).preimage_mem_nhds (Metric.ball_mem_nhds (e x) hr)]
    with w hws hwb hw
  have hwP : e w ∈ P := ⟨hwb, (isBoundaryPoint_iff_extChartAt_apply_zero
    (extChartAt_source (I := 𝓡∂ n) (M := M) x ▸ hws)).1 hw⟩
  refine JoinedIn.mono (himg.joinedIn x ⟨e x, hx0, e.left_inv (mem_extChartAt_source x)⟩ w
    ⟨e w, hwP, e.left_inv hws⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(hPsub u hu).2, extChartAt_symm_mem_boundary (hPsub u hu).1 hu.2⟩

/-- A function that is constant on the boundary points near `x` has derivative zero on the
vectors tangent to the boundary at `x`. -/
theorem mfderiv_eq_zero_of_const_on_boundary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {x : M} (hx : x ∈ (𝓡∂ n).boundary M)
    (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, F) f x)
    (hc : ∀ᶠ w in 𝓝 x, w ∈ (𝓡∂ n).boundary M → f w = f x) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v 0 = 0) : mfderiv (𝓡∂ n) 𝓘(ℝ, F) f x v = (0 : F) := by
  set e := extChartAt (𝓡∂ n) x
  set g : EuclideanSpace ℝ (Fin n) → F := f ∘ e.symm
  have hd : HasFDerivWithinAt g (fderivWithin ℝ g (range (𝓡∂ n)) (e x)) (range (𝓡∂ n)) (e x) :=
    hf.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  have hm : mfderiv (𝓡∂ n) 𝓘(ℝ, F) f x = fderivWithin ℝ g (range (𝓡∂ n)) (e x) := hf.mfderiv
  rw [hm]
  have hx0 : e x 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hx
  have hline : ∀ t : ℝ, e x + t • v ∈ range (𝓡∂ n) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (e x + t • v) 0
    simp [hx0, hv]
  have hl : HasDerivAt (fun t : ℝ => e x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e x)
  have hg := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (Eventually.of_forall hline) (by simp)
  have ht : Tendsto (fun t : ℝ => e x + t • v) (𝓝 0) (𝓝[range (𝓡∂ n)] (e x)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hl.continuousAt.tendsto, Eventually.of_forall hline⟩
  have hev : g ∘ (fun t : ℝ => e x + t • v) =ᶠ[𝓝 0] fun _ => f x := by
    have h1 : ∀ᶠ z in 𝓝[range (𝓡∂ n)] (e x),
        z ∈ e.target ∧ (e.symm z ∈ (𝓡∂ n).boundary M → f (e.symm z) = f x) := by
      refine (eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin x)).and ?_
      rw [← map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ n) x, eventually_map] at hc
      exact hc
    filter_upwards [ht.eventually h1] with t ht'
    exact ht'.2 (extChartAt_symm_mem_boundary ht'.1 (by simp [hx0, hv]))
  exact (hg.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const _ _)

end Manifold.HalfSpace

end
