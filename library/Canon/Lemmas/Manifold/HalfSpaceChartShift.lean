/-
Moving a point of a chart with values in a half-space along one coordinate.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Shifting a point along a coordinate of a half-space chart

A chart of a manifold with boundary takes its values in the half-space of the points of `ℝⁿ`
whose first coordinate is not negative.  Raising one coordinate of a point of the half-space
keeps it in the half-space, and the target of the chart is open there.  So every neighbourhood
of a point of the source of the chart contains points of the source whose image has one chosen
coordinate larger than that of the image of the point, and the same other coordinates.

* `Manifold.exists_mem_source_coord_lt`: the statement.
-/

open Set Topology

namespace Manifold

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]

/-- Let `φ` be a chart with values in the half-space of `ℝⁿ`, `x` a point of its source and `i`
a coordinate.  Every neighbourhood of `x` contains a point of the source of `φ` whose image
under `φ` has a larger coordinate `i` than the image of `x` and agrees with it in all the other
coordinates. -/
theorem exists_mem_source_coord_lt (φ : OpenPartialHomeomorph W (EuclideanHalfSpace n)) {x : W}
    (hx : x ∈ φ.source) (i : Fin n) {U : Set W} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ φ.source, y ∈ U ∧ (φ x).1 i < (φ y).1 i ∧ ∀ j, j ≠ i → (φ y).1 j = (φ x).1 j := by
  -- the points of the half-space got from `φ x` by raising the coordinate `i`
  let g : ℝ → EuclideanHalfSpace n := fun ε =>
    ⟨(φ x).1 + |ε| • EuclideanSpace.single i (1 : ℝ), by
      have h0 : 0 ≤ (|ε| • EuclideanSpace.single i (1 : ℝ)) 0 := by
        by_cases h : (0 : Fin n) = i <;> simp [h]
      rw [PiLp.add_apply]
      exact add_nonneg (φ x).2 h0⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hg0 : g 0 = φ x := Subtype.ext (by simp [g])
  have hV : φ.symm ⁻¹' (U ∩ φ.source) ∩ φ.target ∈ 𝓝 (φ x) := by
    refine Filter.inter_mem ?_ (φ.open_target.mem_nhds (φ.map_source hx))
    refine (φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds ?_
    rw [φ.left_inv hx]
    exact Filter.inter_mem hU (φ.open_source.mem_nhds hx)
  have hpre : g ⁻¹' (φ.symm ⁻¹' (U ∩ φ.source) ∩ φ.target) ∈ 𝓝 (0 : ℝ) := by
    refine hg.continuousAt.preimage_mem_nhds ?_
    rw [hg0]
    exact hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨⟨hU', hs⟩, ht⟩ := hball hmem
  refine ⟨φ.symm (g (δ / 2)), hs, hU', ?_, fun j hj => ?_⟩
  · rw [φ.right_inv ht]
    simp [g, abs_of_pos (half_pos hδ), hδ]
  · rw [φ.right_inv ht]
    simp [g, hj]

end Manifold
