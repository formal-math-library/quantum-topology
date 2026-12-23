/-
Maps with bijective differential at a boundary point, as coordinates.
-/
import Canon.Lemmas.Manifold.BoundaryInverse

/-!
# Coordinates at a boundary point

## Main results

* `Manifold.HalfSpace.injOn_and_nhdsWithin_le_map`: a map to a half-space with bijective
  differential at a boundary point gives coordinates near the point.
-/

open Filter Function Manifold Set Topology
open scoped ContDiff

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- **Coordinates at a boundary point**: a map to euclidean space with bijective differential that
sends the boundary to a hyperplane, and the other points to one side of it, is injective near the
point, and open as a map to the half-space. -/
theorem injOn_and_nhdsWithin_le_map {ψ : W → EuclideanSpace ℝ (Fin n)} {w₀ : W}
    (hψ : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 ψ w₀)
    (hb : Bijective (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ w₀))
    (hw₀ : w₀ ∈ (𝓡∂ n).boundary W) (hpos : ∀ᶠ w in 𝓝 w₀, 0 ≤ ψ w 0)
    (hbd : ∀ᶠ w in 𝓝 w₀, w ∈ (𝓡∂ n).boundary W → ψ w 0 = 0) :
    (∃ G ∈ 𝓝 w₀, InjOn ψ G) ∧ 𝓝[{y | 0 ≤ y 0}] ψ w₀ ≤ map ψ (𝓝 w₀) := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, he₀]
  have hrange : range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  set e := extChartAt (𝓡∂ n) w₀ with he
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := ψ ∘ e.symm with hφ
  have hφ0 : φ (e w₀) = ψ w₀ := congrArg ψ (extChartAt_to_inv w₀)
  have hc : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} (e w₀) := by
    rw [← hrange]
    exact (contMDiffAt_iff.1 hψ).2
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ w₀)
      (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have hA : HasFDerivWithinAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      {u | 0 ≤ ℓ u} (e w₀) := by
    rw [← hrange]
    exact (hψ.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
  have hu₀ : ℓ (e w₀) = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ w₀)).1 hw₀
  have hmap : map e.symm (𝓝[{u | 0 ≤ ℓ u}] e w₀) = 𝓝 w₀ := by
    rw [← hrange]
    exact map_extChartAt_symm_nhdsWithin_range w₀
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ', hψ', hψ'φ, -⟩ := exists_hasStrictFDerivAt_eqOn ℓ hℓe₀ hu₀.ge hc hA
    refine ⟨e.source ∩ e ⁻¹' (hψ'.toOpenPartialHomeomorph ψ').source, inter_mem
      (extChartAt_source_mem_nhds w₀) ((continuousAt_extChartAt w₀).preimage_mem_nhds
        ((hψ'.toOpenPartialHomeomorph ψ').open_source.mem_nhds
          hψ'.mem_toOpenPartialHomeomorph_source)), fun w hw w' hw' h => ?_⟩
    have h1 : ∀ w ∈ e.source, ψ' (e w) = ψ w := fun w hw =>
      (hψ'φ _ (hrange ▸ mem_range_self _ : e w ∈ {u | 0 ≤ ℓ u})).trans
        (congrArg ψ (e.left_inv hw))
    exact e.injOn hw.1 hw'.1 ((hψ'.toOpenPartialHomeomorph ψ').injOn hw.2 hw'.2
      ((h1 w hw.1).trans (h.trans (h1 w' hw'.1).symm)))
  · rw [← hmap, eventually_map] at hpos hbd
    have h1 := nhdsWithin_le_map_of_boundary ℓ ℓ hℓe₀ hu₀ hc A hA hpos ?_ fun h => by
      simp [h] at hℓe₀
    · rw [hφ0, hφ, ← map_map, hmap] at h1
      exact h1
    · have h2 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) w₀
      rw [hrange] at h2
      filter_upwards [hbd, h2] with u hu hut hu0
      refine hu ((isBoundaryPoint_iff_extChartAt_apply_zero (x := w₀) ?_).2 ?_)
      · rw [← extChartAt_source (𝓡∂ n)]
        exact e.map_target hut
      · exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) (e.right_inv hut)).trans hu0

end Manifold.HalfSpace
