import Canon.Lemmas.Topology.CubeGauge
import Canon.Lemmas.Topology.SectionExtension.Extend
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Manifolds are locally cubes

A manifold over any model with corners of dimension `d` is locally a cube with its boundary: near a
point the range of the model is a convex body, and a convex body is homeomorphic to the cube, with
corners or without. The same then holds for the product with the unit interval.

## Main results

* `SectionExtension.isLocallyCube_boundary`: manifolds.
* `SectionExtension.IsLocallyCube.prod_unitInterval`: products with the unit interval.
-/

open Set Topology Metric Module
open scoped Manifold

namespace SectionExtension

/-- A manifold over a model with corners is locally a cube with its boundary. -/
theorem isLocallyCube_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M] :
    IsLocallyCube (finrank ℝ E) (J.boundary M) := by
  intro x
  let ψ := extChartAt J x
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := J) x)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let C : Set E := closedBall (ψ x) r ∩ range J
  have hCt : C ⊆ ψ.target := fun q hq =>
    hεt ⟨closedBall_subset_ball (half_lt_self hε) hq.1, hq.2⟩
  have hint : ∀ q ∈ ball (ψ x) r, q ∈ interior C ↔ q ∈ interior (range J) := fun q hq => by
    rw [interior_inter, mem_inter_iff, and_iff_right (ball_subset_interior_closedBall hq)]
  have hne : (interior C).Nonempty := by
    obtain ⟨q, hq, hqi⟩ := mem_closure_iff.1 (J.range_subset_closure_interior
      (extChartAt_target_subset_range x (mem_extChartAt_target (I := J) x))) (ball (ψ x) r)
      isOpen_ball (mem_ball_self hr)
    exact ⟨q, (hint q hq).2 hqi⟩
  have hCc : IsClosed C := isClosed_closedBall.inter J.isClosed_range
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_closedBall (ψ x) r).inter J.convex_range) hne
    (isBounded_closedBall.subset inter_subset_left)
  rw [hCc.closure_eq] at hcl
  obtain ⟨k, hk⟩ := Cube.exists_homeomorph_closedBall
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Fin (finrank ℝ E) → ℝ) (F := E) (by simp))
  have hkC : ∀ y, h.symm (k y) ∈ C := fun y => by
    obtain ⟨q, hq, hqy⟩ := hcl.symm.subset (k y).2
    rwa [← hqy, h.symm_apply_apply]
  let e : C(Fin (finrank ℝ E) → unitInterval, M) := ⟨fun y => ψ.symm (h.symm (k y)),
    (continuousOn_extChartAt_symm x).comp_continuous (by fun_prop) fun y => hCt (hkC y)⟩
  have hψe : ∀ y, ψ (e y) = h.symm (k y) := fun y => ψ.right_inv (hCt (hkC y))
  refine ⟨e, fun y y' hy => ?_, (chartAt H x).source ∩ ψ ⁻¹' ball (ψ x) r,
    isOpen_extChartAt_preimage x isOpen_ball, ⟨mem_chart_source H x, mem_ball_self hr⟩, ?_, ?_⟩
  · exact k.injective (Subtype.ext (h.symm.injective
      ((hψe y).symm.trans ((congrArg ψ hy).trans (hψe y')))))
  · rintro z ⟨hz, hzr⟩
    rw [← extChartAt_source J] at hz
    have hzC : ψ z ∈ C :=
      ⟨ball_subset_closedBall hzr, extChartAt_target_subset_range x (ψ.map_source hz)⟩
    refine ⟨k.symm ⟨h (ψ z), hcl.subset (mem_image_of_mem h hzC)⟩, ?_⟩
    change ψ.symm (h.symm (k (k.symm _))) = z
    rw [k.apply_symm_apply, h.symm_apply_apply, ψ.left_inv hz]
  · rintro y ⟨hy, hyr⟩
    rw [mem_preimage, hψe] at hyr
    have hfC : y ∈ Cube.boundary (Fin (finrank ℝ E)) ↔ h.symm (k y) ∈ frontier C := by
      rw [hk, ← mem_sphere_zero_iff_norm, ← hfr, ← h.preimage_symm, mem_preimage]
    rw [hfC, hCc.frontier_eq, mem_sdiff, and_iff_right (hkC y), hint _ hyr, ← J.compl_interior,
      mem_compl_iff, ← hψe]
    exact not_congr ((J.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H x)
      hy).trans ⟨fun hq => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hq,
        (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hy)⟩)

/-- The product of a manifold with the unit interval: its boundary is the part over the boundary
together with the two ends. -/
theorem IsLocallyCube.prod_unitInterval {M : Type*} [TopologicalSpace M] {d : ℕ} {A : Set M}
    (hA : IsLocallyCube d A) :
    IsLocallyCube (d + 1) {z : M × unitInterval | z.1 ∈ A ∨ z.2 = 0 ∨ z.2 = 1} := by
  rintro ⟨x, t⟩
  obtain ⟨e, he, O, hO, hxO, hOe, h⟩ := hA x
  refine ⟨⟨fun y => (e fun i => y i.succ, y 0), by fun_prop⟩, fun y y' hy => ?_, O ×ˢ univ,
    hO.prod isOpen_univ, ⟨hxO, mem_univ t⟩, ?_, ?_⟩
  · have h1 := he (congrArg Prod.fst hy)
    refine funext fun i => Fin.cases (congrArg Prod.snd hy) (fun i => congrFun h1 i) i
  · rintro ⟨z, t⟩ ⟨hz, -⟩
    obtain ⟨y, rfl⟩ := hOe hz
    exact ⟨Fin.cons t y, rfl⟩
  · rintro y ⟨hy, -⟩
    refine (or_congr_left (h _ hy)).trans ?_
    change (∃ i : Fin d, _) ∨ _ ↔ ∃ i : Fin (d + 1), _
    rw [Fin.exists_fin_succ, or_comm]
    exact Iff.rfl

end SectionExtension
