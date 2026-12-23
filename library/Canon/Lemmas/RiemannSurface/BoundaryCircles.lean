import Canon.Geometry.Manifold.RiemannSurface.Moduli

/-!
# The boundary circles of a surface with coordinatised holes

For coordinatised holes `c : BoundaryCoordinates X n` on a Riemann surface `X`, the surface
`c.surface` is `X` minus the open coordinate discs.  Its boundary circles `c.boundaryParam i`
are pairwise disjoint and injectively parametrised; they lie in the surface, off its interior,
and every point of the surface off its interior lies on one of them.
-/

noncomputable section

namespace BoundaryCoordinates

open Set Filter
open scoped Manifold Topology

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}
  (c : BoundaryCoordinates X n)

/-- The inverse of a point of the unit circle lies in the closed unit disc. -/
theorem inv_coe_mem_closedBall (ζ : Circle) : (ζ : ℂ)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_inv, Circle.norm_coe, inv_one]

/-- The point of the `i`-th boundary circle at the parameter `ζ` lies in the closed coordinate
disc of the `i`-th hole. -/
theorem boundaryParam_mem_image_closedBall (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∈ (c.coord i).symm '' Metric.closedBall 0 1 :=
  ⟨(ζ : ℂ)⁻¹, inv_coe_mem_closedBall ζ, rfl⟩

/-- Different boundary circles are disjoint, and each is injectively parametrised. -/
theorem boundaryParam_eq_iff {i j : Fin n} {ζ ξ : Circle} :
    c.boundaryParam i ζ = c.boundaryParam j ξ ↔ i = j ∧ ζ = ξ := by
  refine ⟨fun h => ?_, fun ⟨hij, hζ⟩ => by rw [hij, hζ]⟩
  have hij : i = j := by
    by_contra hij
    exact (Set.disjoint_left.1 (c.pairwise_disjoint hij)) (c.boundaryParam_mem_image_closedBall i ζ)
      (h ▸ c.boundaryParam_mem_image_closedBall j ξ)
  subst hij
  refine ⟨rfl, ?_⟩
  have hmem : ∀ η : Circle, (η : ℂ)⁻¹ ∈ (c.coord i).target := fun η =>
    c.closedBall_subset i (inv_coe_mem_closedBall η)
  have h' : (ζ : ℂ)⁻¹ = (ξ : ℂ)⁻¹ := (c.coord i).symm.injOn (hmem ζ) (hmem ξ) h
  exact Circle.ext (inv_injective h')

/-- The boundary circles lie in the surface. -/
theorem boundaryParam_mem_surface (i : Fin n) (ζ : Circle) : c.boundaryParam i ζ ∈ c.surface := by
  rintro j ⟨w, hw, h⟩
  by_cases hij : j = i
  · subst hij
    have h' : w = (ζ : ℂ)⁻¹ := (c.coord j).symm.injOn
      (c.closedBall_subset j (Metric.ball_subset_closedBall hw))
      (c.closedBall_subset j (inv_coe_mem_closedBall ζ)) h
    rw [h', Metric.mem_ball, dist_zero_right, norm_inv, Circle.norm_coe, inv_one] at hw
    exact lt_irrefl _ hw
  · exact (Set.disjoint_left.1 (c.pairwise_disjoint hij)) ⟨w, Metric.ball_subset_closedBall hw, h⟩
      (c.boundaryParam_mem_image_closedBall i ζ)

/-- The boundary circles lie off the interior of the surface: every neighbourhood of a point of a
boundary circle meets the open coordinate disc. -/
theorem boundaryParam_notMem_interior_surface (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∉ interior c.surface := by
  intro h
  have hζ : (ζ : ℂ)⁻¹ ∈ (c.coord i).target := c.closedBall_subset i (inv_coe_mem_closedBall ζ)
  have hcont : Tendsto (fun r : ℝ => (c.coord i).symm ((r : ℂ) * (ζ : ℂ)⁻¹)) (𝓝[<] 1)
      (𝓝 (c.boundaryParam i ζ)) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) * (ζ : ℂ)⁻¹) (𝓝 1) (𝓝 (ζ : ℂ)⁻¹) := by
      have h2 : Continuous fun r : ℝ => (r : ℂ) * (ζ : ℂ)⁻¹ :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using h2.tendsto 1
    exact (((c.coord i).continuousAt_symm hζ).tendsto.comp h1).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0, hr1⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 h)).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  refine hr i ⟨(r : ℂ) * (ζ : ℂ)⁻¹, ?_, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  exact hr1

/-- On a Hausdorff surface, every point of the surface off its interior lies on a boundary
circle. -/
theorem exists_eq_boundaryParam_of_notMem_interior [T2Space X] {x : X} (hx : x ∈ c.surface)
    (hx' : x ∉ interior c.surface) : ∃ i ζ, x = c.boundaryParam i ζ := by
  have hK : IsClosed (⋃ i, (c.coord i).symm '' Metric.closedBall (0 : ℂ) 1) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))).isClosed
  have hsub : (⋃ i, (c.coord i).symm '' Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ c.surface := by
    rintro y hy i ⟨w, hw, rfl⟩
    exact hy (mem_iUnion.2 ⟨i, w, Metric.ball_subset_closedBall hw, rfl⟩)
  have hxK : x ∈ ⋃ i, (c.coord i).symm '' Metric.closedBall (0 : ℂ) 1 := by
    by_contra h
    exact hx' (interior_maximal hsub hK.isOpen_compl h)
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hxK
  have hw1 : ‖w‖ = 1 := by
    refine le_antisymm (by simpa using hw) (not_lt.1 fun hlt => hx i ⟨w, ?_, rfl⟩)
    simpa using hlt
  have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw1
  refine ⟨i, ⟨w⁻¹, by simp [Submonoid.unitSphere, hw1]⟩, ?_⟩
  show (c.coord i).symm w = (c.coord i).symm (w⁻¹)⁻¹
  rw [inv_inv]
