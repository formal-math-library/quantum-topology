/-
A pointed curve with another complex structure in which its coordinates stay holomorphic.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Changing the complex structure away from the points

A chart of the surface which is holomorphic for a complex structure is a coordinate of it, so a
pointed curve may be given any complex structure in which its coordinates are holomorphic near
the points, with any charts that agree with the coordinates near the points.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.mem_maximalAtlas_of_isHolomorphicOn`.
* `FarTopology.ConformalBlocks.PointedCurve.exists_recoordinate`: the new curve.
-/

noncomputable section

open BordismB CFT Set
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- **A holomorphic chart is a coordinate.** -/
theorem ComplexStructure.mem_maximalAtlas_of_isHolomorphicOn
    {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    {e : OpenPartialHomeomorph C.Curve ℂ} (he : C.IsHolomorphicOn e e.source) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve := by
  have h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := fun y hy =>
    (he y hy).mdifferentiableWithinAt
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_source h)
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_target
      (StableMappingClass.Moduli.mdifferentiableOn_symm_of_holomorphic h))

namespace PointedCurve

/-- **A pointed curve with another complex structure and other charts**: the same points, with
holomorphic charts which agree with the coordinates near the points. -/
theorem exists_recoordinate {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    (C : ComplexStructure S.surface)
    (e : PointIndex S m → OpenPartialHomeomorph S.surface.carrier ℂ)
    (hmem : ∀ i, c.point i ∈ (e i).source) (heq : ∀ i, e i =ᶠ[𝓝 (c.point i)] c.coord i)
    (hhol : ∀ i, C.IsHolomorphicOn (e i) (e i).source) :
    ∃ c' : PointedCurve S m, c'.complexStructure = C ∧ (∀ i, c'.point i = c.point i) ∧
      (∀ i, c'.coord i = e i) ∧ (∀ i, c'.coordDomain i = (e i).source) ∧
        ∀ i, (c'.insertion.coord i).target = (e i).target := by
  let P : InsertionData C.Curve (PointIndex S m) :=
    ⟨((c.insertion.1.1 : PointIndex S m ↪ S.surface.carrier), e), fun i =>
      ⟨C.mem_maximalAtlas_of_isHolomorphicOn (e := e i) fun y hy => hhol i y hy, hmem i,
        (heq i).eq_of_nhds.trans (c.insertion.2 i).2.2⟩⟩
  refine ⟨{ complexStructure := C
            insertion := P
            point_inl := c.point_inl
            exists_point_mem := c.exists_point_mem
            coord_ray := fun p v hv hr => ?_ }, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩
  have h := heq (Sum.inl p)
  rw [show c.point (Sum.inl p) = p from c.point_inl p] at h
  change (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (e (Sum.inl p)) p v : ℂ).im = 0 ∧
    0 < (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (e (Sum.inl p)) p v : ℂ).re
  rw [h.mfderiv_eq]
  exact c.coord_ray p v hv hr

end PointedCurve

end FarTopology.ConformalBlocks

end
