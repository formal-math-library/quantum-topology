/-
The boundary and the second homology modulo 2 of the interval bundle over the Klein bottle.
-/
import Canon.Lemmas.Manifold3.MappingTorus.Thickening
import Canon.Lemmas.TopManifold.ModTwoTop
import Canon.Lemmas.Topology.IBundleHomotopyEquiv

/-!
# The orientable interval bundle over the Klein bottle

The twisted thickening of the Klein bottle has the homotopy type of the Klein bottle, a closed
surface, so its second homology with coefficients `ℤ/2` has dimension one.  Its boundary consists
of the ends of the intervals.

## Main results

* `Manifold.KleinThickening.mk_mem_boundary_iff`
* `Manifold.KleinThickening.finrank_singularHomology_two_zmod_two`
-/

open AlgebraicTopology Topology
open scoped Manifold

namespace Manifold.KleinThickening

/-- The projection of the twisted thickening onto the Klein bottle is a bundle of intervals. -/
theorem isIBundle_proj : IsIBundle proj := fun b =>
  (isIBundleWithZeroSection b).imp fun _ h => h.1

/-- The boundary of the twisted thickening of the Klein bottle consists of the ends of the
intervals. -/
theorem mk_mem_boundary_iff (a : (Circle × unitInterval) × ℝ) :
    MappingTorusB.mk (MappingTorusB.twist circleInversion).toHomeomorph a ∈
      (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)).boundary KleinThickening ↔ a.1.2 = 0 ∨ a.1.2 = 1 := by
  rw [← Set.mem_preimage, IsLocalDiffeomorph.preimage_boundary (by simp)
      (MappingTorusB.isLocalDiffeomorph_mk (MappingTorusB.twist circleInversion)),
    ModelWithCorners.boundary_of_boundaryless_right, boundary_product]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, trivial⟩⟩

/-- The homology `H₂( ; ℤ/2)` of the twisted thickening of the Klein bottle has dimension `1`. -/
theorem finrank_singularHomology_two_zmod_two :
    Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of KleinThickening)) = 1 := by
  obtain ⟨h, -⟩ := isIBundle_proj.exists_homotopyEquiv
  rw [(singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of (ZMod 2) (ZMod 2)) 2 h).finrank_eq]
  let e : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) :=
    e.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) KleinSurface :=
    ChartedSpace.comp _ (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) _
  exact TopManifold.finrank_singularHomology_top_zmod_two (n := 1)

end Manifold.KleinThickening
