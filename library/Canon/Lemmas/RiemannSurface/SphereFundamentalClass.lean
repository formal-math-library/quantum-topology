/-
The fundamental class of the Riemann sphere.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros
import Canon.Lemmas.RiemannSurface.FundamentalClass
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.SingularHomology.TorusWinding
import Canon.Lemmas.SkeinCount.DiscTurn

/-!
# The fundamental class of the Riemann sphere

The fundamental class of the Riemann sphere is the class that is near the origin the class of the
plane.

## Main results

* `RiemannSurface.fundamentalClass_onePoint`: the fundamental class of the sphere.
-/

open AlgebraicTopology CategoryTheory EmbeddedContact Function Manifold Module Set SkeinCount
open Canon.Models.RiemannSphereOnePoint JHolomorphic SkeinsOnBranes
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace AlgebraicTopology

/-- The circle that runs once round the origin. -/
theorem powerCircle_one : powerCircle 1 = puncturedCircle :=
  ContinuousMap.ext fun z => congrArg puncturedCircle (zpow_one z)

/-- The class of the plane is that of the unit disc. -/
theorem discClass_eq_planeClass : discClass ({0}ᶜ : Set ℂ) (fun z => z) = planeClass := by
  refine existsUnique_planeClass.unique ?_ boundary_planeClass
  obtain ⟨w, hw⟩ := exists_winding
  have h1 : turn direction (circleClass puncturedCircle) = 2 * Real.pi := by
    rw [circleClass, turn_cycleClass direction _ (Circle.isCycle_comp_loopSimplex ℤ _)]
    refine (turnChain_simplexChain direction _).trans ?_
    rw [TopCat.sweptAngle_eq _ ⟨fun x => 2 * Real.pi * (stdSimplexHomeomorphUnitInterval x : ℝ),
      by fun_prop⟩ fun x => ?_]
    · simp
    · refine (direction_eq one_pos ?_).symm
      rw [Complex.ofReal_one, one_mul]
      exact Circle.coe_exp _
  set x := (relativeHomology.boundary ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom
    (discClass ({0}ᶜ : Set ℂ) fun z => z) with hx
  have h2 : x = w x • circleClass puncturedCircle := w.injective (by
    rw [map_zsmul, ← powerCircle_one, hw, smul_eq_mul, mul_one])
  have h3 := turn_boundary_discClass_id
  rw [← hx, h2, map_zsmul, h1, zsmul_eq_mul, mul_eq_right₀ Real.two_pi_pos.ne'] at h3
  rw [h2, Int.cast_eq_one.1 h3, one_smul]

end AlgebraicTopology

namespace RiemannSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]

/-- The fundamental class relative to a subset is that of any fundamental cycle. -/
theorem toRelative_fundamentalClass {z : singularChain Y 2}
    (hz : IsFundamentalCycle (complexOrientation Y) z) (B : Set Y) :
    (ZeroSetChart.toRelative ℤ B 2).hom (fundamentalClass Y) = relChainClass B 2 z := by
  have h := isCycle_singularChainLinearEquivFinsupp_symm z hz.boundary_eq_zero
  rw [fundamentalClass_eq hz]
  refine (congrArg (relativeHomology.fromAbsolute ℤ univ B (subset_univ B) 2).hom
    (homologyMap_cycleClass ℤ _ 2 _ h)).trans ?_
  exact relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ 2 _ (isCycle_map ℤ _ 2 _ h)

/-- **The fundamental class of the sphere.** -/
theorem fundamentalClass_onePoint : fundamentalClass (OnePoint ℂ) = lineClass := by
  refine existsUnique_lineClass.unique ?_ toRelative_lineClass
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace (complexOrientation (OnePoint ℂ))
    Complex.finrank_real_complex
  rw [toRelative_fundamentalClass hz, ← discClass_eq_planeClass, discClass_eq,
    map_relChainClass planeToLine mapsTo_planeToLine (n := 2) singularChainBoundary_discSimplex]
  refine relChainClass_eq_of_homologousRel (n := 2) ?_ ?_
  · rw [hz.boundary_eq_zero]
    exact Submodule.zero_mem _
  · have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) planeToLine :=
      fun _ => mdifferentiableAt_atlas_symm chartZero_mem_atlas (mem_univ _)
    have h0 : complexOrientation ℂ = planeOrientation :=
      Manifold.Orientation.ext fun x => complexOrientation_toFun x
    obtain ⟨h1, h2⟩ := preservesAt_complexOrientation isOpen_univ hd.mdifferentiableOn
      OnePoint.coe_injective.injOn (mem_univ 0)
    exact IsLocalCycleAt.homologousRel Complex.finrank_real_complex
      BoundarylessManifold.isInteriorPoint (hz.2.2 _ BoundarylessManifold.isInteriorPoint)
      (IsLocalCycleAt.push Complex.finrank_real_complex planeToLine
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint h1 h2
        (fun _ h => OnePoint.coe_injective h) (h0 ▸ isLocalCycleAt_discSimplex))

end RiemannSurface
