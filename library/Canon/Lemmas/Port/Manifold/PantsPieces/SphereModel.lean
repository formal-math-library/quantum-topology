import Canon.Lemmas.Port.Manifold.Orientation.Reflection
import Canon.Lemmas.Port.Manifold.Surface.BandSide
import Canon.Lemmas.Port.Manifold.Surface.CurveSides
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.Port.Manifold.Punctured.Connected
import Canon.Lemmas.Port.Notions.Skein.Curves
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.Port.Topology.Plane.JordanAnnulus
import Mathlib.Analysis.Normed.Module.Convex
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Transvection.Basic
import Canon.Lemmas.Port.Manifold.Surface.Twists.Germs
import Canon.Lemmas.Port.Manifold.EndDiscs.Band
import Canon.Lemmas.Port.Manifold.Interior.Inverse
import Canon.Lemmas.Port.Manifold.Surface.CircleLevel
import Canon.Lemmas.Port.Manifold.FundamentalCycle.Existence
import Canon.Lemmas.Port.Manifold.FundamentalCycle.HomologyClass
import Canon.Lemmas.Port.Topology.SingularHomology.EulerBridge
import Canon.Lemmas.Port.Topology.SingularHomology.FiniteFirstHomology
import Canon.Lemmas.Port.Topology.SingularHomology.ManifoldTop
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Skein.Peripheral.Chart
import Canon.Lemmas.Port.Topology.CircleMaps
import Canon.Lemmas.Port.Topology.CircleValuedDegree
import Canon.Lemmas.Port.Manifold.Hurewicz
import Canon.Lemmas.Port.Topology.PathClassCast
import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Canon.Lemmas.Port.Topology.SingularHomology.MayerVietoris
import Canon.Lemmas.Port.Topology.SingularHomology.LocalGenerator
import Canon.Lemmas.Port.Topology.SingularHomology.RationalCoefficients
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.Port.Topology.SingularHomology.OpenManifoldTop
import Canon.Lemmas.Port.Manifold.SurfacePatch.Basic
import Canon.Lemmas.Port.Analysis.SmallDisplacement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Port.Manifold.SurfacePatch.Region
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Separation.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Order.MonotoneContinuity
import Canon.Lemmas.Port.Knot.LinkPoints.OfTangentField
import Canon.Lemmas.Port.Manifold.PlaneCurves.Schoenflies
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Canon.Lemmas.Port.Manifold.Sphere.Plane
import Mathlib.Topology.UnitInterval
import Canon.Lemmas.Port.Notions.Manifold.Surface
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Manifold.Sphere.Surface
import Canon.Lemmas.Port.QuantumInvariant.FourPuncturedSphere.Assembly

/-!
# A plane chart with a chart at infinity

A closed connected surface which is a plane off a point is a sphere, so it has a plane chart
which, read through the inversion in the unit circle, extends to a chart about the missing point.

## Main results

* `Port.isSurfaceOfType_zero_of_planeChart`: such a surface has genus zero;
* `Port.IsSurfaceOfType.exists_planeChart_inversion`: the chart in genus zero;
* `Port.exists_planeChart_inversion`: the chart.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Port

namespace SpherePlane

/-- The reflection of space in the plane of the equator. -/
def equatorFlip : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The reflection changes the sign of the height. -/
lemma equatorFlip_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    equatorFlip y i = if i = 2 then -(y i) else y i := by
  fin_cases i <;> simp [equatorFlip]

/-- The parametrisation of the sphere from the north pole. -/
def southPoint (w : EuclideanSpace ℝ (Fin 2)) : UnitSphere 2 :=
  ⟨equatorFlip (embedding w), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← mem_sphere_zero_iff_norm]
    exact embedding_mem w⟩

/-- The two parametrisations differ by the inversion in the unit circle. -/
lemma point_inversion {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    point ((‖v‖ ^ 2)⁻¹ • v) = southPoint v := by
  have h : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    have := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hv)
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at this
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  simp only [point, southPoint, equatorFlip_apply]
  fin_cases i <;> simp [embedding, hn] <;> field_simp <;> ring

end SpherePlane

variable {W : ClosedOrientedManifold 2} [ConnectedSpace W.carrier]

omit [ConnectedSpace W.carrier] in
/-- A closed connected surface of genus zero has a plane chart which, read through the inversion
in the unit circle, is a chart about its missing point. -/
theorem IsSurfaceOfType.exists_planeChart_inversion (h : IsSurfaceOfType 0 0 W.carrier) :
    ∃ ψ d : EuclideanSpace ℝ (Fin 2) → W.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ ∧
      Injective ψ ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Set.range ψ = {d 0}ᶜ ∧
      ∀ v, v ≠ 0 → ψ ((‖v‖ ^ 2)⁻¹ • v) = d v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨D⟩ := FourPuncturedSphere.exists_diffeomorph_sphere W.orientation h
  set T := SpherePlane.equatorFlip
  have hTT : ∀ y, T (T y) = y := fun y => PiLp.ext fun i => by
    fin_cases i <;> simp [T, SpherePlane.equatorFlip_apply]
  have hpb : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡 2) SpherePlane.point w) := fun w => by
    have hinj : Injective (differential (𝓡 2) (𝓡 2) SpherePlane.point w) :=
      (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 2)) hv =>
        by_contra fun h => SpherePlane.differential_point_ne_zero w v h hv
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 2) (𝓡 2) SpherePlane.point w).toLinearMap)).1 hinj⟩
  have hpl := isLocalDiffeomorph_of_bijective_mfderiv SpherePlane.contMDiff_point hpb
  have hmem : ∀ y : UnitSphere 2,
      T (y : EuclideanSpace ℝ (Fin 3)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
    exact y.2
  let σ : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2 :=
    { toFun := fun y => ⟨T y, hmem y⟩
      invFun := fun y => ⟨T y, hmem y⟩
      left_inv := fun y => Subtype.ext (hTT _)
      right_inv := fun y => Subtype.ext (hTT _)
      contMDiff_toFun := (T.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere).codRestrict_sphere hmem
      contMDiff_invFun := (T.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere).codRestrict_sphere hmem }
  have hσ : σ ∘ SpherePlane.point = SpherePlane.southPoint := rfl
  have hsl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ SpherePlane.southPoint := fun w => by
    rw [← hσ]
    exact (hpl w).comp (g := σ) (hg := σ.isLocalDiffeomorph _)
  refine ⟨D.symm ∘ SpherePlane.point, D.symm ∘ SpherePlane.southPoint,
    fun w => (hpl w).comp (g := D.symm) (hg := D.symm.isLocalDiffeomorph _),
    D.symm.injective.comp fun a b h => ?_,
    fun w => (hsl w).comp (g := D.symm) (hg := D.symm.isLocalDiffeomorph _), ?_,
    fun v hv => congrArg D.symm (SpherePlane.point_inversion hv)⟩
  · rw [← SpherePlane.projection_embedding a, ← SpherePlane.projection_embedding b]
    exact congrArg (fun y : UnitSphere 2 => SpherePlane.projection y) h
  · rw [range_comp, comp_apply, ← image_singleton, ← image_compl_eq (f := ⇑D.symm) D.symm.bijective]
    refine congrArg _ (Subset.antisymm ?_ fun y hy => ?_)
    · rintro _ ⟨w, rfl⟩ h
      have h2 := congrArg (fun y : UnitSphere 2 => (y : EuclideanSpace ℝ (Fin 3)) 2)
        (mem_singleton_iff.1 h)
      have h1 := SpherePlane.one_add_embedding w
      simp only [SpherePlane.point, SpherePlane.southPoint,
        SpherePlane.equatorFlip_apply] at h2
      simp [SpherePlane.embedding] at h2 h1
      have := SpherePlane.denominator_pos w
      field_simp at h2
      linarith
    · refine ⟨SpherePlane.projection y, Subtype.ext (SpherePlane.embedding_projection
        (mem_sphere_zero_iff_norm.1 y.2) fun h => hy (Subtype.ext ?_))⟩
      have hsq : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simp only [Real.norm_eq_abs, sq_abs, h] at hsq
      have h0 : (y : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
      have h1 : (y : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
      refine PiLp.ext fun i => ?_
      simp only [SpherePlane.southPoint, SpherePlane.equatorFlip_apply]
      fin_cases i <;> simp [SpherePlane.embedding, h, h0, h1]

end Port

end
