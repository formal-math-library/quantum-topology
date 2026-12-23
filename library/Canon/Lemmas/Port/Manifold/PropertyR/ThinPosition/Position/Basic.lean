import Canon.Lemmas.Port.Knot.KnotCurve
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.CoreHeight
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.MorseNudge
import Canon.Lemmas.Port.Knot.Tube.SmoothSurgeryTransport
import Canon.Lemmas.Port.Manifold.Interior.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Canon.Lemmas.Port.Manifold.Surgery.FramedSurgerySublink
import Canon.Lemmas.Port.Manifold.PropertyR.MinimalSphere
import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Lemmas.Port.Manifold.PropertyR.MinimalSphere.Squeeze
import Canon.Lemmas.Port.Manifold.Recharting
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Notions.Skein.Curves
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Skein.Interval
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Lemmas.Port.Notions.Skein.SkeinModule.Map
import Canon.Lemmas.Port.Notions.Skein.Thickening
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.Port.Notions.Manifold.Surface.MappingClassGroup
import Mathlib.GroupTheory.OrderOfElement
import Canon.Lemmas.Port.Manifold.Surgery.TubeGermGluing
import Canon.Lemmas.Port.Manifold.Surgery.ExchangeCircles
import Canon.Lemmas.Port.Manifold.Surgery.ThinGluing
import Canon.Lemmas.Port.Manifold.TwoComplements
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Raise
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Straighten
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Turn
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Width
import Canon.Lemmas.Port.Manifold.Surface.Twists.Germs
import Canon.Lemmas.Port.Analysis.SmallDisplacement
import Canon.Lemmas.Port.Manifold.Circle.Classification
import Canon.Lemmas.Port.Manifold.Orientation.Family
import Canon.Lemmas.Port.Manifold.Surface.Twists.PushForward
import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Notions.Manifold.LensSpace.Orientation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The planar piece in general position for the height

A surgery sphere for a knot of generic height is in position when the height has no critical
point on the strips of the planar piece near the knot, no pole lies on the piece, and on the piece
the height is Morse with distinct critical values, other than those of the knot. Every reducing
sphere has one in position with the same marks: both tubes are squeezed, the tube is turned, the
poles are pushed off and the piece is nudged along a field that raises the height.

## Main definitions

* `Port.PropertyR.SurgerySphere.IsInPosition`

## Main results

* `Port.PropertyR.SurgerySphere.IsInPosition.not_isCriticalPoint_of_near`
* `Port.PropertyR.SurgerySphere.exists_isInPosition`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port.PropertyR.SurgerySphere

open ThinPosition
open BorromeanTubes (squeeze)

local instance : Nonempty SphereThree := ⟨toSphereThree 0⟩

variable {K : Knot}

theorem contMDiff_sphereHeight :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : SphereThree => x.1 3 :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  ContMDiff.comp (g := fun v : EuclideanSpace ℝ (Fin 4) => v 3)
    (contDiff_piLp_apply (p := 2) (i := (3 : Fin 4))).contMDiff contMDiff_coe_sphere

/-- Off the poles the height has no critical point. -/
theorem mfderiv_sphereHeight_ne_zero {x : SphereThree} (hx : x.1 3 ^ 2 ≠ 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : SphereThree => x.1 3) x ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  intro h0
  set v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1 - x.1 3 • x.1 with hv
  have hx1 : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have hmem : v ∈ (ℝ ∙ x.1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [hv, inner_sub_right, inner_smul_right, hx1, EuclideanSpace.inner_single_right]
  rw [← range_mvfderiv_subtypeVal (n := 3) x] at hmem
  obtain ⟨t, ht⟩ := hmem
  let pr : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hcomp := HasMFDerivAt.comp x (g := pr) pr.hasFDerivAt.hasMFDerivAt
    ((contMDiff_coe_sphere (n := 3) x).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hz : v 3 = 0 := by
    rw [← ht]
    exact (DFunLike.congr_fun (hcomp.mfderiv.symm.trans h0) t :)
  simp [hv] at hz
  exact hx (by linarith [sq (x.1 3)])

end Port.PropertyR.SurgerySphere
