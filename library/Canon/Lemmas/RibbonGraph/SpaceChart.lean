/-
Charts of the 3-sphere and of Euclidean 3-space on `ℝ × ℝ × ℝ`, with their orientations.
-/
import Canon.RibbonGraph.SpaceOrientation
import Canon.Manifold.Orientation
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.Knot.StereographicOrientation

/-!
# Space as a chart of Euclidean 3-space and of the 3-sphere

Ribbon diagrams are drawn in `ℝ × ℝ × ℝ`, with the standard orientation
`RibbonGraphB.spaceOrientation`.  This file compares it with the standard orientations of
Euclidean 3-space and of the 3-sphere.

* `RibbonGraphB.preserves_ofCoords3`: the identification `Skein.ofCoords3` of `ℝ × ℝ × ℝ` with
  `EuclideanSpace ℝ (Fin 3)` preserves orientation.
* `RibbonGraphB.preserves_stereoInv_ofCoords3`: the inverse stereographic projection, read on
  `ℝ × ℝ × ℝ`, preserves orientation; it is smooth
  (`RibbonGraphB.contMDiff_stereoInv_ofCoords3`) and injective
  (`RibbonGraphB.injective_stereoInv_ofCoords3`), so that it is a chart of the 3-sphere defined
  on the whole of space.
-/

open scoped Manifold ContDiff
open Module Metric

noncomputable section

namespace RibbonGraphB

open Skein (ofCoords3 ofCoords3_apply)

/-- The identification of `ℝ × ℝ × ℝ` with Euclidean 3-space is injective. -/
theorem injective_ofCoords3 : Function.Injective ofCoords3 := fun p q h => by
  have := congrArg Knot.coords3 h
  simpa using this

/-- The identification of `ℝ × ℝ × ℝ` with Euclidean 3-space carries the standard orientation
of space to the standard orientation of Euclidean 3-space. -/
theorem preserves_ofCoords3 :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.euclidean 3) ofCoords3 := by
  intro x
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ofCoords3 x
      ((Basis.ofEquivFun spaceCoord) i)) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, Basis.coe_ofEquivFun]
    show ofCoords3 (spaceCoord.symm _) = _
    rw [ofCoords3_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp [spaceCoord]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) (Basis.ofEquivFun spaceCoord)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis rfl
    (Basis.orientation_reindex _ _).symm ?_
  refine lt_of_lt_of_eq one_pos ?_
  exact ((Basis.det_self (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).symm.trans
    (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det hfun.symm))

/-- The inverse stereographic projection, read on `ℝ × ℝ × ℝ`, is smooth. -/
theorem contMDiff_stereoInv_ofCoords3 :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => Knot.stereoInv (ofCoords3 p) :=
  Knot.contMDiff_stereoInv.comp ofCoords3.contMDiff

/-- The inverse stereographic projection, read on `ℝ × ℝ × ℝ`, is injective. -/
theorem injective_stereoInv_ofCoords3 :
    Function.Injective fun p : ℝ × ℝ × ℝ => Knot.stereoInv (ofCoords3 p) :=
  Knot.stereoInv_injective.comp injective_ofCoords3

/-- The inverse stereographic projection, read on `ℝ × ℝ × ℝ`, carries the standard orientation
of space to the standard orientation of the 3-sphere. -/
theorem preserves_stereoInv_ofCoords3 :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.sphereOrientation 3) fun p : ℝ × ℝ × ℝ => Knot.stereoInv (ofCoords3 p) := by
  intro x
  exact (Knot.preserves_stereoInv (ofCoords3 x)).comp (preserves_ofCoords3 x)
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))

end RibbonGraphB
