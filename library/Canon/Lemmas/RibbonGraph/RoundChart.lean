/-
A chart of the 3-sphere on space that takes the round circle of the cube to a great circle.
-/
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.Knot.GreatCircleLinking

/-!
# A chart of the 3-sphere around a great circle

* `RibbonGraphB.roundScale`: the similarity `p ↦ 4 (p - (1/2, 1/2, 1/2))` from space to Euclidean
  3-space.
* `RibbonGraphB.roundChart`: the similarity followed by the inverse stereographic projection.  It
  is smooth and injective, it carries the standard orientation of space to the standard
  orientation of the 3-sphere (`RibbonGraphB.preserves_roundChart`), and it takes the round circle
  of the cube to the great circle on which the last two coordinates vanish
  (`RibbonGraphB.roundChart_image_range_roundStrand`).
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

open Skein (ofCoords3 ofCoords3_apply coords3_ofCoords3)

/-- The similarity `p ↦ 4 (p - (1/2, 1/2, 1/2))` from space to Euclidean 3-space: it takes the
round circle of the cube to the unit circle of the plane `z = 0`. -/
def roundScale (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords3 ((4 : ℝ) • (p - (1 / 2, 1 / 2, 1 / 2)))

theorem roundScale_roundStrand (s : ℝ) :
    roundScale (roundStrand s) = Knot.unknotCurve (2 * Real.pi * s) := by
  rw [roundScale, ofCoords3_apply, Knot.unknotCurve]
  ext i
  fin_cases i <;> simp [roundStrand]

theorem contDiff_roundScale : ContDiff ℝ ∞ roundScale :=
  ofCoords3.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (4 : ℝ))

theorem injective_roundScale : Function.Injective roundScale := by
  intro p q h
  have h1 := injective_ofCoords3 h
  have h2 := smul_right_injective (ℝ × ℝ × ℝ) (by norm_num : (4 : ℝ) ≠ 0) h1
  exact sub_left_injective h2

/-- The similarity `RibbonGraphB.roundScale` carries the standard orientation of space to the
standard orientation of Euclidean 3-space. -/
theorem preserves_roundScale :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.euclidean 3) roundScale := by
  intro x
  have hd : HasFDerivAt roundScale
      (ofCoords3.comp ((4 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) x := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (4 : ℝ) • (p - (1 / 2, 1 / 2, 1 / 2)))
        ((4 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x :=
      ((hasFDerivAt_id x).sub_const _).const_smul (4 : ℝ)
    exact ofCoords3.hasFDerivAt.comp x h1
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundScale x
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => (4 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := by
    funext i
    rw [mfderiv_eq_fderiv, hd.fderiv, Module.Basis.coe_ofEquivFun]
    show ofCoords3 ((4 : ℝ) • spaceCoord.symm _) = _
    rw [ofCoords3_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp [spaceCoord]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) (Module.Basis.ofEquivFun spaceCoord)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis rfl
    (Module.Basis.orientation_reindex _ _).symm ?_
  have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i => (4 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) = 64 := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.toMultilinearMap.map_smul_univ
      (fun _ : Fin 3 => (4 : ℝ)) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have h1 : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = 1 := Module.Basis.det_self _
    rw [AlternatingMap.coe_multilinearMap, h1] at h
    rw [h]
    simp
    norm_num
  refine lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 64) ?_
  exact hdet.symm.trans
    (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det hfun.symm)

/-- The chart of the 3-sphere on space that takes the round circle of the cube to the great
circle: the similarity `RibbonGraphB.roundScale` followed by the inverse stereographic
projection. -/
def roundChart (p : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv (roundScale p)

theorem contMDiff_roundChart : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ roundChart :=
  Knot.contMDiff_stereoInv.comp contDiff_roundScale.contMDiff

theorem injective_roundChart : Function.Injective roundChart :=
  Knot.stereoInv_injective.comp injective_roundScale

/-- The chart `RibbonGraphB.roundChart` carries the standard orientation of space to the standard
orientation of the 3-sphere. -/
theorem preserves_roundChart :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.sphereOrientation 3) roundChart := by
  intro x
  exact (Knot.preserves_stereoInv (roundScale x)).comp (preserves_roundScale x)
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    (contDiff_roundScale.contMDiff.mdifferentiableAt (by simp))

/-- The round circle of the cube goes to the great circle `t ↦ (cos t, sin t, 0, 0)`. -/
theorem roundChart_roundStrand (s : ℝ) :
    roundChart (roundStrand s) = Knot.stereoInv (Knot.unknotCurve (2 * Real.pi * s)) := by
  rw [roundChart, roundScale_roundStrand]

/-- The image of the round circle of the cube is the great circle of the 3-sphere on which the
last two coordinates vanish. -/
theorem roundChart_image_range_roundStrand :
    roundChart '' range roundStrand = Sphere3.greatCircle := by
  have hpi := Real.pi_pos
  rw [← Knot.stereoInv_image_range_unknotCurve]
  ext y
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨_, ⟨2 * Real.pi * s, rfl⟩, (roundChart_roundStrand s).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨_, ⟨t / (2 * Real.pi), rfl⟩, ?_⟩
    rw [roundChart_roundStrand]
    congr 2
    field_simp

end RibbonGraphB
