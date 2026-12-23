import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dilations as ambient isotopies

Scaling by a positive number is joined to the identity by scalings, so a link and any dilate of
it have ambient isotopic images in the sphere.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The isotopy of `ℝ³` by the dilations of factor `exp (t * a)`. -/
def dilationIsotopy (a : ℝ) : AmbientIsotopy where
  toFun t x := Real.exp (t * a) • x
  invFun t x := Real.exp (-(t * a)) • x
  smooth := ((Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const))).smul contDiff_snd
  smooth_inv :=
    ((Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const).neg)).smul contDiff_snd
  left_inv t x := by simp [smul_smul, ← Real.exp_add]
  right_inv t x := by simp [smul_smul, ← Real.exp_add]
  map_zero x := by simp

/-- A set in `ℝ³` and its dilate by a positive factor have ambient isotopic images in the
sphere. -/
theorem areAmbientIsotopic_image_toSphereThree_smul {c : ℝ} (hc : 0 < c)
    (A : Set (EuclideanSpace ℝ (Fin 3))) :
    AreAmbientIsotopic (toSphereThree '' A) (toSphereThree '' ((fun x => c • x) '' A)) := by
  refine ⟨(dilationIsotopy (Real.log c)).sphereHomeomorph,
    AmbientIsotopy.areIsotopic_sphereHomeomorph _, ?_⟩
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun x _ => ?_
  simp [AmbientIsotopy.sphereHomeomorph_toSphereThree, dilationIsotopy, Real.exp_log hc]

end Canon
