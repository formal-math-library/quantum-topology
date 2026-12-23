/-
The field of space which a chart takes to the vertical.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.BandClass
import Canon.Lemmas.Homfly.Writhe.Chart

/-!
# The upward field of a chart

For a map `J` of space, `upField J` is the cross product of the gradients of its two horizontal
coordinates.  Where `J` preserves the orientation, `fderiv J` takes it to an upward vertical
vector.  Its determinant with two vectors is the area of their horizontal images.

## Main results

* `SkeinStructure.BandBridge.det3E_upField`: the determinant.
* `SkeinStructure.BandBridge.fderiv_upField`: the image is vertical.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein SelfLinkingOrder
open Knot (cross contDiff_cross)
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The gradient of the `i`-th coordinate of `J`. -/
def rowField (J : R3 → R3) (i : Fin 3) (p : R3) : R3 :=
  !₂[fderiv ℝ J p (EuclideanSpace.single 0 1) i, fderiv ℝ J p (EuclideanSpace.single 1 1) i,
    fderiv ℝ J p (EuclideanSpace.single 2 1) i]

/-- The cross product of the gradients of the horizontal coordinates of `J`. -/
def upField (J : R3 → R3) (p : R3) : R3 :=
  cross (rowField J 0 p) (rowField J 1 p)

/-- The horizontal area of the images of two vectors. -/
def flatArea (J : R3 → R3) (p T S : R3) : ℝ :=
  fderiv ℝ J p T 0 * fderiv ℝ J p S 1 - fderiv ℝ J p T 1 * fderiv ℝ J p S 0

/-- A coordinate of the image of a vector, through the gradient. -/
theorem fderiv_apply_coord (J : R3 → R3) (p u : R3) (i : Fin 3) :
    fderiv ℝ J p u i =
      u 0 * rowField J i p 0 + u 1 * rowField J i p 1 + u 2 * rowField J i p 2 := by
  have e : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ) +
      u 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp
  conv_lhs => rw [e]
  simp [rowField, map_add, map_smul]

/-- The determinant with the upward field is the horizontal area. -/
theorem det3E_upField (J : R3 → R3) (p T S : R3) :
    det3E T S (upField J p) = flatArea J p T S := by
  simp only [flatArea, fderiv_apply_coord]
  simp [det3E, upField, cross, Matrix.det_fin_three]
  ring

/-- The horizontal area changes with the scales of the vectors. -/
theorem flatArea_smul (J : R3 → R3) (p T S : R3) (a c : ℝ) :
    flatArea J p (a • T) (c • S) = a * c * flatArea J p T S := by
  simp only [flatArea, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The upward field is smooth. -/
theorem contDiff_upField {J : R3 → R3} (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (upField J) := by
  have hd : ∀ v : R3, ContDiff ℝ ∞ fun p => fderiv ℝ J p v := fun v =>
    (hJ.fderiv_right (by simp)).clm_apply contDiff_const
  have hr : ∀ i, ContDiff ℝ ∞ (rowField J i) := fun i => by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simpa [rowField] using contDiff_euclidean.1 (hd _) i
  exact contDiff_cross (hr 0) (hr 1)

/-- The differential takes the upward field to the vertical vector times its determinant. -/
theorem fderiv_upField (J : R3 → R3) (p : R3) :
    fderiv ℝ J p (upField J p) = (fderiv ℝ J p).det • vertical := by
  set L := fderiv ℝ J p with hL
  have hd : L.det = det3E (rowField J 0 p) (rowField J 1 p) (rowField J 2 p) := by
    change LinearMap.det (L : R3 →ₗ[ℝ] R3) = _
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    refine congrArg Matrix.det (Matrix.ext fun i k => ?_)
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases k <;> simp [rowField, hL]
  rw [hd]
  ext i
  rw [hL, fderiv_apply_coord]
  fin_cases i <;> simp [upField, cross, det3E, Matrix.det_fin_three, vertical] <;> ring

/-- At a point of a cube inverted by `J` the upward field is a positive multiple of the vertical
of the cube. -/
theorem exists_upField_eq {J φ : R3 → R3} (hJ : ∀ x, 0 < (fderiv ℝ J x).det)
    (hd : ∀ x ∈ standardBall, ∀ w, fderiv ℝ J (φ x) (fderiv ℝ φ x w) = w) {x : R3}
    (hx : x ∈ standardBall) :
    ∃ μ : ℝ, 0 < μ ∧ upField J (φ x) = μ • fderiv ℝ φ x vertical := by
  refine ⟨_, hJ (φ x), (LinearMap.equivOfDetNeZero _ (hJ (φ x)).ne').injective ?_⟩
  show fderiv ℝ J (φ x) _ = fderiv ℝ J (φ x) _
  rw [fderiv_upField, map_smul, hd x hx]

end SkeinStructure.BandBridge
