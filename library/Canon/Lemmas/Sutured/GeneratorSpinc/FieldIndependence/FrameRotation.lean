/-
Volumes of coordinates and of rotated triples.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.LowerSpinor

/-!
# The volume of three coordinate vectors

The volume of three vectors of `ℝ × ℂ` is multiplied by the cube of the square norm under the
rotation by a spinor; the volume of the coordinates of three vectors in a frame is the quotient of
their volume by that of the frame.

## Main definitions and results

* `EulerVect.tripleVolume`: the volume.
* `EulerVect.tripleVolume_spinorRotation`: rotations multiply it by a positive number.
* `EulerVect.fst_spinorRotation_conj`: the first row of the rotation by the conjugate spinor.
* `Sutured.tripleVolume_frameCoordinates_pos`: positive frames have coordinates of positive volume.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Module PoleDegree

noncomputable section

namespace EulerVect

/-- The volume of three vectors of `ℝ × ℂ`. -/
def tripleVolume (x y z : ℝ × ℂ) : ℝ :=
  x.1 * (conj y.2 * z.2).im - y.1 * (conj x.2 * z.2).im + z.1 * (conj x.2 * y.2).im

/-- A multiple multiplies the volume by its cube. -/
theorem tripleVolume_smul (k : ℝ) (x y z : ℝ × ℂ) :
    tripleVolume (k • x) (k • y) (k • z) = k ^ 3 * tripleVolume x y z := by
  simp [tripleVolume]
  ring

/-- A rotation by a spinor multiplies the volume by the cube of the square norm. -/
theorem tripleVolume_spinorRotation (s : ℂ × ℂ) (x y z : ℝ × ℂ) :
    tripleVolume (spinorRotation s x) (spinorRotation s y) (spinorRotation s z) =
      (Complex.normSq s.1 + Complex.normSq s.2) ^ 3 * tripleVolume x y z := by
  simp [tripleVolume, spinorRotation_apply, Complex.normSq_apply, pow_two]
  ring

/-- The first coordinate of the rotation by the conjugate is the inner product with the image of
the north. -/
theorem fst_spinorRotation_conj (s : ℂ × ℂ) (p : ℝ × ℂ) :
    (spinorRotation (conj s.1, -s.2) p).1 = (spinorRotation s (1, 0)).1 * p.1 +
      (conj (spinorRotation s (1, 0)).2 * p.2).re := by
  simp [spinorRotation_apply, Complex.normSq_apply, pow_two]
  ring

/-- The conjugate of a pair that is not zero is not zero. -/
theorem conj_neg_ne_zero {s : ℂ × ℂ} (hs : s ≠ 0) : ((conj s.1, -s.2) : ℂ × ℂ) ≠ 0 := fun h =>
  hs (Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h))

end EulerVect

namespace Sutured

open EulerVect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The volume of three vectors is the volume of their coordinates times that of the frame. -/
theorem tripleVolume_spaceCoordinates {w : Fin 3 → E3} (hw : spaceDet w ≠ 0) (u : Fin 3 → E3) :
    tripleVolume (spaceCoordinates w (u 0)) (spaceCoordinates w (u 1)) (spaceCoordinates w (u 2)) *
      spaceDet w = spaceDet u := by
  simp only [spaceCoordinates_apply, spaceCoord_apply, tripleVolume]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  field_simp
  simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, update]
  ring

/-- In a positive frame the coordinates of a positive frame have positive volume. -/
theorem tripleVolume_frameCoordinates_pos {p : M} {e u : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (he : IsPositiveFrame o p e) (hu : IsPositiveFrame o p u) :
    0 < tripleVolume (frameCoordinates e (u 0)) (frameCoordinates e (u 1))
      (frameCoordinates e (u 2)) := by
  let w : Fin 3 → E3 := e
  let x : Fin 3 → E3 := u
  have hw : 0 < o.sign spaceBasis.orientation p * spaceDet w := (isPositiveFrame_iff_det p e).1 he
  have hx : 0 < o.sign spaceBasis.orientation p * spaceDet x := (isPositiveFrame_iff_det p u).1 hu
  rw [← tripleVolume_spaceCoordinates (right_ne_zero_of_mul hw.ne') x, ← mul_assoc,
    mul_comm (o.sign _ _), mul_assoc] at hx
  exact (pos_iff_pos_of_mul_pos hx).2 hw

/-- A vector is the combination of the frame by its coordinates. -/
theorem frameCoordinates_combine {p : M} {e : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (he : IsPositiveFrame o p e) (u : TangentSpace (𝓡∂ 3) p) :
    u = (frameCoordinates e u).1 • e 0 +
      ((frameCoordinates e u).2.re • e 1 + (frameCoordinates e u).2.im • e 2) := by
  let w : Fin 3 → E3 := e
  have hw : spaceDet w ≠ 0 := right_ne_zero_of_mul ((isPositiveFrame_iff_det p e).1 he).ne'
  refine injective_frameCoordinates he ?_
  have h : ∀ j, frameCoordinates e (e j) =
      (spaceCoord w 0 (w j), ⟨spaceCoord w 1 (w j), spaceCoord w 2 (w j)⟩) :=
    fun j => spaceCoordinates_apply w (w j)
  rw [map_add, map_add, map_smul, map_smul, map_smul, h, h, h]
  simp [spaceCoord_self hw, Prod.ext_iff, Complex.ext_iff]

end Sutured
