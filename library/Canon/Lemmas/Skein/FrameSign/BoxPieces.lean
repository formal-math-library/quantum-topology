/-
The values of the potential of the flat bands at the faces of the box of a crossing.
-/
import Canon.Lemmas.Skein.FrameSign.Box
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.SqrtSign

/-!
# The potential of the flat bands at the faces of the box of a crossing

A crossing of a framed link in a parallelized manifold is seen through a coordinate ball `φ`, in
which the bands of the link leave the box of the crossing through the centres of its four faces
as flat bands along the axes.  The values there of the potential of the flat bands of the ball,
`Skein.FrameSign.boxPotential`, in the directions of the axes are the values
`Skein.FrameSign.faceValue J τ φ d n` of this file: the value at the centre of the face `d` in
the direction that makes `n` quarter turns with the first axis.

## Main definitions and results

* `Skein.FrameSign.faceCentre`: the centre of a face of the box.
* `Skein.FrameSign.faceValue`: the value of the potential at the centre of a face, in a direction
  given by its number of quarter turns.
* `Skein.FrameSign.faceValue_add_four`: a full turn of the direction changes the sign of the
  value.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.FrameSign

open KauffmanSphere

/-- The centre of the face `d` of the box of a crossing: the point at distance `5 / 2` from the
origin on the half-axis of the direction `d`. -/
def faceCentre (d : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  flatEnd (axis d) (5 / 2) 0

/-- The centres of the faces of the box lie in the standard ball. -/
theorem faceCentre_mem_standardBall (d : Fin 4) : faceCentre d ∈ standardBall := by
  intro k
  fin_cases d <;> fin_cases k <;> simp [faceCentre, flatEnd, axis] <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (τ : TangentBundle J M → Fin 3 → ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M)

/-- The value of the potential of the flat bands at the centre of the face `d` of the box, in
the direction that makes `n` quarter turns with the first axis. -/
def faceValue (d : Fin 4) (n : ℤ) : ℤˣ :=
  boxPotential J τ φ (faceCentre d, (n : ℝ) * (π / 2))

variable {J τ φ} [IsManifold J ∞ M]

/-- Four more quarter turns of the direction, a full turn, change the sign of the value of the
potential at the centre of a face. -/
theorem faceValue_add_four (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
    (hder : ∀ p ∈ standardBall,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    (d : Fin 4) (n : ℤ) : faceValue J τ φ d (n + 4) = -faceValue J τ φ d n := by
  have h := boxPotential_add_two_pi hτ hφ convex_standardBall zero_mem_standardBall hder
    (faceCentre_mem_standardBall d) ((n : ℝ) * (π / 2))
  have e : (((n + 4 : ℤ) : ℝ)) * (π / 2) = (n : ℝ) * (π / 2) + 2 * π := by
    push_cast
    ring
  rw [faceValue, e, h]
  rfl

end Skein.FrameSign
