/-
The resolution of the double point of the figure-eight knots in the skein algebra of the
twice-punctured disc, at every parameter.
-/
import Canon.Lemmas.Skein.Punctured.RelatorSign
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingData
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingEight
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingImages
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingKinkThread
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingLoopThreads

/-!
# The figure-eight knots in terms of the three round loops

In the skein algebra of the twice-punctured disc over any commutative ring, at any parameter `A`,
the classes of the figure-eight knots are `γ = A⁻¹ y + A x₁ x₂` and `γ̄ = A y + A⁻¹ x₁ x₂`: the
cases `N = 1` of formulas (19) and (20) of Lê's Proposition 6.1, with no condition on `A`.

The thickened once-punctured torus embeds in the thickened disc as a plumbing of two bands, which
carries the curves of slopes `(1, 1)`, `(0, 1)`, `(1, 0)` to `x₁`, `x₂`, `γ` and the curve of
slope `(1, 2)` to `y` with one kink, that is to `-A⁻³ y`.  So the product
`x_(1,1) x_(0,1) = A x_(1,2) + A⁻¹ x_(1,0)` of the punctured torus is carried to
`x₁ x₂ = -A⁻² y + A⁻¹ γ`.  The formula for `γ̄` is its mirror image.

## Main results

* `Skein.TwicePuncturedDisc.thread_X_curlLoop`: removing the kink of the kinked outer loop.
* `Skein.TwicePuncturedDisc.thread_X_eightLoop`: `γ = A⁻¹ y + A x₁ x₂`.
* `Skein.TwicePuncturedDisc.thread_X_eightLoopBar`: `γ̄ = A y + A⁻¹ x₁ x₂`.
-/

open Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

open Skein.Punctured Plumbing

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The class of the kinked outer loop is `-A⁻³` times the class of the outer loop. -/
theorem thread_X_curlLoop :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
        (fun _ => curlLoop) =
      -((A⁻¹ : Rˣ) : R) ^ 3 •
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
          fun _ => outerLoop := by
  rw [thread_curlLoop_eq_helix, thread_X_helix_one_one]
  simp [zpow_neg, inv_neg]

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **The figure-eight knot `γ`**: `γ = A⁻¹ y + A x₁ x₂`, at every parameter `A`. -/
theorem thread_X_eightLoop :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
        (fun _ => eightLoop) =
      ((A⁻¹ : Rˣ) : R) •
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => outerLoop) +
        (A : R) •
          (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              (fun _ => firstLoop) *
            threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              fun _ => secondLoop) := by
  have hK := slopeClass_mul_slopeClass_of_preserves R A
    (Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation Surface.puncturedTorus)
    (u := (1, 1)) (v := (0, 1)) (by norm_num)
  rw [show ((1 : ℤ), (1 : ℤ)) + (0, 1) = (1, 2) from rfl,
    show ((1 : ℤ), (1 : ℤ)) - (0, 1) = (1, 0) from rfl] at hK
  have hab := isPlumbingData.map_aeval_slopeClass_mul (R := R) (A := A) isPLoop_loopX
    isPLoop_loopY (by simp) (by simp) one_pos one_pos (m := 2) (m' := -2) (by norm_num)
    (fun s s' _ => height_loopY_lt_height_loopX (by norm_num) s s') X X
  have hc := isPlumbingData.map_aeval_slopeClass (R := R) (A := A) isPLoop_kinkPath (by simp) 0
    one_pos X
  have hd := isPlumbingData.map_aeval_slopeClass (R := R) (A := A)
    (isPLoop_slopeLoop (u := (1, 0)) isCoprime_one_left) (by simp) 0 one_pos X
  rw [thread_verticalBand_loopX A 2 one_pos, thread_verticalBand_loopY A (-2) one_pos] at hab
  rw [thread_verticalBand_kinkPath A 0 one_pos, thread_X_curlLoop] at hc
  rw [thread_verticalBand_core A 0 one_pos] at hd
  simp only [aeval_X] at hab hc hd
  rw [hK, map_add, map_smul, map_smul, hc, hd] at hab
  rw [← hab]
  simp only [smul_add, smul_smul, Units.mul_inv, one_smul]
  rw [← add_assoc, ← add_smul]
  have h0 : ((A⁻¹ : Rˣ) : R) + (A : R) * ((A : R) * -((A⁻¹ : Rˣ) : R) ^ 3) = 0 := by
    linear_combination (-((A⁻¹ : Rˣ) : R) * ((A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * A.mul_inv
  rw [h0, zero_smul, zero_add]

/-- **The figure-eight knot `γ̄`**: `γ̄ = A y + A⁻¹ x₁ x₂`, at every parameter `A`. -/
theorem thread_X_eightLoopBar :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
        (fun _ => eightLoopBar) =
      (A : R) •
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => outerLoop) +
        ((A⁻¹ : Rˣ) : R) •
          (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              (fun _ => firstLoop) *
            threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              fun _ => secondLoop) :=
  thread_eightLoopBar_of_thread_eightLoop (inv_mul_cancel A) _ _ _
    (by simpa using thread_X_eightLoop A⁻¹)

end Skein.TwicePuncturedDisc
