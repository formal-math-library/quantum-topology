/-
The class of the link of the two loops of the plumbing of two bands.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.EightResolution
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Torus

/-!
# The link of the two loops of the plumbing

In the skein algebra of the once-punctured torus the curves of the slopes `(0, 1)` and `(1, 1)`
satisfy `x_(0,1) x_(1,1) = A x_(1,0) + A⁻¹ x_(1,2)`.  The plumbing carries the left side to a link
of two loops around the two holes of the twice-punctured disc, one above the other at one of their
crossings and below it at the other, and the right side to a combination of `y` and `x₁ x₂`.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.thread_X_loopPair`: the class of the link of the two loops.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

open Skein.Punctured

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **The class of the link of the two loops of the plumbing** is `(1 - A⁻⁴) y + A² x₁ x₂`, for any
levels at which the first loop lies above the second over the crossing of the two curves in the
torus. -/
theorem thread_X_loopPair {R : Type*} [CommRing R] (A : Rˣ) {m r : Fin 2 → ℝ}
    (hr : ∀ k, 0 < r k) (hm : m 1 + r 1 < m 0 - r 0) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 2 => (X : R[X])) (fun k =>
        verticalBand (fun t => toDisc (planeMap (![loopY, loopX] k t)))
          (fun t => planeHeight (![loopY, loopX] k t) +
            (level (m k + r k) + level (m k - r k)) / 2)
          ((level (m k + r k) - level (m k - r k)) / 2)) =
      (1 - ((A⁻¹ : Rˣ) : R) ^ 4) •
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => outerLoop) +
        (A : R) ^ 2 •
          (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              (fun _ => firstLoop) *
            threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
              fun _ => secondLoop) := by
  have hK := slopeClass_mul_slopeClass_of_preserves R A
    (Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation Surface.puncturedTorus)
    (u := (0, 1)) (v := -(1, 1)) (by norm_num)
  rw [show ((0 : ℤ), (1 : ℤ)) + -(1, 1) = -(1, 0) from rfl,
    show ((0 : ℤ), (1 : ℤ)) - -(1, 1) = (1, 2) from rfl,
    slopeClass_neg _ _ _ isCoprime_one_left, slopeClass_neg _ _ _ isCoprime_one_left] at hK
  have hab := isPlumbingData.map_aeval_slopeClass_pair (R := R) (A := A) (c := ![loopY, loopX])
    (w := ![(0, 1), (1, 1)]) (by intro k; fin_cases k; exacts [isPLoop_loopY, isPLoop_loopX])
    (by intro k; fin_cases k <;> simp) hr hm fun _ => X
  have hc := isPlumbingData.map_aeval_slopeClass (R := R) (A := A) isPLoop_kinkPath (by simp) 0
    one_pos X
  have hd := isPlumbingData.map_aeval_slopeClass (R := R) (A := A)
    (isPLoop_slopeLoop (u := (1, 0)) isCoprime_one_left) (by simp) 0 one_pos X
  rw [thread_verticalBand_kinkPath A 0 one_pos, thread_X_curlLoop] at hc
  rw [thread_verticalBand_core A 0 one_pos, thread_X_eightLoop] at hd
  simp only [aeval_X] at hab hc hd
  have hsq : ∀ (k : Fin 2) (t : ℝ),
      squeeze (5 / 76) (![loopY, loopX] k t) = ![loopY, loopX] k t := by
    intro k t
    fin_cases k
    exacts [squeeze_loopY t, squeeze_loopX t]
  simp only [Function.comp_apply, hsq] at hab
  rw [← hab]
  change SkeinModule.map _ _ R A _ (slopeClass _ R A (0, 1) * slopeClass _ R A (1, 1)) = _
  rw [hK, map_add, map_smul, map_smul, hc, hd, smul_add, smul_smul, smul_smul, smul_smul, sub_smul,
    Units.mul_inv]
  module

end Skein.TwicePuncturedDisc.Plumbing
