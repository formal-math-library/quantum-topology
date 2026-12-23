/-
A loop below the link of the two loops of the plumbing.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Below
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Link

/-!
# A loop below the link of the two loops of the plumbing

The plumbing carries the thickened once-punctured torus into the thickened twice-punctured disc.
A third curve below two curves of the torus is carried to a loop around the right hole which lies
below the images of the other two, so that it can be moved away from them.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.map_mul_aeval_loopY`: the image of a product whose last
  factor is a polynomial in the class of slope `(0, 1)`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

open Skein.Punctured

variable {R : Type*} [CommRing R] (A : Rˣ)

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **A loop around the right hole below the two loops of the plumbing.**  In the image of a
product in the skein algebra of the once-punctured torus, a last factor which is a polynomial in the
class of slope `(0, 1)` becomes the same polynomial in the loop around the right hole. -/
theorem map_mul_aeval_loopY (P : Fin 2 → R[X]) (q : R[X]) :
    SkeinModule.map
        (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus))
        (thickenedOrientation orientation) R A
        (plumbingMap (planeMap ∘ squeeze (5 / 76)) (planeHeight ∘ squeeze (5 / 76)) level)
        (aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A (0, 1)) (P 0) *
          aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A (1, 1)) (P 1) *
          aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A (0, 1)) q) =
      SkeinModule.map
          (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus))
          (thickenedOrientation orientation) R A
          (plumbingMap (planeMap ∘ squeeze (5 / 76)) (planeHeight ∘ squeeze (5 / 76)) level)
          (aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
              R A (0, 1)) (P 0) *
            aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
              R A (1, 1)) (P 1)) *
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => q)
          fun _ => secondLoop := by
  have hc : ∀ k : Fin 2, IsPLoop (![loopY, loopX] k) (![((0 : ℤ), (1 : ℤ)), (1, 1)] k) := by
    intro k
    fin_cases k
    exacts [isPLoop_loopY, isPLoop_loopX]
  obtain ⟨hb, hP⟩ := thread_verticalBand_proj_pair
    (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) A hc
    (by intro k; fin_cases k <;> simp) (m := ![2, 1]) (r := fun _ => 1 / 4) (fun _ => by norm_num)
    (by norm_num) P
  have hlow := isPlumbingData.map_aeval_slopeClass (R := R) (A := A) isPLoop_loopY (by simp) 0
    (r := 1 / 4) (by norm_num) q
  rw [thread_verticalBand_loopY A 0 (by norm_num)] at hlow
  have key := map_thread_mul_aeval_slopeClass (R := R) (A := A) isPlumbingData.contMDiff
    isPlumbingData.injective isPlumbingData.preserves
    (Φ := fun x => toDisc ((planeMap ∘ squeeze (5 / 76)) (planeLift x)))
    (z := fun x => (planeHeight ∘ squeeze (5 / 76)) (planeLift x))
    (fun _ _ => rfl) isPlumbingData.contDiff_height isPlumbingData.deriv_height_pos
    (fun _ => by norm_num) hb isPLoop_loopY (w' := (0, 1)) (by simp) (m' := 0) (r' := 1 / 4)
    (by norm_num) (fun i => ?_) (fun i s s' h => ?_) P q
  · rw [hP, hlow] at key
    exact key
  · fin_cases i <;> norm_num
  · change (planeHeight ∘ squeeze (5 / 76)) (planeLift (proj (loopY s'))) + level (0 + 1 / 4) <
      (planeHeight ∘ squeeze (5 / 76)) (planeLift (proj (![loopY, loopX] i s))) +
        level (![2, 1] i - 1 / 4)
    rw [isPlumbingData.snd_planeLift_proj (isPLoop_loopY.2.2.2.1 _),
      isPlumbingData.snd_planeLift_proj ((hc i).2.2.2.1 _)]
    fin_cases i
    · change (planeHeight ∘ squeeze (5 / 76)) (loopY s') + level (0 + 1 / 4) <
        (planeHeight ∘ squeeze (5 / 76)) (loopY s) + level (2 - 1 / 4)
      simp only [Function.comp_apply, squeeze_loopY, planeHeight_loopY]
      linarith [strictMono_level (show (0 : ℝ) + 1 / 4 < 2 - 1 / 4 by norm_num)]
    · exact height_loopY_lt_height_loopX (by norm_num) s s'

end Skein.TwicePuncturedDisc.Plumbing
