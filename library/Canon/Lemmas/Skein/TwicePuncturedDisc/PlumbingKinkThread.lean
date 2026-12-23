/-
Threading along the image of the curve of slope `(1, 2)` of the plumbing: the kinked loop.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurlTwist
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkHoles
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkTransport
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkTurn

/-!
# The image of the curve of slope `(1, 2)` of the plumbing

The plumbing immersion `Skein.TwicePuncturedDisc.Plumbing.planeMap` sends the lift
`Skein.TwicePuncturedDisc.Plumbing.kinkPath` of the curve of slope `(1, 2)` of the punctured torus
to the kinked loop `Skein.TwicePuncturedDisc.Plumbing.kinkCurve` around the two holes of the
twice-punctured disc.  This file joins the three steps which evaluate the threading of the
Chebyshev polynomial `T_N` along the vertical band over the kinked loop, in the shape in which
the embedding of the thickened punctured torus produces it:

* the squeeze of the plane onto the cross fixes the lift
  (`Skein.TwicePuncturedDisc.Plumbing.squeeze_kinkPath`), so the band is the vertical band over
  `kinkCurve` at the heights of the immersion;
* the band is moved to the kinked outer loop `Skein.TwicePuncturedDisc.curlLoop`
  (`Skein.TwicePuncturedDisc.thread_verticalBand_eq_thread_curlLoop`): the kinked loop winds
  twice about the point `(0, 1/4)` (`Skein.TwicePuncturedDisc.Plumbing.kinkCurve_turning`), its
  small loop lies inside its big loop (`Skein.TwicePuncturedDisc.Plumbing.one_lt_of_kinkCurve_eq`)
  and both are away from the holes;
* the kink is removed at the cost of the scalar `(-1) ^ N ξ ^ (-(N² + 2 N))`
  (`Skein.TwicePuncturedDisc.thread_curlLoop`).

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.thread_verticalBand_kinkPath`: threading a polynomial along
  the band over the kinked loop is threading it along `curlLoop`.
* `Skein.TwicePuncturedDisc.Plumbing.thread_chebyshev_kinkPath`: threading `T_N` along it, at a
  root of unity, is a scalar multiple of threading `T_N` along the outer loop.
-/

open scoped Manifold ContDiff
open Real Set Polynomial

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

open Skein.Punctured

variable {R : Type*} [CommRing R]

/-- **Threading along the image of the curve of slope `(1, 2)`.**  Threading a polynomial along
the vertical band over the image of the lift `kinkPath` of the curve of slope `(1, 2)`, at the
heights of the immersion shifted by the midpoint of `level (m - r)` and `level (m + r)` and with
half the distance of these two numbers as half-height, is threading it along the kinked outer
loop. -/
theorem thread_verticalBand_kinkPath (A : Rˣ) (m : ℝ) {r : ℝ} (hr : 0 < r) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand
          (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (kinkPath s)))
          (fun s => (planeHeight ∘ squeeze (5 / 76)) (kinkPath s) +
            (level (m + r) + level (m - r)) / 2)
          ((level (m + r) - level (m - r)) / 2)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => curlLoop := by
  have e1 : (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (kinkPath s))) =
      fun s => toDisc !₂[kinkCurve s 0, kinkCurve s 1] := by
    funext s
    rw [Function.comp_apply, squeeze_kinkPath]
    rfl
  have e2 : (fun s => (planeHeight ∘ squeeze (5 / 76)) (kinkPath s) +
      (level (m + r) + level (m - r)) / 2) =
      fun s => planeHeight (kinkPath s) + (level (m + r) + level (m - r)) / 2 := by
    funext s
    rw [Function.comp_apply, squeeze_kinkPath]
  rw [e1, e2]
  have h1 := abs_lt.1 (abs_level_lt (m + r))
  have h2 := abs_lt.1 (abs_level_lt (m - r))
  refine thread_verticalBand_eq_thread_curlLoop A (ta := 1 / 4) (tb := 3 / 4)
    (contDiff_euclidean.1 contDiff_kinkCurve 0) (contDiff_euclidean.1 contDiff_kinkCurve 1)
    (contDiff_planeHeight_kinkPath.add contDiff_const)
    (fun s => by simp only [kinkCurve_add_one]) (fun s => by simp only [kinkCurve_add_one])
    (fun s => by simp only [planeHeight_kinkPath_add_one])
    (half_pos (sub_pos.2 (strictMono_level (by linarith))))
    kinkCurve_turning (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ht => kinkCurve_apply_zero_pos ht) (fun _ ht => kinkCurve_apply_zero_neg ht)
    (fun _ ht => kinkCurve_apply_zero_pos' ht) (fun _ ht => kinkCurve_apply_zero_neg' ht)
    one_lt_of_kinkCurve_eq ?_ one_lt_kinkCurve_of_le one_lt_kinkCurve_of_ge kinkCurve_sq_lt p
  rw [planeHeight_kinkPath_zero, planeHeight_kinkPath_half]
  linarith

/-- **Threading `T_N` along the image of the curve of slope `(1, 2)`.**  For `ξ ^ 4` a primitive
`N`-th root of unity, threading the Chebyshev polynomial `T_N` along the vertical band over the
image of the lift `kinkPath` is `(-1) ^ N ξ ^ (-(N² + 2 N))` times threading it along the outer
loop. -/
theorem thread_chebyshev_kinkPath {N : ℕ} (ξ : ℂˣ) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    (m : ℝ) {r : ℝ} (hr : 0 < r) :
    threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        (fun _ => verticalBand
          (fun s => toDisc ((planeMap ∘ squeeze (5 / 76)) (kinkPath s)))
          (fun s => (planeHeight ∘ squeeze (5 / 76)) (kinkPath s) +
            (level (m + r) + level (m - r)) / 2)
          ((level (m + r) - level (m - r)) / 2)) =
      ((-1) ^ N * (ξ : ℂ) ^ (-((N : ℤ) ^ 2 + 2 * N))) •
        threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
          fun _ => outerLoop :=
  (thread_verticalBand_kinkPath ξ m hr _).trans (thread_curlLoop ξ hξ)

end Skein.TwicePuncturedDisc.Plumbing
