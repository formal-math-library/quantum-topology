/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedSplitting
import Canon.Lemmas.SkeinStructure.LoopExpansion.Normalisation
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.Associator

/-!
# Changing the framings of the integral of a diagram

The framed integral of a link with framings `w'` is obtained from a diagram of the same link with
framings `w` by joining `exp ((w' c - w c) Θ / 2)` to every circle `c`.  With coefficients in the
rational numbers this gives the value at framing zero from any diagram.

## Main results

* `SkeinStructure.LoopExpansion.framedLinkIntegral_reframe`: changing the framings.
* `SkeinStructure.LoopExpansion.mapCoeff_reframed_eq_framedLinkIntegral`: the same from a diagram,
  with rational coefficients.
-/

open scoped Manifold
open Kontsevich StrandChord GradedCompletion
open ChordDiagram (Space)

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- The change of coefficients commutes with powers of a diagram on a circle. -/
theorem mapCoeff_space_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Space R 1)
    (n : ℕ) : Space.mapCoeff f (x ^ n) = Space.mapCoeff f x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Space.mapCoeff_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, Space.mul_eq_connectedSum, Space.mapCoeff_connectedSum, ih,
      ← Space.mul_eq_connectedSum]

/-- Over the complex numbers `exp (q Θ)` is the framing series of the framed integral. -/
theorem mapCoeff_framingSeries (q : ℚ) :
    Space.Completed.mapCoeff (algebraMap ℚ ℂ) (framingSeries ℚ q) =
      framedIntegral.expTheta (q : ℂ) := by
  funext d
  refine Subtype.ext ?_
  rw [Space.Completed.mapCoeff_apply, framingSeries_apply, smul_pow, smul_smul,
    Space.mapCoeff_smul, mapCoeff_space_pow, Space.mapCoeff_of]
  change _ = ((q : ℂ) ^ d / (d.factorial : ℂ)) • Space.of ℂ ChordDiagram.theta ^ d
  congr 1
  simp only [eq_ratCast, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_pow]
  rw [div_eq_inv_mul]

variable {k : ℕ}

/-- **Changing the framings** multiplies every circle by the exponential of half the difference
times the chord. -/
theorem framedLinkIntegral_reframe (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (w w' : Fin k → ℤ) :
    (List.finRange k).foldr (fun c y => Space.Completed.connectedSum c
        (framedIntegral.expTheta ((((w' c - w c : ℤ) : ℂ)) / 2)) y)
        (framedLinkIntegral ⟨L, w⟩) =
      framedLinkIntegral ⟨L, w'⟩ := by
  change (List.finRange k).foldr _
      (finalFramedIntegral (framedLinkIntegral.morsePosition ⟨L, w⟩).1 w) =
    finalFramedIntegral (framedLinkIntegral.morsePosition ⟨L, w'⟩).1 w'
  rw [finalFramedIntegral_eq_foldr_toFramed, finalFramedIntegral_eq_foldr_toFramed,
    ← Space.Completed.foldr_connectedSum_mul]
  simp only [← framedIntegral.expTheta_add, ← add_div, ← Int.cast_add, sub_add_cancel]
  rfl

/-- **The value at other framings from a diagram, with rational coefficients.** If the diagram
presents the link with framings `w`, the normalised integral with `exp ((w' c - w c) Θ / 2)`
joined to every circle `c` becomes the framed integral of the link with framings `w'`. -/
theorem mapCoeff_reframed_eq_framedLinkIntegral {D : ParenthesizedDiagram k}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {w : Fin k → ℤ}
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hD : D.Presents ⟨L, w⟩) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) (w' : Fin k → ℤ) :
    Space.Completed.mapCoeff (algebraMap ℚ ℂ)
      ((List.finRange k).foldr (fun c y => Space.Completed.connectedSum c
          (framingSeries ℚ (((w' c - w c : ℤ) : ℚ) / 2)) y)
        (D.normalizedCombinatorialIntegral Φ)) =
      framedLinkIntegral ⟨L, w'⟩ := by
  rw [← framedLinkIntegral_reframe L w w', ← mapCoeff_normalized_eq_framedLinkIntegral hD hΦ h1 hc]
  induction List.finRange k with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldr_cons, List.foldr_cons, Space.Completed.mapCoeff_connectedSum, ih,
      mapCoeff_framingSeries]
    congr 2
    push_cast
    ring_nf

/-- **The value at framing zero from a diagram**: remove half the self-writhe on every circle. -/
theorem mapCoeff_zeroFramed_eq_framedLinkIntegral {D : ParenthesizedDiagram k}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hD : D.Presents L) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) :
    Space.Completed.mapCoeff (algebraMap ℚ ℂ)
      ((List.finRange k).foldr (fun c y => Space.Completed.connectedSum c
          (framingSeries ℚ (-(D.selfWrithe c : ℚ) / 2)) y)
        (D.normalizedCombinatorialIntegral Φ)) =
      framedLinkIntegral ⟨L.toLink, 0⟩ := by
  have h := mapCoeff_reframed_eq_framedLinkIntegral (L := L.toLink) (w := L.framing) hD hΦ h1 hc 0
  simp only [hD.1, Pi.zero_apply, zero_sub, Int.cast_neg] at h
  exact h

end SkeinStructure.LoopExpansion

end
