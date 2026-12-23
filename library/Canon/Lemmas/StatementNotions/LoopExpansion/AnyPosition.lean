/-
The Kontsevich integral among open diagrams and the Alexander polynomial under isotopy.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.SkeinStructure.LoopExpansion.MorsePosition

/-!
# Invariants of a knot in any position

The integral of a framed link is read on a Morse link isotopic to it, so it takes one value on
isotopic links, and so do the series of open diagrams made from it.  The normalised Alexander
polynomial of a knot of `ℝ³`, regarded in the 3-sphere, is an isotopy invariant as well.  Hence
what is known of these for Morse knots holds for a knot in any position.

## Main results

* `Kontsevich.framedLinkIntegral_mk_congr`: isotopic links with the same framing numbers have the
  same integral.
* `Kontsevich.openIntegral_congr`, `Kontsevich.normalizedOpenIntegral_congr`,
  `Kontsevich.openLogIntegral_congr`: the series of open diagrams of isotopic knots agree.
* `Alexander.isNormalizedAlexanderPolynomial_toSphere_congr`: isotopic knots have the same
  normalised Alexander polynomials.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

/-- Isotopic links with the same framing numbers have the same integral. -/
theorem framedLinkIntegral_mk_congr {k : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : L.IsotopicB L') (w : Fin k → ℤ) :
    framedLinkIntegral ⟨L, w⟩ = framedLinkIntegral ⟨L', w⟩ := by
  obtain ⟨D, hD, hM⟩ := L'.exists_isotopic_isMorse
  have key : ∀ {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}, L₁.IsotopicB D →
      framedLinkIntegral ⟨L₁, w⟩ = finalFramedIntegral D w := fun {L₁} h₁ =>
    finalFramedIntegral_eq_of_isotopic_of_isMorse (framedLinkIntegral.morsePosition ⟨L₁, w⟩).2.2 hM
      ((framedLinkIntegral.morsePosition ⟨L₁, w⟩).2.1.symm.trans h₁) w
  rw [key (h.trans hD), key hD]

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Isotopic knots have the same integral among open diagrams. -/
theorem openIntegral_congr (h : K.IsotopicB K') : openIntegral K = openIntegral K' := by
  rw [openIntegral, openIntegral, framedLinkIntegral_mk_congr h]

/-- Isotopic knots have the same normalised integral among open diagrams. -/
theorem normalizedOpenIntegral_congr (h : K.IsotopicB K') :
    normalizedOpenIntegral K = normalizedOpenIntegral K' := by
  rw [normalizedOpenIntegral, normalizedOpenIntegral, framedLinkIntegral_mk_congr h]

/-- Isotopic knots have the same logarithm of the integral. -/
theorem openLogIntegral_congr (h : K.IsotopicB K') : openLogIntegral K = openLogIntegral K' := by
  rw [openLogIntegral, openLogIntegral, normalizedOpenIntegral_congr h]

end Kontsevich

/-- Isotopic knots of `ℝ³`, regarded in the 3-sphere, have the same normalised Alexander
polynomials. -/
theorem Alexander.isNormalizedAlexanderPolynomial_toSphere_congr
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') {A : LaurentPolynomial ℤ} :
    IsNormalizedAlexanderPolynomial K.toSphere.complement A ↔
      IsNormalizedAlexanderPolynomial K'.toSphere.complement A := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  obtain ⟨v, L, hv, hL, hLK⟩ := hw
  rw [isNormalizedAlexanderPolynomial_iff_of_isClosure (Knot.Link.IsotopicB.refl _)
      ⟨v, L, hv, hL, hLK⟩,
    isNormalizedAlexanderPolynomial_iff_of_isClosure (Knot.Link.IsotopicB.refl _)
      ⟨v, L, hv, hL, hLK.trans h⟩]

end
