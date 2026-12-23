import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SecondDerivative.Cut
import Canon.Other.Proofs.Manifold.Casson.Basic

/-!
# The second derivative of the Alexander polynomial of the boundary of a handle

For a knot bounding the first handle of a marked splitting of a homology sphere the normalised
Alexander polynomial has second derivative at one twice the determinant of the twist.

## Main results

* `Canon.CassonHeegaard.secondDerivAtOne_eq_twistDet`
-/

noncomputable section

open Set
open scoped Manifold LaurentPolynomial

namespace Canon.CassonHeegaard

/-- A knot that bounds the first handle of a marked splitting has normalised Alexander polynomial
with second derivative `2 * twistDet` at one. -/
theorem secondDerivAtOne_eq_twistDet {M : OrientedHomologySphere} {K : Set M.carrier}
    {e : (Circle × Circle) × ℝ → M.carrier} {g : ℕ} {U V : Set M.carrier}
    (hT : IsThickSurface M.orientation K e) (hS : SplitsAlong U V e)
    {m : HeegaardMarking M.orientation g U V} (hA : IsAdapted m e) (hg : 0 < g)
    (h : IsSplittingPair m.leftWord m.rightWord) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomialIn M.carrier K Δ) :
    secondDerivAtOne Δ = 2 * twistDet m.leftWord m.rightWord :=
  h.secondDerivAtOne_eq hg (Associated.refl _) (associated_det_handleBlock hT hS h hA hg hΔ)
    hΔ.2.1 hΔ.2.2

end Canon.CassonHeegaard

end
