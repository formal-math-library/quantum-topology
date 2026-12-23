import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.KnotExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.LongitudeRoot
import Canon.Other.Proofs.Lemmas.Knot.Cable.Exists
import Canon.Other.Proofs.Lemmas.Knot.Tube.Lift

/-!
# Every knot has a reduced A-polynomial

A smooth knot has a Seifert-framed tube, so it has an A-polynomial, and `L - 1` divides that.
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

/-- The knot type of a smooth knot has a reduced A-polynomial. -/
theorem exists_isReducedKnotAPolynomial (K : Knot) :
    ∃ A : ℂ[X][X], IsReducedKnotAPolynomial K.1.sphereImage A := by
  obtain ⟨ψ, hψ, hS, hcore⟩ := K.exists_seifertTubeLift
  obtain ⟨B, τ, hτ, hor, hS', hcore', hB⟩ :=
    exists_isKnotAPolynomial hψ.isTube hψ.isOrientationPreservingTube hS
  obtain ⟨A, rfl⟩ := LongitudeRoot.sub_one_dvd hτ hS' hB
  exact ⟨A, τ, hτ, hor, hS', hcore'.trans hcore, hB⟩

end Canon.CharacterVariety

end
