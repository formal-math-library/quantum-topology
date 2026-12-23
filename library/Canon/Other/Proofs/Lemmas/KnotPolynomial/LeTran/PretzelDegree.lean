import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.SemiAdequate
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.DegreeBound
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Existence
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.SemiAdequate
import Canon.Other.Proofs.Skein.LocalizedSkeinModule

/-!
# The recurrence polynomials of the `(-2, 3, a)` pretzel knots

A `(-2, 3, a)` pretzel knot has a semi-adequate diagram, so a finitely generated localised skein
module gives it recurrence polynomials of degree more than one in `L`.

## Main results

* `Canon.Knot.exists_recurrencePolynomial_of_isPretzel`
-/

noncomputable section

open Polynomial LaurentPolynomial

-- Needed to find the module structure over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.Knot

/-- A `(-2, 3, a)` pretzel knot with finitely generated localised skein module meets the fifth
condition of Lê and Tran. -/
theorem exists_recurrencePolynomial_of_isPretzel {K : Knot} {a : ℤ} (h : K.IsPretzel [-2, 3, a])
    (hfin : Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule) {D : LinkDiagram}
    (hD : D.Represents K.1) :
    ∃ α : (ℤ[T;T⁻¹])[X][X],
      IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
          (isUnit_T (R := ℂ) 2).unit
          (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α ∧
        1 < α.natDegree := by
  obtain ⟨D₀, hD₀, had⟩ := exists_semiAdequate_of_isPretzel h
  obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin (R := LocalizedMeridianRing)
    (M := K.LocalizedSkeinModule)
  obtain ⟨P, hP, -, hann⟩ := exists_annihilator_coloredJones hD g hg
  obtain ⟨α, hα⟩ := exists_isRecurrencePolynomial hP hann
  exact ⟨α, hα, two_le_natDegree_of_semiAdequate hD hD₀ had hα⟩

end Canon.Knot

end
