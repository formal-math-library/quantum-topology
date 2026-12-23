/-
The Knizhnik–Zamolodchikov associator satisfies the axioms of an associator.
-/
import Canon.StrandChord.KZAssociator
import Canon.Lemmas.StrandChord.KZ

/-!
# The axioms for the Knizhnik–Zamolodchikov associator

The series of the Knizhnik–Zamolodchikov equation at normalised chords is an associator in the
algebra of chord diagrams on three strands.

## Main results

* `StrandChord.IsAssociator.kzAssociator`
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra

/-- The Knizhnik–Zamolodchikov associator is an associator: it is the ratio of the two
normalised solutions of the Knizhnik–Zamolodchikov equation at the chords `u₁₂ / (2 π i)` and
`u₂₃ / (2 π i)`. -/
theorem IsAssociator.kzAssociator : IsAssociator ℂ kzAssociator := by
  have e : StrandChord.kzAssociator =
      KZAssociator.kzPhi
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) := by
    unfold StrandChord.kzAssociator evalChords
    exact KZAssociator.map_lift_phi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) _
  rw [e]
  refine isAssociator_kzPhi_chordPart_of ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [Complex.I_ne_zero]

end StrandChord

