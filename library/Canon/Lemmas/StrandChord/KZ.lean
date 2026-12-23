/-
The Knizhnik–Zamolodchikov associator in the algebra of chord diagrams: the axioms of an associator
from the five-cycle relation and the hexagon identity of the ratio of normalised solutions.
-/
import Canon.StrandChord.Associator
import Canon.Lemmas.StrandChord.KZValues

/-!
# The Knizhnik–Zamolodchikov associator in the algebra of chord diagrams

`StrandChord.isAssociator_kzPhi_chordPart_of`: `Φ(c u₁₂, c u₂₃)` is an associator for
`c = 1 / (2 π i)`.  The axioms are proved one by one in `Canon.Lemmas.StrandChord.KZValues`.
-/

namespace StrandChord

open KZAssociator ChordAlgebra CompletedChordAlgebra

/-- The ratio `Φ(c u₁₂, c u₂₃)` of the normalised solutions at the chords scaled by
`c = 1 / (2 π i)`, the normalisation being stated as `π i c = 1 / 2`, is an associator: strong
invertibility holds because deleting a strand leaves commuting arguments, skew symmetry is the
symmetry of the ratio of normalised solutions, the pentagon relation is the five-cycle relation
and the hexagon relation is the hexagon identity of the ratio. -/
theorem isAssociator_kzPhi_chordPart_of {c : ℂ} (hc : Real.pi * Complex.I * c = 2⁻¹) :
    IsAssociator ℂ (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) := by
  refine ⟨delete_zero_kzPhi_chordPart c, delete_one_kzPhi_chordPart c,
    delete_two_kzPhi_chordPart c, ?_, ?_, pentagon_kzPhi_chordPart c, ?_⟩
  · rw [permute_swap_zero_two_kzPhi_chordPart]
    exact kzPhi_swap_mul _ _
  · rw [permute_swap_zero_two_kzPhi_chordPart]
    exact kzPhi_swap_mul _ _
  · rw [permute_finRotate_kzPhi_chordPart, permute_swap_zero_one_kzPhi_chordPart,
      rMatrix_val_eq_expS hc, rMatrix_val_eq_expS hc, rMatrix_val_eq_expS hc,
      double_one_expS_chordPart]
    exact hexagon_kzPhi_chordPart c

end StrandChord
