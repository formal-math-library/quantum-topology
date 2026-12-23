/-
Associator pairs of chord diagrams.
-/
import Canon.KashiwaraVergne.Ass
import Canon.Kontsevich.Combinatorial.Associator

/-!
# Associator pairs

A Drinfeld associator is a pair of a group-like element `Φ` of the algebra of chord diagrams on
three strands and a group-like element `R` of that on two strands which satisfies the pentagon
equation and two hexagon equations, where `Φ` is non-degenerate and mirror skew-symmetric. The
chords of `Φ` are horizontal if `Φ` is the value of a series in the three chords.

## Main definitions

* `RefinedNotions.IsAssociatorPair Φ R`: the pair `(Φ, R)` is a Drinfeld associator.
* `RefinedNotions.horizontalValue`: the value of a series at the three chords.
-/

open StrandChord StrandChord.CompletedChordAlgebra

noncomputable section

namespace RefinedNotions

variable {K : Type*} [Field K]

/-- The pair of `Φ` on three strands and `R` on two strands is a **Drinfeld associator**, in the
form of Bar-Natan and Dancso.  With the strands numbered `1, 2, 3, 4`, with `Φ^{ijk}` for the image
of `Φ` under `1 ↦ i`, `2 ↦ j`, `3 ↦ k` and with `Δᵢ` for the doubling of the strand `i`, the
equations are `Φ^{123} Δ₂Φ Φ^{234} = Δ₁Φ Δ₃Φ` and
`Δ₁(R^{±1}) = Φ (R^{±1})^{23} (Φ⁻¹)^{132} (R^{±1})^{13} Φ^{312}`. -/
structure IsAssociatorPair (Φ : CompletedChordAlgebra K (Fin 3))
    (R : CompletedChordAlgebra K (Fin 2)) : Prop where
  /-- The element `Φ` is group-like. -/
  isGroupLike : IsGroupLike Φ
  /-- The element `R` is group-like. -/
  isGroupLike_twist : IsGroupLike R
  /-- The pentagon equation. -/
  pentagon : addStrand K 3 Φ * double K 1 Φ * addStrand K 0 Φ = double K 0 Φ * double K 2 Φ
  /-- The positive hexagon equation. -/
  hexagon : double K 0 R = Φ * addStrand K 0 R * permute K (Equiv.swap 1 2) (Ring.inverse Φ) *
    addStrand K 1 R * permute K (finRotate 3).symm Φ
  /-- The negative hexagon equation. -/
  hexagon_inverse : double K 0 (Ring.inverse R) = Φ * addStrand K 0 (Ring.inverse R) *
    permute K (Equiv.swap 1 2) (Ring.inverse Φ) * addStrand K 1 (Ring.inverse R) *
      permute K (finRotate 3).symm Φ
  /-- Non-degeneracy: deleting a strand leaves `1`. -/
  delete_eq_one : ∀ i, delete K i Φ = 1
  /-- Mirror skew-symmetry: reversing the order of the strands gives the inverse. -/
  permute_mul : permute K (Equiv.swap 0 2) Φ * Φ = 1

/-- The value of a series in the letters `t¹²`, `t¹³`, `t²³` at the chords on three strands. The
first letter of a word becomes the first factor of a product of chords. -/
def horizontalValue : KV.Ass K (Fin 3) →ₐ[K] CompletedChordAlgebra K (Fin 3) :=
  GradedCompletion.map
    (FreeAlgebra.lift K ![ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1),
      ChordAlgebra.of K (Fin 3) (Diagram.chord 0 2), ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2)])
    (FreeAlgebra.lift_mem_of_mem_gradedPart fun i => by
      fin_cases i <;> exact ChordAlgebra.of_chord_mem_degreePart K _ _)

end RefinedNotions

end
