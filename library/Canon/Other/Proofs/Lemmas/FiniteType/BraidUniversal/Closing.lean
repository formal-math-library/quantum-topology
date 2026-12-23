import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Blocks
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.ClosureLoop

/-!
# The associators of a closed braid

A braid on `n` strands with the brackets to the left stands beside its `n` return strands. To cap
the braid strand at the place `k` with its return strand, the associator of the strands before
`k`, the strand `k` and its return strand regroups them; the product of these regroupings stands
above the braid and the inverse product below it.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion StrandLoop

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The braid strands at a set of places. -/
def braidBlock (A : Finset (Fin n)) : Finset (Fin (n + n)) :=
  A.map (Fin.castAddEmb n)

/-- The assignment that puts `n` bare return strands beside a braid. -/
def besideMap : Fin (n + n) → Option (Fin n) :=
  Fin.addCases some fun _ => none

/-- A series on the braid strands, seen beside the return strands. -/
def beside : gradedCompletion (degree R n) →ₐ[R] gradedCompletion (degree R (n + n)) :=
  strandMapSeries besideMap

/-- A permutation of the places, moving the braid strands and fixing the return strands. -/
def besidePerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + n)) :=
  finSumFinEquiv.permCongr (π.sumCongr (Equiv.refl _))

variable (Φ : FreeSeries R (Fin 2))

/-- The regrouping above the braid at the place `k`. -/
def capAssoc (k : Fin n) : gradedCompletion (degree R (n + n)) :=
  assoc (braidBlock (Finset.Iio k)) {braidStrand k} {returnStrand k} Φ

/-- The regrouping below the braid at the place `k`. -/
def cupAssoc (k : Fin n) : gradedCompletion (degree R (n + n)) :=
  assoc {returnStrand k} {braidStrand k} (braidBlock (Finset.Iio k)) Φ

/-- All the regroupings above a braid, the lowest place on top. -/
def topSeries : gradedCompletion (degree R (n + n)) :=
  ((List.finRange n).map (capAssoc Φ)).prod

/-- All the regroupings below a braid, the highest place on top. -/
def bottomSeries : gradedCompletion (degree R (n + n)) :=
  ((List.finRange n).reverse.map (cupAssoc Φ)).prod

end Canon.FiniteType.StrandBlocks

end
