import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.Coordinates

/-!
# The entries of the letters are smooth coordinates

The entry below the diagonal of the matrix of a letter is a smooth coordinate on every chart of the
quotient stack of a closed braid, also on the zeros of the entries of other letters. So these zeros
are smooth divisors with normal crossings.

## Main results

* `WebsterWilliamson.braidStack.isSmoothCoordinate_letter`
-/

open MvPolynomial

noncomputable section

namespace WebsterWilliamson

open QuotientStack braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- The entry of a letter is a smooth coordinate on the zeros of the entries of other letters. -/
theorem braidStack.isSmoothCoordinate_letter (p : Chart (braidStack w k) F)
    (S : Finset (Fin w.length)) {a : Fin w.length} (ha : a ∉ S) :
    StatementNotions.EtaleCohomology.IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (braidStack.letter w k '' S))
        ((braidStack.letter w k a).value p.point)) := by
  have h := isSmoothCoordinate_of_isUnit_det (J := S) (e := fun _ : Fin 1 ↦ entryPlace a)
    (fun _ ↦ isWeightedHomogeneous_X k placeWeight (entryPlace a))
    (fun _ b hb h ↦ ha (injective_entryPlace h ▸ hb)) p (by simp) 0
  have h' : (homogeneousFunction (isWeightedHomogeneous_X k placeWeight (entryPlace a))).value
      p.point = (letter w k a).value p.point := aeval_X _ _
  rwa [h', show Set.Iio (0 : Fin 1) = ∅ from Set.Iio_bot, Set.image_empty, Set.union_empty] at h

end WebsterWilliamson
