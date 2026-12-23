import Canon.Lemmas.JonesDichotomy.SitePolynomial
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.PathModel

/-!
# Braid words with letters written as numbers

In the path model at the loop value `δ = -z - z⁻¹` the proofs send the letters of a braid word,
written as numbers, to `1 + z e_i` and `-z² - z e_i` (`JonesRep.Generic.normLetterNat`), and a word
to the product (`JonesRep.Generic.normWordNat`).  For `z = A⁻²` these are the official values
`A + A⁻¹ e_i` and `A⁻¹ + A e_i` of the letters, divided by `A` for a generator and by `-A³` for an
inverse.
-/

namespace Published3.Links.NumberedWord

open JonesRep.Generic

variable {K : Type*} [Field K] (r n ℓ : ℕ)

/-- A letter of a braid word on `n` strands has the same normal form when it is written as a
number. -/
theorem normLetterNat_eq_normLetter (z : K) (x : Fin (n - 1) × Bool) :
    normLetterNat z r n ℓ (x.1, x.2) = normLetter z r n ℓ x := by
  rw [normLetterNat, normLetter, tlOrZero_of_lt _ r n ℓ x.1.2]

/-- **The letters.**  For `z = A⁻²` the normal form of a letter is the resolved letter, for the
scalars `A` and `A⁻¹`, divided by `A` for a generator and by `-A³` for an inverse. -/
theorem normLetterNat_eq_smul_resolveLetter (A : Kˣ) (x : Fin (n - 1) × Bool) :
    normLetterNat (((A⁻¹ : Kˣ) : K) ^ 2) r n ℓ (x.1, x.2) =
      (if x.2 then (A : K) else -(A : K) ^ 3)⁻¹ •
        resolveLetter (A : K) ((A⁻¹ : Kˣ) : K) (tl (loop A) r n ℓ) x := by
  rw [normLetterNat_eq_normLetter, PathModel.normLetter_eq_smul_resolveLetter]

/-- The matrix of a braid word is the word with all crossings resolved, for the scalars `A` and
`A⁻¹`. -/
theorem wordMatrix_eq_resolveWord (A : Kˣ) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix A r n ℓ w = resolveWord (A : K) ((A⁻¹ : Kˣ) : K) (tl (loop A) r n ℓ) w := by
  rw [wordMatrix, resolveWord, PathModel.letterMatrix_eq_resolveLetter]

/-- **The words.**  For `z = A⁻²` the normal form of a braid word is the word with all crossings
resolved, for the scalars `A` and `A⁻¹`, divided by `A` for each generator and by `-A³` for each
inverse. -/
theorem normWordNat_eq_smul_resolveWord (A : Kˣ) (w : List (Fin (n - 1) × Bool)) :
    normWordNat (((A⁻¹ : Kˣ) : K) ^ 2) r n ℓ (JonesApproximation.natWord w) =
      ((A : K) ^ (w.countP fun x => x.2) * (-(A : K) ^ 3) ^ (w.countP fun x => !x.2))⁻¹ •
        resolveWord (A : K) ((A⁻¹ : Kˣ) : K) (tl (loop A) r n ℓ) w := by
  rw [← wordMatrix_eq_resolveWord, wordMatrix_eq_smul_normWordMatrix, normWordNat_natWord,
    inv_smul_smul₀]
  simp

end Published3.Links.NumberedWord
