/-
A first handlebody with given words and a second one with given slopes.
-/
import Canon.Lemmas.Walker.Assembly.Slopes
import Canon.Lemmas.Walker.Assembly.Words

/-!
# Words with given slopes

The first handlebody of a pair of families of words is kept, and the second one is replaced by the
handlebody in which a curve of given slope bounds a disc on every handle.

## Main definition

* `ComparisonTheorems.Walker.WordPair.withSlopes U s hs`: this pair of families of words.
-/

open Casson.IsCassonOrientation

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The words `U` of a first handlebody, with a second handlebody of the slopes `s`. -/
def WordPair.withSlopes (U : WordPair g) (s : Fin g → ℤ × ℤ)
    (hs : ∀ i, IsCoprime (s i).1 (s i).2) : WordPair g where
  u := U.u
  v := slopeWord s
  hu := U.hu
  hv := by
    rw [boundaryWord, ← Casson.map_commutatorWord]
    simpa using commutatorWord_slopeWord s
  su := U.su
  sv := surjective_lift_slopeWord hs

end ComparisonTheorems.Walker
