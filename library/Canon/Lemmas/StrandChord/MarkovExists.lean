/-
A function of braids, invariant under the Markov moves, from an unframed weight system.
-/
import Canon.Lemmas.StrandChord.BaseChange
import Canon.Lemmas.StrandChord.Fold.RI3
import Canon.Lemmas.StrandChord.Fold.Transport
import Canon.Lemmas.StrandChord.MarkovCabling
import Canon.Lemmas.StrandChord.MarkovFunction
import Canon.Lemmas.StrandChord.ZigzagDoubling
import Canon.Lemmas.StrandChord.ZigzagGlue
import Canon.Lemmas.StrandChord.ZigzagStabilise
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# Every unframed weight system gives a Markov function

Over a commutative ring `R` that contains the rational numbers take an associator `Φ` and let
`ν` be the inverse of its zigzag.  The image of the last generator of the braid group on three
strands under the braid representation of `Φ`, times `ν` cabled on the three strands, with the
last strand glued below the middle one, is `R_11` times `ν` cabled on the two strands, and
likewise for the inverse of the generator and the inverse of `R_11`
(`BraidRep.glue_braidRep_σ_mul_pull_inverse_zigzag`,
`BraidRep.glue_braidRep_σ_inv_mul_pull_inverse_zigzag`).  Cabled to any number of strands this
is the local identity that makes the closure of the image of a braid times the cabled `ν`
invariant under stabilisation, so that every unframed weight system `W` of order `d` gives a
function of braids that is invariant under the Markov moves and whose alternating sums over
marked braid words are the values of `W` (`Braid.MarkedWord.exists_markovFunction`).
-/

namespace StrandChord

open CompletedChordAlgebra Braid BraidGroup MarkedWord ChordDiagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **Every unframed weight system gives a Markov function.**  Let `R` be a commutative ring that
contains the rational numbers.  For every unframed weight system `W` of order `d` with values in
`R` there is a function of braids, invariant under the Markov moves, whose alternating sum over
a marked braid word with one closed strand vanishes when the word has more than `d` marks and is
the value of `W` at the chord diagram of the word when it has `d` marks. -/
theorem _root_.Braid.MarkedWord.exists_markovFunction (R : Type*) [CommRing R] [Algebra ℚ R]
    (d : ℕ) (W : unframedWeightSystem R d) :
    ∃ f : (Σ n, BraidGroup n) → R, (∀ x y, MarkovEquiv x y → f x = f y) ∧
      ∀ (n k : ℕ) (w : MarkedWord n k) (x₀ : Fin n), w.IsMarked →
        (∀ x, w.perm.SameCycle x₀ x) →
        (d < k → w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0) ∧
        ∀ hd : (w.chordDiagramFrom x₀).order = d,
          w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
            W.1 ⟨w.chordDiagramFrom x₀, hd⟩ := by
  obtain ⟨Φ, h⟩ := exists_isAssociator R
  exact BraidRep.exists_markovFunction_of_glue h (component_zero_inverse_zigzag h)
    (BraidRep.glue_glueLast_braidRep_σ_mul h (BraidRep.glue_braidRep_σ_mul_pull_inverse_zigzag h))
    (BraidRep.glue_glueLast_braidRep_σ_inv_mul h
      (BraidRep.glue_braidRep_σ_inv_mul_pull_inverse_zigzag h)) d W

end StrandChord
