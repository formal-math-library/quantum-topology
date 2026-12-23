/-
The move `conj` of the induction of Hogancamp and Mellit: conjugation by a word that commutes
with the block.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMTransport
import Canon.Lemmas.Soergel.Symmetrizer.TraceCalculus

/-!
# The move `conj`: conjugation by a word that commutes with the block

The triply graded homology is a trace, so conjugating the braid by a braid that commutes with the
symmetrizer does not change it. For the complexes `F(u) ⊗ E(l, N)` of a family of symmetrizers in
the normalisation of Hogancamp and Mellit (`Soergel.KFamily.hmComplex`) this is the field `conj`
of `Soergel.KFamily.HMMoves`: for a word `g` without the crossing between the block and the
remaining strands, the complexes of `g u g⁻¹` and of `u` have the same triply graded homology
(`Soergel.KFamily.hmMoves_conj`). It is the rule of conjugation of Elias and Hogancamp
(`Soergel.KFamily.nonempty_linearEquiv_HHH_conj`); no shift appears, since a conjugation does not
change the exponent sum.
-/

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

/-- **The move `conj`.** For `l ≤ N` and a word `g` without the crossing `σ_l` between the block
and the remaining strands, the complexes `F(g u g⁻¹) ⊗ E(l, N)` and `F(u) ⊗ E(l, N)`, in the
normalisation of Hogancamp and Mellit, have the same triply graded homology. -/
theorem KFamily.hmMoves_conj (fam : KFamily k) (l N : ℕ) (hl : l ≤ N) (g u : List (ℕ × Bool))
    (hg : ∀ x ∈ g, x.1 + 1 ≠ l) :
    HHH.Sim (fam.hmComplex l N (g ++ u ++ Symmetrizer.inv g)) (fam.hmComplex l N u) := by
  refine fam.sim_hmComplex_of_linearEquiv (c := 0) ?_ fun a j b => ?_
  · rw [wordExp_word_append, wordExp_word_append, wordExp_word_inv]
    ring
  · rw [add_zero, sub_zero]
    exact fam.nonempty_linearEquiv_HHH_conj hl g u hg a j b

end Soergel
