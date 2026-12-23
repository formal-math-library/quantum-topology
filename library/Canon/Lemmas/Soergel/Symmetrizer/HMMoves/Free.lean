/-
The move `free` of the induction of Hogancamp and Mellit: the second Markov move at the last
strand.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMTransport
import Canon.Lemmas.Soergel.Symmetrizer.WordMarkov

/-!
# The move `free`: a positive Markov move at the last strand

In the normalisation of Hogancamp and Mellit a positive second Markov move does not change the
triply graded homology. For the complexes `F(u) ⊗ E(l, N)` of a family of symmetrizers
(`Soergel.KFamily.hmComplex`) this is the field `free` of `Soergel.KFamily.HMMoves`: for words
`a`, `b` on `N` strands and a block on `l ≤ N` strands, the complex of `a σ_{N-1} b` on `N + 1`
strands has the homology of the complex of `a b` on `N` strands
(`Soergel.KFamily.hmMoves_free`). It is the second Markov move for words relative to a block
(`Soergel.KFamily.nonempty_linearEquiv_HHH_word_markov_pos`), whose shift of the tridegree is the
change of the exponent sum.
-/

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

/-- **The move `free`.** For words `a`, `b` on `N ≥ 1` strands and `l ≤ N`, the complex
`F(a σ_{N-1} b) ⊗ E(l, N + 1)` and the complex `F(a b) ⊗ E(l, N)`, in the normalisation of
Hogancamp and Mellit, have the same triply graded homology: the new last strand, which crosses
the last old strand once, positively, is removed. -/
theorem KFamily.hmMoves_free (fam : KFamily k) (l N : ℕ) (hl : l ≤ N) (hN : 1 ≤ N)
    (a b : List (ℕ × Bool)) (ha : ∀ x ∈ a, x.1 + 1 < N) (hb : ∀ x ∈ b, x.1 + 1 < N) :
    HHH.Sim (fam.hmComplex l (N + 1) (a ++ [(N - 1, true)] ++ b))
      (fam.hmComplex l N (a ++ b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, List.append_assoc, List.singleton_append]
  refine fam.sim_hmComplex_of_linearEquiv (c := 1) ?_ fun i j q =>
    fam.nonempty_linearEquiv_HHH_word_markov_pos hl a b ha hb i j q
  have h1 : wordExp (word (m + 1 + 1) ((m, true) :: b)) = 1 + wordExp (word (m + 1) b) := by
    rw [word_cons_of_lt (m + 1 + 1) m true b (by omega), wordExp_cons_true,
      wordExp_word_succ hb]
  rw [wordExp_word_append, wordExp_word_append, wordExp_word_succ ha, h1]
  ring

end Soergel
