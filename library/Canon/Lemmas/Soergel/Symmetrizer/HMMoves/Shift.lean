/-
The Markov move of the induction of Hogancamp and Mellit: a strand through the block joins it.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Conj
import Canon.Lemmas.Soergel.Symmetrizer.HopWords
import Canon.Lemmas.Soergel.Symmetrizer.MarkovStep

/-!
# A strand that passes through the block joins it

Let `u` be a braid word on `N` strands and `sh(u)` the word moved by one strand to the right, on
`N + 1` strands: its first strand is free. If the symmetrizer sits on the first `l ≥ 1` strands of
`u`, and on the first `l + 1` strands of `sh(u)`, then the Poincaré series of the homology of
`F(sh(u)) ⊗ E(l + 1, N + 1)` is `t ^ l + a` times that of `F(u) ⊗ E(l, N)`
(`Soergel.KFamily.hmMoves_shift`). This is the move `shift` of `Soergel.KFamily.HMMoves`, the
form of Lemma 3.6 of Hogancamp and Mellit for the arrangement with the symmetrizer on the first
strands.

The word `sh(u)` is the conjugate of `c u c⁻¹`, `c = σ_l ⋯ σ_{N-1}`, by the word
`σ_0 ⋯ σ_{l-1}` on the strands of the larger symmetrizer; conjugation does not change the
homology (`Soergel.KFamily.hmMoves_conj`), and for `c u c⁻¹` the statement is the Markov step at
the last strand of the symmetrizer (`Soergel.KFamily.isFreeOfParity_markov`), in the
normalisation of Elias and Hogancamp and for the parity of the exponent sum of `u`.
-/

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

namespace KFamily

/-- **The move `shift`.** If the homology of `F(u) ⊗ E(l, N)` is even and free, for `1 ≤ l ≤ N`
and a word `u` on `N` strands, then so is that of `F(sh(u)) ⊗ E(l + 1, N + 1)`, and its rank in
tridegree `(i, j, b)` is the sum of the ranks of the former in the tridegrees
`(i + 2l, j, b - 2l)` and `(i + 2, j - 1, b)`. -/
theorem hmMoves_shift [Nontrivial k] (fam : KFamily k) (l N : ℕ) (hl : 1 ≤ l) (hN : l ≤ N)
    (u : List (ℕ × Bool)) (hu : ∀ x ∈ u, x.1 + 1 < N)
    (h : HHH.IsEvenFree (fam.hmComplex l N u)) :
    HHH.IsEvenFree (fam.hmComplex (l + 1) (N + 1) (Garside.shiftWord 1 u)) ∧
      ∀ i j b : ℤ,
        Module.finrank k (HHH (fam.hmComplex (l + 1) (N + 1) (Garside.shiftWord 1 u)) i j b) =
          Module.finrank k (HHH (fam.hmComplex l N u) (i + 2 * l) j (b - 2 * l)) +
            Module.finrank k (HHH (fam.hmComplex l N u) (i + 2) (j - 1) b) := by
  -- the exponent sum of `c u c⁻¹`
  have hexp : wordExp (word (N + 1)
      (risingNat l (N - l) true ++ u ++ fallingNat l (N - l) false)) = wordExp (word N u) := by
    rw [wordExp_word_append, wordExp_word_append, wordExp_word_risingNat true (by omega),
      wordExp_word_fallingNat false (by omega), wordExp_word_succ hu]
    simp
  -- the Markov step for `c u c⁻¹`
  obtain ⟨h2, h3⟩ := fam.isFreeOfParity_markov hl hN u hu _
    ((fam.isEvenFree_hmComplex_iff l N u).1 h)
  have h4 : HHH.IsEvenFree (fam.hmComplex (l + 1) (N + 1)
      (risingNat l (N - l) true ++ u ++ fallingNat l (N - l) false)) :=
    (fam.isEvenFree_hmComplex_iff _ _ _).2 (by rw [hexp]; exact h2)
  -- `sh(u)` is conjugate to `c u c⁻¹` inside the block
  have s : HHH.Sim (fam.hmComplex (l + 1) (N + 1) (Garside.shiftWord 1 u))
      (fam.hmComplex (l + 1) (N + 1)
        (risingNat l (N - l) true ++ u ++ fallingNat l (N - l) false)) :=
    (fam.sim_hmComplex_of_mk_eq _ _ (mk_word_shiftWord_one_split hN hu)).trans
      (fam.hmMoves_conj (l + 1) (N + 1) (by omega) (risingNat 0 l true) _ fun x hx => by
        simp only [risingNat, List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        simp only
        omega)
  refine ⟨s.isEvenFree h4, fun i j b => ?_⟩
  rw [s.finrank_eq, fam.finrank_HHH_hmComplex, hexp, h3, fam.finrank_HHH_hmComplex,
    fam.finrank_HHH_hmComplex,
    show i - wordExp (word N u) + 2 * (l : ℤ) = i + 2 * l - wordExp (word N u) by ring,
    show b + wordExp (word N u) - 2 * (l : ℤ) = b - 2 * l + wordExp (word N u) by ring,
    show i - wordExp (word N u) + 2 = i + 2 - wordExp (word N u) by ring]

end KFamily

end Soergel
