import Canon.Lemmas.Soergel.Symmetrizer.HMTransport
import Canon.Lemmas.Soergel.Symmetrizer.BlockGrowth

/-!
# Two moves of the induction of Hogancamp and Mellit: absorption and growth

For a family of symmetrizers `fam`, the complexes `fam.hmComplex l N u` are the complexes
`F(u) ⊗ E(l, N)` in the normalisation of Hogancamp and Mellit. This file proves two of the moves
between them (`Soergel.KFamily.HMMoves`):

* `Soergel.KFamily.hmMoves_absorb`: crossings of the block next to the block are absorbed;
* `Soergel.KFamily.hmMoves_grow`: the complex in which the strand `l` is wrapped once around the
  block on `l` strands, in terms of the complexes with the blocks on `l` and on `l + 1` strands.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

namespace KFamily

variable (fam : KFamily k)

/-- **Absorption.** Crossings of the strands of the block, next to the block, do not change the
complex `F(u) ⊗ E(l, N)` in the normalisation of Hogancamp and Mellit, up to homotopy
equivalence. -/
theorem htpyEquiv_hmComplex_append (l N : ℕ) (h : l ≤ N) (u g : List (ℕ × Bool))
    (hg : ∀ x ∈ g, x.1 + 1 < l) :
    HtpyEquiv (fam.hmComplex l N (u ++ g)) (fam.hmComplex l N u) := by
  have he : wordExp (word N (u ++ g)) = wordExp (word N u) + wordExp (word l g) := by
    rw [wordExp_word_append, wordExp_word_eq_sum hg,
      wordExp_word_eq_sum fun x hx => lt_of_lt_of_le (hg x hx) h]
  have h1 : HtpyEquiv ((rouquierEH k N (word N (u ++ g))).tensor (fam.block l N))
      (((rouquierEH k N (word N u)).tensor (fam.block l N)).shift (-wordExp (word l g))
        (wordExp (word l g))) :=
    (((htpyEquiv_rouquierEH_word_append N u g).tensor (HtpyEquiv.refl _)).trans
      (HtpyEquiv.assoc _ _ _)).trans
      (((HtpyEquiv.refl _).tensor (fam.htpyEquiv_rouquierEH_word_tensor_block h g hg)).trans
        (HtpyEquiv.tensorShift _ _ _ _))
  unfold hmComplex
  rw [he]
  exact (h1.shift _ _).trans (HtpyEquiv.shift_shift _ _ _ _ _ (by ring) (by ring))

/-- **Absorption.** Crossings of the strands of the block, next to the block, do not change the
triply graded homology of `F(u) ⊗ E(l, N)` in the normalisation of Hogancamp and Mellit. -/
theorem hmMoves_absorb (l N : ℕ) (h : l ≤ N) (u g : List (ℕ × Bool))
    (hg : ∀ x ∈ g, x.1 + 1 < l) :
    HHH.Sim (fam.hmComplex l N (u ++ g)) (fam.hmComplex l N u) :=
  (fam.htpyEquiv_hmComplex_append l N h u g hg).sim

/-- **Growth.** For `1 ≤ l < N` and a braid word `u`: if the triply graded homologies of
`F(u) ⊗ E(l, N)` and of `F(u) ⊗ E(l + 1, N)`, in the normalisation of Hogancamp and Mellit, are
even and free, then so is that of `F(u σ_{l-1} ⋯ σ_0 σ_0 ⋯ σ_{l-1}) ⊗ E(l, N)`, in which the
strand `l + 1` is wrapped once around the block, and its Poincaré series is `t ^ (-l)` times
that of `F(u) ⊗ E(l + 1, N)` plus `q t ^ (-l)` times that of `F(u) ⊗ E(l, N)`. -/
theorem hmMoves_grow [Nontrivial k] (l N : ℕ) (hl : 1 ≤ l) (hN : l + 1 ≤ N) (u : List (ℕ × Bool))
    (h₁ : HHH.IsEvenFree (fam.hmComplex l N u))
    (h₂ : HHH.IsEvenFree (fam.hmComplex (l + 1) N u)) :
    HHH.IsEvenFree (fam.hmComplex l N (u ++ fallingNat 0 l true ++ risingNat 0 l true)) ∧
      ∀ i j b : ℤ,
        Module.finrank k
            (HHH (fam.hmComplex l N (u ++ fallingNat 0 l true ++ risingNat 0 l true)) i j b) =
          Module.finrank k (HHH (fam.hmComplex (l + 1) N u) (i - 2 * l) j (b + 2 * l)) +
            Module.finrank k (HHH (fam.hmComplex l N u) (i - 2 * l - 2) j (b + 2 * l)) := by
  have he : wordExp (word N (u ++ fallingNat 0 l true ++ risingNat 0 l true)) =
      wordExp (word N u) + 2 * l := by
    rw [wordExp_word_append, wordExp_word_append, wordExp_word_fallingNat true (by omega),
      wordExp_word_risingNat true (by omega), if_pos rfl]
    ring
  obtain ⟨hfree, hrank⟩ := fam.isFreeOfParity_rouquierEH_word_wrap_tensor_block hl hN u
    ((fam.isEvenFree_hmComplex_iff l N u).1 h₁)
    ((fam.isEvenFree_hmComplex_iff (l + 1) N u).1 h₂)
  refine ⟨(fam.isEvenFree_hmComplex_iff l N _).2 (hfree.of_even_sub ?_), fun i j b => ?_⟩
  · rw [he]
    exact ⟨l, by ring⟩
  · have e1 : i - (wordExp (word N u) + 2 * l) - 2 = i - 2 * l - 2 - wordExp (word N u) := by
      ring
    have e2 : b + (wordExp (word N u) + 2 * l) = b + 2 * l + wordExp (word N u) := by ring
    have e3 : i - (wordExp (word N u) + 2 * l) = i - 2 * l - wordExp (word N u) := by ring
    rw [fam.finrank_HHH_hmComplex, fam.finrank_HHH_hmComplex, fam.finrank_HHH_hmComplex,
      hrank, he, e1, e2, e3, add_comm]

end KFamily

end Soergel
