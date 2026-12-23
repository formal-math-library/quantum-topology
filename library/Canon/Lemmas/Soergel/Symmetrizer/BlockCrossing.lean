import Canon.Lemmas.Soergel.Symmetrizer.HMInduction
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves
import Canon.Lemmas.Soergel.Symmetrizer.HMWordIdentities
import Canon.Lemmas.Soergel.Symmetrizer.Existence

/-!
# The triply graded homology of the braid `X_{m,n}`, for one word

Over a commutative ring with `0 ≠ 1`, the Rouquier complex of one word of the braid `X_{m,n}` on
`m + n` strands, the crossing of a cable of `m` strands and a cable of `n` strands, has triply
graded homology that is free of finite rank in every tridegree, and the ranks are the
coefficients of the expansion of the function `p(0ᵐ, 0ⁿ)` of Hogancamp and Mellit
(`Soergel.exists_word_blockCrossing`).

The proof puts together the parts of the computation: the symmetrizers exist
(`Soergel.nonempty_kFamily`) and have the moves of the induction (`Soergel.KFamily.hmMoves`);
the words `Garside.hmWord v w` of the pairs of binary sequences satisfy the identities between
braids that the rules use (`Soergel.Symmetrizer.hmWordIdentities`); the induction over the pairs
computes the homology of the complexes `C(v, w)` (`Soergel.KFamily.isEvenFree_hmPair`); and the
word of the pair `(0ⁿ, 0ᵐ)` is a word of `X_{m,n}`
(`Soergel.Symmetrizer.mk_word_hmWord_replicate_false`).
-/

namespace Soergel

open HogancampMellit

/-- **The homology of the braid `X_{m,n}`, for one word.** Over a commutative ring `k` with
`0 ≠ 1` there is a braid word of the braid `X_{m,n}` on `m + n` strands whose Rouquier complex,
in the normalisation of Hogancamp and Mellit, has triply graded homology that is free of finite
rank in every tridegree, the rank in the tridegree `Q^i A^j T^b` being the coefficient of that
monomial in the expansion of `p(0ᵐ, 0ⁿ)` with `q = Q²`, `a = AQ⁻²`, `t = T²Q⁻²` and
`(1 - q)⁻¹ = ∑ q^k`. -/
theorem exists_word_blockCrossing (k : Type) [CommRing k] [Nontrivial k] (m n : ℕ) :
    ∃ w₀ : List (Fin (m + n - 1) × Bool),
      Braid.BraidGroup.mk (m + n) (FreeGroup.mk w₀) = Braid.blockCrossing m n ∧
      ∀ i j b : ℤ, Module.Free k (HHH (rouquierHM k (m + n) w₀) i j b) ∧
        Module.Finite k (HHH (rouquierHM k (m + n) w₀) i j b) ∧
        (Module.finrank k (HHH (rouquierHM k (m + n) w₀) i j b) : ℚ) =
          expansionCoeff (poly (List.replicate m false) (List.replicate n false)) i j b := by
  obtain ⟨fam⟩ := nonempty_kFamily k
  exact ⟨_, Symmetrizer.mk_word_hmWord_replicate_false m n,
    KFamily.free_finite_finrank_rouquierHM_word_replicate_false fam.hmMoves
      Symmetrizer.hmWordIdentities m n⟩

end Soergel
