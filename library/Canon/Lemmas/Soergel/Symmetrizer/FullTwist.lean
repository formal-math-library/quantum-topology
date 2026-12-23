import Canon.Lemmas.Soergel.Symmetrizer.TorusInduction
import Canon.Lemmas.Soergel.Symmetrizer.Existence

/-!
# The triply graded homology of the full twist, for one word

Over a commutative ring with `0 ≠ 1`, the Rouquier complex of one word of the full twist on `n`
strands has triply graded homology of finite rank in every tridegree, and the ranks are the
coefficients of the series `f_{0ⁿ}` of Elias and Hogancamp (`Soergel.exists_word_fullTwist`).

The proof puts together the two parts of the computation: the symmetrizers exist
(`Soergel.nonempty_kFamily`), and the induction over binary sequences computes the homology of
the complexes `C_v` from any family of symmetrizers (`Soergel.KFamily.exists_word_fullTwist`).
-/

namespace Soergel

/-- **The homology of the full twist, for one word.** Over a commutative ring `k` with `0 ≠ 1`
there is a braid word of the full twist on `n` strands whose Rouquier complex, in the
normalisation of Elias and Hogancamp, has triply graded homology of finite rank in every
tridegree, the rank in the tridegree `Q^i A^j T^l` being the coefficient of that monomial in
`f_{0ⁿ}(q, a, t)` with `q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²`. -/
theorem exists_word_fullTwist (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) :
    ∃ w₀ : List (Fin (n - 1) × Bool),
      Braid.BraidGroup.mk n (FreeGroup.mk w₀) = Braid.garside n ^ 2 ∧
      ∀ i j l : ℤ, Module.Finite k (HHH (rouquierEH k n w₀) i j l) ∧
        (Module.finrank k (HHH (rouquierEH k n w₀) i j l) : ℤ) =
          EliasHogancamp.qatCoeff (EliasHogancamp.series (List.replicate n false)) i j l := by
  obtain ⟨fam⟩ := nonempty_kFamily k
  exact KFamily.exists_word_fullTwist fam n

end Soergel
