import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Strand
import Canon.Lemmas.TorusLinkHomology.Expansion

/-!
# The base of the induction of Hogancamp and Mellit: the unlink

The complexes of the pairs `(∅, 0ⁿ)` and `(0ᵐ, ∅)` in the induction of Hogancamp and Mellit are
complexes of the empty braid word without a block, that is, polynomial rings. This file computes
their triply graded homology: it is even and free, with the ranks of the coefficients of
`((1 + a) / (1 - q)) ^ N`.

## Main results

* `Soergel.HHH.isEvenFree_regular`: the homology of the polynomial ring in `n` variables is even
  and free.
* `Soergel.KFamily.sim_hmComplex_zero_nil`: the complex of the empty word without a block
  has the homology of the polynomial ring.
* `Soergel.KFamily.isEvenFree_hmComplex_zero_nil`: its homology is even and free, with the ranks
  of the unlink.
-/

noncomputable section

namespace Soergel

open BimoduleComplex HogancampMellit

variable {k : Type} [CommRing k]

/-- The triply graded homology of the polynomial ring in `n` variables is even and free: it is
free of finite rank in every tridegree and vanishes outside homological degree zero. -/
theorem HHH.isEvenFree_regular (k : Type) [CommRing k] (n : ℕ) : HHH.IsEvenFree (regular k n) := by
  intro a j b
  by_cases hb : b = 0
  · subst hb
    have := free_polyPiece k n
    have := finite_polyPiece k n
    exact ⟨Module.Free.of_equiv (HHH.regularEquiv k n a j).symm,
      Module.Finite.equiv (HHH.regularEquiv k n a j).symm, fun h => absurd h (by decide)⟩
  · have := HHH.regular_subsingleton k n a j hb
    exact ⟨inferInstance, inferInstance, fun _ => this⟩

/-- The ranks of the triply graded homology of the polynomial ring in `n` variables are the
coefficients of the expansion of `((1 + a) / (1 - q)) ^ n`, the graded rank of the unlink of `n`
components. -/
theorem HHH.finrank_regular_eq_expansionCoeff (k : Type) [CommRing k] [Nontrivial k] (n : ℕ)
    (i j b : ℤ) :
    (Module.finrank k (HHH (regular k n) i j b) : ℚ) =
      expansionCoeff (((1 + a) / (1 - q)) ^ n) i j b := by
  rw [expansionCoeff_unknot_pow, HHH.finrank_regular_eq]
  split_ifs <;> simp

namespace KFamily

variable (fam : KFamily k)

/-- Without a block, the complex of the empty braid word in the induction of Hogancamp and Mellit
has the triply graded homology of the polynomial ring. -/
theorem sim_hmComplex_zero_nil (N : ℕ) : HHH.Sim (fam.hmComplex 0 N []) (regular k N) := by
  intro a j b
  obtain ⟨e₁⟩ := (fam.htpyEquiv_hmComplex_zero N []).sim a j b
  obtain ⟨e₂⟩ := Crossing.HHH_shift_nonempty_linearEquiv
    (rouquierEH k N (Symmetrizer.word N [])) (wordExp (Symmetrizer.word N []))
    (-wordExp (Symmetrizer.word N [])) a j b
  rw [Symmetrizer.word_nil, wordExp_nil, neg_zero, sub_zero, sub_zero] at e₂
  exact ⟨e₁.trans e₂⟩

/-- **The unlink.** Without a block, the triply graded homology of the complex of the empty braid
word on `N` strands in the induction of Hogancamp and Mellit is even and free, and its ranks are
the coefficients of the expansion of `((1 + a) / (1 - q)) ^ N`. -/
theorem isEvenFree_hmComplex_zero_nil [Nontrivial k] (N : ℕ) :
    HHH.IsEvenFree (fam.hmComplex 0 N []) ∧ ∀ i j b : ℤ,
      (Module.finrank k (HHH (fam.hmComplex 0 N []) i j b) : ℚ) =
        expansionCoeff (((1 + a) / (1 - q)) ^ N) i j b :=
  ⟨(fam.sim_hmComplex_zero_nil N).isEvenFree (HHH.isEvenFree_regular k N), fun i j b => by
    rw [(fam.sim_hmComplex_zero_nil N).finrank_eq, HHH.finrank_regular_eq_expansionCoeff]⟩

end KFamily

end Soergel
