import Canon.Lemmas.Soergel.Symmetrizer.BraidWords

/-!
# Rouquier complexes of words with letters indexed by natural numbers

A list `u : List (ℕ × Bool)` is read as a braid word on `N` strands by `Symmetrizer.word N u`,
which leaves out the letters that are not generators on `N` strands; its braid is the value of
`u` in the family `Braid.BraidGroup.σNat N` (`Soergel.Symmetrizer.mk_word`). This file collects
what the computation of the homology of the full twist uses about the Rouquier complexes of such
words:

* `Soergel.htpyEquiv_rouquierEH_word_append`: the complex of a concatenation is the tensor
  product;
* `Soergel.Symmetrizer.mk_word_inv` and `Soergel.htpyEquiv_rouquierEH_word_inv`: the inverse word
  `Symmetrizer.inv u` is a word of the inverse braid, and the complex of a word followed by its
  inverse is homotopy equivalent to the regular bimodule;
* `Soergel.htpyEquiv_rouquierEH_word_extend`: a word whose letters are generators on `n` strands,
  read on `n + 1` strands, has the complex of the word on `n` strands with a variable added;
* `Soergel.rightFreeUpToHtpy_rouquierEH`: Rouquier complexes have models free on the right.
-/

namespace Soergel

open BimoduleComplex Symmetrizer

namespace Symmetrizer

/-- The inverse word: reversed, with the signs flipped. This is `Garside.invWord`, under the name
that the statements on symmetrizers use. -/
abbrev inv (u : List (ℕ × Bool)) : List (ℕ × Bool) :=
  Garside.invWord u

/-- The braid of the inverse word is the inverse of the braid of the word. -/
theorem mk_word_inv (N : ℕ) (u : List (ℕ × Bool)) :
    Braid.BraidGroup.mk N (FreeGroup.mk (word N (inv u))) =
      (Braid.BraidGroup.mk N (FreeGroup.mk (word N u)))⁻¹ := by
  rw [mk_word, mk_word, Garside.evalWord_invWord]

/-- Reading a word whose letters are generators on `n` strands on `n + 1` strands keeps its
letters. -/
theorem word_succ (n : ℕ) (u : List (ℕ × Bool)) (hu : ∀ x ∈ u, x.1 + 1 < n) :
    word (n + 1) u = (word n u).map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨i, e⟩ := x
    have hi : i + 1 < n := hu (i, e) List.mem_cons_self
    rw [word_cons_of_lt (n + 1) i e u (by omega), word_cons_of_lt n i e u (by omega),
      ih fun x hx => hu x (List.mem_cons_of_mem _ hx)]
    rfl

end Symmetrizer

variable {k : Type} [CommRing k]

/-- The Rouquier complex of a concatenation of two words is the tensor product of the complexes
of the two words, up to homotopy equivalence. -/
theorem htpyEquiv_rouquierEH_word_append (N : ℕ) (u v : List (ℕ × Bool)) :
    HtpyEquiv (rouquierEH k N (word N (u ++ v)))
      ((rouquierEH k N (word N u)).tensor (rouquierEH k N (word N v))) := by
  rw [word_append]
  exact htpyEquiv_rouquierEH_append _ _

/-- The Rouquier complex of a word followed by its inverse is homotopy equivalent to the regular
bimodule. -/
theorem htpyEquiv_rouquierEH_word_inv (N : ℕ) (u : List (ℕ × Bool)) :
    HtpyEquiv (rouquierEH k N (word N (u ++ Symmetrizer.inv u))) (regular k N) := by
  refine rouquierEH_htpyEquiv_of_mk_eq k N _ [] ?_
  rw [word_append, ← FreeGroup.mul_mk, map_mul, mk_word_inv, mul_inv_cancel]
  exact (map_one _).symm

/-- **Adding a strand.** The Rouquier complex of a word whose letters are generators on `n`
strands, read on `n + 1` strands, is homotopy equivalent to the complex of the word on `n` strands
with a variable added. -/
theorem htpyEquiv_rouquierEH_word_extend (n : ℕ) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < n) :
    HtpyEquiv (rouquierEH k (n + 1) (word (n + 1) u)) (rouquierEH k n (word n u)).extend := by
  rw [word_succ n u hu]
  exact htpyEquiv_rouquierEH_map_extend k n (word n u)

/-- The Rouquier complex of a braid word is homotopy equivalent to a complex that is free as a
right module. -/
theorem rightFreeUpToHtpy_rouquierEH (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (rouquierEH k n w).RightFreeUpToHtpy :=
  exists_rightFree_htpyEquiv_rouquierEH w

end Soergel
