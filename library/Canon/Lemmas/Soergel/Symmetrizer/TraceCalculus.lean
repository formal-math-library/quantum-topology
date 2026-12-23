import Canon.Lemmas.Soergel.Symmetrizer.BlockCalculus
import Canon.Lemmas.Soergel.Symmetrizer.GrowthRule
import Canon.Lemmas.Soergel.Symmetrizer.Words

/-!
# Conjugation in the trace, for a block of a family of symmetrizers

The computation of the triply graded homology of the full twist by Elias and Hogancamp moves
braids around the complexes `E(l, N)`, the normalised symmetrizer on the first `l` of `N` strands.
The triply graded homology is a trace: it does not change when a complex is moved from the left
end of a tensor product to the right end. So, for a braid `c` whose Rouquier complex commutes with
a complex `E`, the homology of `F(c β c⁻¹) ⊗ E` is that of `F(β) ⊗ E`. Every Artin generator
other than the crossing between the block and the remaining strands commutes with `E(l, N)`: the
crossings of the block are absorbed on both sides, and the crossings of the remaining strands pass
through the added variables. This file puts the two together, for braid words with letters
indexed by natural numbers.

## Main results

* `Garside.evalWord_mem`: the value of a word in a family of elements of a subgroup lies
  in the subgroup.
* `Soergel.HHH.nonempty_linearEquiv_rouquierEH_word_conj`: conjugation by a word whose generators
  commute with a complex does not change the triply graded homology.
* `Soergel.KFamily.σNat_mem_commutingBraids_block_of_ne`: the generators that commute with a
  block.
* `Soergel.KFamily.nonempty_linearEquiv_HHH_conj`: the rule of conjugation of Elias and Hogancamp
  for the blocks of a family of symmetrizers.
-/

namespace Garside

/-- The value of a word in a family lies in every subgroup that contains the members of the
family at the indices of the letters of the word. -/
theorem evalWord_mem {G : Type*} [Group G] (S : Subgroup G) (s : ℕ → G)
    (w : List (ℕ × Bool)) (h : ∀ x ∈ w, s x.1 ∈ S) : evalWord s w ∈ S := by
  induction w with
  | nil => exact one_mem S
  | cons x w ih =>
    rw [evalWord_cons]
    refine mul_mem ?_ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨i, e⟩ := x
    have hi : s i ∈ S := h (i, e) List.mem_cons_self
    cases e
    · exact inv_mem hi
    · exact hi

end Garside

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

/-- **Conjugation by a word that commutes with the complex.** Let `E` be a complex over `N`
variables with a model free on the right, and `g` a braid word such that the Rouquier complex of
each of its generators commutes with `E` up to homotopy equivalence. Then the triply graded
homology of `F(g u g⁻¹) ⊗ E` is that of `F(u) ⊗ E`, for every braid word `u`. -/
theorem HHH.nonempty_linearEquiv_rouquierEH_word_conj {N : ℕ} {E : BimoduleComplex k N}
    (hE : E.RightFreeUpToHtpy) (g u : List (ℕ × Bool))
    (hg : ∀ x ∈ g, Braid.BraidGroup.σNat N x.1 ∈ commutingBraids E) (a j b : ℤ) :
    Nonempty (HHH ((rouquierEH k N (word N (g ++ u ++ Symmetrizer.inv g))).tensor E) a j b ≃ₗ[k]
      HHH ((rouquierEH k N (word N u)).tensor E) a j b) := by
  have h₁ : HtpyEquiv (rouquierEH k N (word N (g ++ u ++ Symmetrizer.inv g)))
      (rouquierBraid k N (Garside.evalWord (Braid.BraidGroup.σNat N) g *
        Garside.evalWord (Braid.BraidGroup.σNat N) u *
        (Garside.evalWord (Braid.BraidGroup.σNat N) g)⁻¹)) :=
    (htpyEquiv_rouquierBraid_of_mk_eq (by
      rw [mk_word, Garside.evalWord_append, Garside.evalWord_append,
        Garside.evalWord_invWord])).symm
  have h₂ : HtpyEquiv (rouquierBraid k N (Garside.evalWord (Braid.BraidGroup.σNat N) u))
      (rouquierEH k N (word N u)) :=
    htpyEquiv_rouquierBraid_of_mk_eq (mk_word N u)
  obtain ⟨e₁⟩ := (h₁.tensor (HtpyEquiv.refl E)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_conj_tensor hE
    (Garside.evalWord_mem (commutingBraids E) _ g hg)
    (Garside.evalWord (Braid.BraidGroup.σNat N) u) a j b
  obtain ⟨e₃⟩ := (h₂.tensor (HtpyEquiv.refl E)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  exact ⟨e₁.trans (e₂.trans e₃)⟩

namespace KFamily

variable (fam : KFamily k)

/-- Every Artin generator other than the crossing between the last strand of a block and the
first added strand commutes with the block. -/
theorem σNat_mem_commutingBraids_block_of_ne {l N : ℕ} (h : l ≤ N) (i : ℕ) (hi : i + 1 ≠ l) :
    Braid.BraidGroup.σNat N i ∈ commutingBraids (fam.block l N) := by
  rcases Nat.lt_or_ge i (N - 1) with hlt | hge
  · rw [Braid.BraidGroup.σNat_of_lt hlt, mem_commutingBraids]
    exact ((htpyEquiv_rouquierBraid_σ k N ⟨i, hlt⟩).tensor (HtpyEquiv.refl _)).trans
      ((fam.htpyEquiv_positiveEH_tensor_block_comm h ⟨i, hlt⟩ hi).trans
        ((HtpyEquiv.refl _).tensor (htpyEquiv_rouquierBraid_σ k N ⟨i, hlt⟩).symm))
  · rw [Braid.BraidGroup.σNat_of_le hge]
    exact one_mem _

/-- **The rule of conjugation.** For a family of symmetrizers, the triply graded homology of
`F(u) ⊗ E(l, N)`, with `E(l, N)` the normalised symmetrizer on the first `l` of `N` strands, does
not change when the word `u` is conjugated by a word `g` without the crossing `σ_l` between the
block and the remaining strands (a letter `(i, e)` stands for `σ_{i+1}^{±1}`). -/
theorem nonempty_linearEquiv_HHH_conj {l N : ℕ} (h : l ≤ N) (g u : List (ℕ × Bool))
    (hg : ∀ x ∈ g, x.1 + 1 ≠ l) (a j b : ℤ) :
    Nonempty (HHH ((rouquierEH k N (word N (g ++ u ++ Symmetrizer.inv g))).tensor
        (fam.block l N)) a j b ≃ₗ[k]
      HHH ((rouquierEH k N (word N u)).tensor (fam.block l N)) a j b) :=
  HHH.nonempty_linearEquiv_rouquierEH_word_conj (fam.rightFreeUpToHtpy_block h) g u
    (fun x hx => fam.σNat_mem_commutingBraids_block_of_ne h x.1 (hg x hx)) a j b

end KFamily

end Soergel
