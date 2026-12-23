/-
The second Markov move for words, relative to a complex on the old strands.
-/
import Canon.Lemmas.Soergel.RelativeMarkov
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Lemmas.Soergel.Symmetrizer.BlockCalculus
import Canon.Lemmas.Soergel.Symmetrizer.Words

/-!
# The second Markov move for words, relative to a complex on the old strands

Let `a` and `b` be braid words on `m + 1` strands and `B` a complex of graded bimodules over
`m + 1` variables that has a model free on the right. Read on `m + 2` strands, the word
`a σ_m b`, with `σ_m` the crossing of the last old strand with the new one, has a Rouquier
complex whose tensor product with `B[y]` has the triply graded homology of `F(a b) ⊗ B`, up to
the shift of the tridegree of the second Markov move:

* `Soergel.HHH.nonempty_linearEquiv_word_markov_pos`: the statement;
* `Soergel.KFamily.nonempty_linearEquiv_HHH_word_markov_pos`: the case of the symmetrizer of a
  family on the first `l ≤ m + 1` strands.

The complexes of `a` and of `b ⊗ B` are extended from the old strands, so the statement is the
second Markov move relative to a complex on the old strands
(`Soergel.HHH.nonempty_linearEquiv_tensor_Fp_extend`).
-/

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k] {m : ℕ}

/-- **The second Markov move for a positive crossing in a word, relative to a complex.** Let
`a` and `b` be words on `m + 1` strands and `B` a complex over `m + 1` variables with a model
free on the right. The triply graded homology of `F(a σ_m b) ⊗ B[y]` on `m + 2` strands, `σ_m`
the crossing of the last old strand with the new one, in tridegree `(i, j, q)` is that of
`F(a b) ⊗ B` on `m + 1` strands in tridegree `(i + 1, j, q - 1)`. -/
theorem HHH.nonempty_linearEquiv_word_markov_pos (a b : List (ℕ × Bool))
    (ha : ∀ x ∈ a, x.1 + 1 < m + 1) (hb : ∀ x ∈ b, x.1 + 1 < m + 1)
    (B : BimoduleComplex k (m + 1)) (hB : B.RightFreeUpToHtpy) (i j q : ℤ) :
    Nonempty (HHH ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, true) :: b))).tensor B.extend)
        i j q ≃ₗ[k]
      HHH ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) (i + 1) j (q - 1)) := by
  obtain ⟨XA, hXA, eA⟩ := rightFreeUpToHtpy_rouquierEH (k := k) (m + 1) (word (m + 1) a)
  obtain ⟨XM, hXM, eM⟩ := exists_rightFree_htpyEquiv_rouquierEH_tensor (word (m + 1) b) hB
  have hm : m < m + 2 - 1 := by omega
  -- the word on `m + 2` strands: the complex of `a`, the crossing, the complex of `b`
  have h1 : HtpyEquiv (rouquierEH k (m + 2) (word (m + 2) (a ++ (m, true) :: b)))
      ((rouquierEH k (m + 2) (word (m + 2) a)).tensor
        ((positiveEH k (m + 2) ⟨m, hm⟩).tensor (rouquierEH k (m + 2) (word (m + 2) b)))) := by
    have h := htpyEquiv_rouquierEH_word_append (k := k) (m + 2) a ((m, true) :: b)
    rw [word_cons_of_lt (m + 2) m true b hm] at h
    exact h
  -- the complexes of `a` and of `b` with the complex `B` come from the old strands
  have eA' : HtpyEquiv (rouquierEH k (m + 2) (word (m + 2) a)) XA.extend :=
    (htpyEquiv_rouquierEH_word_extend (m + 1) a ha).trans eA.extend
  have eM' : HtpyEquiv ((rouquierEH k (m + 2) (word (m + 2) b)).tensor B.extend) XM.extend :=
    (((htpyEquiv_rouquierEH_word_extend (m + 1) b hb).tensor (HtpyEquiv.refl B.extend)).trans
      (HtpyEquiv.extend_tensor _ B).symm).trans eM.extend
  have h2 : HtpyEquiv
      ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, true) :: b))).tensor B.extend)
      (XA.extend.tensor (Fp (Fin.last m).castSucc (Fin.last (m + 1)) XM.extend)) :=
    ((h1.tensor (HtpyEquiv.refl B.extend)).trans (HtpyEquiv.assoc _ _ _)).trans
      (eA'.tensor ((HtpyEquiv.assoc _ _ _).trans (htpyEquiv_positiveEH_tensor_of ⟨m, hm⟩ eM')))
  obtain ⟨e₁⟩ := h2.homotopyEquivalent.nonempty_linearEquiv_HHH i j q
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_tensor_Fp_extend XA XM hXA hXM i j q
  have h3 : HtpyEquiv (XA.tensor XM)
      ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) :=
    ((eA.symm.tensor eM.symm).trans (HtpyEquiv.assoc _ _ _).symm).trans
      ((htpyEquiv_rouquierEH_word_append (m + 1) a b).symm.tensor (HtpyEquiv.refl B))
  obtain ⟨e₃⟩ := h3.homotopyEquivalent.nonempty_linearEquiv_HHH (i + 1) j (q - 1)
  exact ⟨e₁.trans (e₂.trans e₃)⟩

namespace KFamily

variable (fam : KFamily k)

/-- **The second Markov move for a positive crossing, relative to a block.** For words `a`, `b`
on `m + 1` strands and `l ≤ m + 1`, the triply graded homology of `F(a σ_m b)` tensored with the
symmetrizer on the first `l` of `m + 2` strands in tridegree `(i, j, q)` is that of `F(a b)`
tensored with the symmetrizer on the first `l` of `m + 1` strands in tridegree
`(i + 1, j, q - 1)`. -/
theorem nonempty_linearEquiv_HHH_word_markov_pos {l : ℕ} (hl : l ≤ m + 1)
    (a b : List (ℕ × Bool)) (ha : ∀ x ∈ a, x.1 + 1 < m + 1) (hb : ∀ x ∈ b, x.1 + 1 < m + 1)
    (i j q : ℤ) :
    Nonempty (HHH ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, true) :: b))).tensor
        (fam.block l (m + 2))) i j q ≃ₗ[k]
      HHH ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor (fam.block l (m + 1)))
        (i + 1) j (q - 1)) := by
  rw [fam.block_succ hl]
  exact HHH.nonempty_linearEquiv_word_markov_pos a b ha hb _ (fam.rightFreeUpToHtpy_block hl)
    i j q

end KFamily

end Soergel
