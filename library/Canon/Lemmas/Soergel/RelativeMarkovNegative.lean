import Canon.Lemmas.Soergel.Symmetrizer.WordMarkov

/-!
# The negative Markov move relative to a complex on the old strands

The companion of `Soergel.HHH.nonempty_linearEquiv_word_markov_pos` for a negative crossing of the
last old strand with the new one: for complexes on the old strands that are free as right modules,
it moves the tridegree by `(3, -1, 0)` where the positive crossing moves it by `(1, 0, -1)`.

## Main results

* `Soergel.HHH.nonempty_linearEquiv_tensor_Fm_extend`: the move for complexes.
* `Soergel.HHH.nonempty_linearEquiv_word_markov_neg`: the move for a crossing inside a word.
-/

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k] {m : ℕ}

/-- The model of a negative crossing of the last two strands on `M[y]`, tensored on the right
with `A[y]`, is the model of the crossing on `(M ⊗ A)[y]`. -/
theorem htpyEquiv_Fm_extend_tensor_extend (A M : BimoduleComplex k (m + 1)) :
    HtpyEquiv ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).tensor A.extend)
      (Fm (Fin.last m).castSucc (Fin.last (m + 1)) (M.tensor A).extend) :=
  (((negativeEH_tensor k (m + 1 + 1) (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
      M.extend).symm.tensor (HtpyEquiv.refl A.extend)).trans (HtpyEquiv.assoc _ _ _)).trans
    (htpyEquiv_negativeEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
      (HtpyEquiv.extend_tensor M A).symm)

/-- **The second Markov move for a negative crossing, relative to a complex on the old
strands.** For complexes `A`, `M` over `m + 1` variables that are free as right modules, the
triply graded homology of `A[y] ⊗ (F(σ⁻¹) ⊗ M[y])`, for the crossing `σ` of the last old strand
with the new one, in tridegree `(a, j, b)` is that of `A ⊗ M` in tridegree
`(a + 3, j - 1, b)`. -/
theorem HHH.nonempty_linearEquiv_tensor_Fm_extend (A M : BimoduleComplex k (m + 1))
    (hA : A.RightFree) (hM : M.RightFree) (a j b : ℤ) :
    Nonempty (HHH (A.extend.tensor (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend)) a j b
      ≃ₗ[k] HHH (A.tensor M) (a + 3) (j - 1) b) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_tensor_comm_of_rightFree A.extend
    (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend) hA.extend (hM.extend.Fm _ _) a j b
  obtain ⟨e₂⟩ :=
    (htpyEquiv_Fm_extend_tensor_extend A M).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_Fm_extend (M.tensor A) a j b
  obtain ⟨e₄⟩ := HHH.nonempty_linearEquiv_tensor_comm_of_rightFree M A hM hA (a + 3) (j - 1) b
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

/-- **The second Markov move for a negative crossing in a word, relative to a complex.** Let
`a` and `b` be words on `m + 1` strands and `B` a complex over `m + 1` variables with a model
free on the right. The triply graded homology of `F(a σ_m⁻¹ b) ⊗ B[y]` on `m + 2` strands, `σ_m`
the crossing of the last old strand with the new one, in tridegree `(i, j, q)` is that of
`F(a b) ⊗ B` on `m + 1` strands in tridegree `(i + 3, j - 1, q)`. -/
theorem HHH.nonempty_linearEquiv_word_markov_neg (a b : List (ℕ × Bool))
    (ha : ∀ x ∈ a, x.1 + 1 < m + 1) (hb : ∀ x ∈ b, x.1 + 1 < m + 1)
    (B : BimoduleComplex k (m + 1)) (hB : B.RightFreeUpToHtpy) (i j q : ℤ) :
    Nonempty (HHH ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, false) :: b))).tensor B.extend)
        i j q ≃ₗ[k]
      HHH ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) (i + 3) (j - 1) q) := by
  obtain ⟨XA, hXA, eA⟩ := rightFreeUpToHtpy_rouquierEH (k := k) (m + 1) (word (m + 1) a)
  obtain ⟨XM, hXM, eM⟩ := exists_rightFree_htpyEquiv_rouquierEH_tensor (word (m + 1) b) hB
  have hm : m < m + 2 - 1 := by omega
  have h1 : HtpyEquiv (rouquierEH k (m + 2) (word (m + 2) (a ++ (m, false) :: b)))
      ((rouquierEH k (m + 2) (word (m + 2) a)).tensor
        ((negativeEH k (m + 2) ⟨m, hm⟩).tensor (rouquierEH k (m + 2) (word (m + 2) b)))) := by
    have h := htpyEquiv_rouquierEH_word_append (k := k) (m + 2) a ((m, false) :: b)
    rw [word_cons_of_lt (m + 2) m false b hm] at h
    exact h
  have eA' : HtpyEquiv (rouquierEH k (m + 2) (word (m + 2) a)) XA.extend :=
    (htpyEquiv_rouquierEH_word_extend (m + 1) a ha).trans eA.extend
  have eM' : HtpyEquiv ((rouquierEH k (m + 2) (word (m + 2) b)).tensor B.extend) XM.extend :=
    (((htpyEquiv_rouquierEH_word_extend (m + 1) b hb).tensor (HtpyEquiv.refl B.extend)).trans
      (HtpyEquiv.extend_tensor _ B).symm).trans eM.extend
  have h2 : HtpyEquiv
      ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, false) :: b))).tensor B.extend)
      (XA.extend.tensor (Fm (Fin.last m).castSucc (Fin.last (m + 1)) XM.extend)) :=
    ((h1.tensor (HtpyEquiv.refl B.extend)).trans (HtpyEquiv.assoc _ _ _)).trans
      (eA'.tensor ((HtpyEquiv.assoc _ _ _).trans (htpyEquiv_negativeEH_tensor_of ⟨m, hm⟩ eM')))
  obtain ⟨e₁⟩ := h2.homotopyEquivalent.nonempty_linearEquiv_HHH i j q
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_tensor_Fm_extend XA XM hXA hXM i j q
  have h3 : HtpyEquiv (XA.tensor XM)
      ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) :=
    ((eA.symm.tensor eM.symm).trans (HtpyEquiv.assoc _ _ _).symm).trans
      ((htpyEquiv_rouquierEH_word_append (m + 1) a b).symm.tensor (HtpyEquiv.refl B))
  obtain ⟨e₃⟩ := h3.homotopyEquivalent.nonempty_linearEquiv_HHH (i + 3) (j - 1) q
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end Soergel
