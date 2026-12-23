import Canon.Lemmas.Soergel.ExtendTensor
import Canon.Lemmas.Soergel.Stabilisation
import Canon.Lemmas.Soergel.TraceWord

/-!
# The second Markov move relative to a complex on the old strands

For complexes `A` and `M` of graded bimodules over the polynomial ring in `m + 1` variables that
are free as right modules, the triply graded homology of `A[y] ⊗ (F(σ) ⊗ M[y])`, where `σ` is
the positive crossing of the last old strand with the new one, is that of `A ⊗ M` up to a shift
of the tridegree (`HHH.nonempty_linearEquiv_tensor_Fp_extend`): by the trace property the factor
`A[y]` moves to the right of the crossing, `M[y] ⊗ A[y]` is `(M ⊗ A)[y]`, and the second Markov
move applies.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k]

/-- **The trace property**, in the cohomological grading: for complexes of graded bimodules that
are free as right modules, the triply graded homology of a tensor product does not depend on
the order of the factors. -/
theorem HHH.nonempty_linearEquiv_tensor_comm_of_rightFree {n : ℕ} (M N : BimoduleComplex k n)
    (hM : M.RightFree) (hN : N.RightFree) (a j b : ℤ) :
    Nonempty (HHH (M.tensor N) a j b ≃ₗ[k] HHH (N.tensor M) a j b) := by
  obtain ⟨e⟩ := tripleHomology_tensor_comm M N hM hN ((n : ℤ) - j) (a + 2 * j) b
  exact ⟨(HHH.equivTripleHomology _ a j b).trans
    (e.trans (HHH.equivTripleHomology _ a j b).symm)⟩

variable {m : ℕ} (A M : BimoduleComplex k (m + 1))

/-- The model of a positive crossing of the last two strands on `M[y]`, tensored on the right
with `A[y]`, is the model of the crossing on `(M ⊗ A)[y]`. -/
theorem htpyEquiv_Fp_extend_tensor_extend :
    HtpyEquiv ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).tensor A.extend)
      (Fp (Fin.last m).castSucc (Fin.last (m + 1)) (M.tensor A).extend) :=
  (((positiveEH_tensor k (m + 1 + 1) (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
      M.extend).symm.tensor (HtpyEquiv.refl A.extend)).trans (HtpyEquiv.assoc _ _ _)).trans
    (htpyEquiv_positiveEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
      (HtpyEquiv.extend_tensor M A).symm)

/-- **The second Markov move for a positive crossing, relative to a complex on the old
strands.** For complexes `A`, `M` over `m + 1` variables that are free as right modules, the
triply graded homology of `A[y] ⊗ (F(σ) ⊗ M[y])`, for the crossing `σ` of the last old strand
with the new one, in tridegree `(a, j, b)` is that of `A ⊗ M` in tridegree
`(a + 1, j, b - 1)`. -/
theorem HHH.nonempty_linearEquiv_tensor_Fp_extend (hA : A.RightFree) (hM : M.RightFree)
    (a j b : ℤ) :
    Nonempty (HHH (A.extend.tensor (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend)) a j b
      ≃ₗ[k] HHH (A.tensor M) (a + 1) j (b - 1)) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_tensor_comm_of_rightFree A.extend
    (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend) hA.extend (hM.extend.Fp _ _) a j b
  obtain ⟨e₂⟩ :=
    (htpyEquiv_Fp_extend_tensor_extend A M).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_Fp_extend (M.tensor A) a j b
  obtain ⟨e₄⟩ := HHH.nonempty_linearEquiv_tensor_comm_of_rightFree M A hM hA (a + 1) j (b - 1)
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

end Soergel
