import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.Comodule.Dual

/-!
# A faithful representation of determinant one

An affine group of finite type over a field has a nonzero representation of determinant one whose
coefficients generate the functions on the group.

## Main result

* `HopfAlgebra.exists_representation_det_eq_one`
-/

noncomputable section

universe u

open TensorProduct Matrix

namespace HopfAlgebra

/-- **A nonzero faithful representation of determinant one.** -/
theorem exists_representation_det_eq_one (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] :
    ∃ (V : FDComod.{u, u} k H) (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V),
      (Matrix.of (V.coeff b)).det = 1 ∧
      Algebra.adjoin k (Set.range fun p : Fin (n + 1) × Fin (n + 1) => V.coeff b p.1 p.2) = ⊤ := by
  obtain ⟨N, c, -, hc, -, hdet, htop⟩ := exists_isSelfPairing_det_eq_one k H
  let e : Fin N ⊕ Fin 1 ≃ Fin (N + 1) := finSumFinEquiv
  let M : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) H := fromBlocks (Matrix.of c) 0 0 1
  let c' (i j : Fin (N + 1)) : H := M (e.symm i) (e.symm j)
  have hc' : FDComod.IsComatrix (k := k) c' := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [c', Equiv.symm_apply_apply]
      rcases e.symm a with p | p <;> rcases e.symm b with q | q <;>
        simp [M, hc.1, Matrix.one_apply, eq_iff_true_of_subsingleton, Algebra.TensorProduct.one_def]
    · simp only [c', ← e.symm.injective.eq_iff (a := a) (b := b)]
      rcases e.symm a with p | p <;> rcases e.symm b with q | q <;>
        simp [M, hc.2, Matrix.one_apply, eq_iff_true_of_subsingleton]
  let V := FDComod.ofMatrix c' hc'
  let b : Module.Basis (Fin (N + 1)) k V := Pi.basisFun k _
  have hb (i) : b i = Pi.single i (1 : k) := Pi.basisFun_apply k _ i
  have h (i j) : V.coeff b i j = c' i j := by
    rw [FDComod.coeff, hb, FDComod.ofMatrix_coact_single, map_sum]
    exact (Finset.sum_congr rfl fun l _ => by
      rw [← hb, FDComod.coordTensor_basis_tmul]).trans (by simp)
  refine ⟨V, N, b, ?_, ?_⟩
  · rw [show Matrix.of (V.coeff b) = M.submatrix e.symm e.symm from Matrix.ext h,
      det_submatrix_equiv_self, det_fromBlocks_zero₁₂, hdet, det_one, one_mul]
  · simp only [h]
    refine eq_top_iff.2 (htop.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨(e (.inl i), e (.inl j)), by simp [c', M]⟩

end HopfAlgebra

end
