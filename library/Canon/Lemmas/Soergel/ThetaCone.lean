import Canon.Lemmas.Soergel.CrossingChange
import Canon.Lemmas.Soergel.TwoStrandTower

/-!
# The map `ψ₀` of the symmetrizer on two strands

For the `i`-th crossing of `n` strands, multiplication by `x ⊗ 1 - 1 ⊗ x` on the bimodule `B_i`
(with `x` the variable of the lower strand) is a chain map
`ψ₀ : F_i⁻¹(-2) → F_i` from the complex of the negative crossing, shifted by two in the internal
degree, to the complex of the positive crossing (`Soergel.psiZero`,
`Soergel.psiZero_isChainMap`). Its mapping cone

`R → B_i → B_i → R`

is the symmetrizer on the two strands (`Soergel.psiZeroCone`); the tensor product of `B_i` with
it is contractible (`Soergel.contractible_soergel_tensor_psiZeroCone`, in the file
`Canon/Lemmas/Soergel/Symmetrizer/TwoStrands.lean`).
-/

open TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex

section Algebra

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- Multiplication by `x_j ⊗ 1 - 1 ⊗ x_j` raises the degree by two. -/
theorem xi_mul_mem_soergelPiece (j : Fin n) {a : ℤ}
    {t : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)}
    (ht : t ∈ soergelPiece k n i a) : Crossing.xi k n i j * t ∈ soergelPiece k n i (a + 2) := by
  have h1 := (soergel k n i).xl_mem j (a - 1) 0 t
    (by rw [Crossing.soergel_piece_zero, sub_add_cancel]; exact ht)
  have h2 := (soergel k n i).xr_mem j (a - 1) 0 t
    (by rw [Crossing.soergel_piece_zero, sub_add_cancel]; exact ht)
  rw [Crossing.soergel_piece_zero, show a - 1 + 2 + 1 = a + 2 by ring] at h1 h2
  rw [Crossing.xi, sub_mul]
  exact sub_mem h1 h2

/-- The map `R → R ⊗ R` over the invariants sending `r` to `1 ⊗ r`. -/
def inclRight : (MvPolynomial (Fin n) k) →ₗ[k]
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  ofCoordinates k n i ∘ₗ LinearMap.inl k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)

/-- The map `r ↦ 1 ⊗ r` evaluated. -/
theorem inclRight_apply (r : (MvPolynomial (Fin n) k)) : inclRight k n i r = 1 ⊗ₜ[invariants k n i]
    r := by
  change ofCoordinates k n i (r, 0) = _
  rw [ofCoordinates_apply, TensorProduct.tmul_zero, add_zero]

/-- The map `r ↦ 1 ⊗ r` preserves the degree. -/
theorem inclRight_mem {a : ℤ} {r : (MvPolynomial (Fin n) k)} (hr : r ∈ polyPiece k n a) :
    inclRight k n i r ∈ soergelPiece k n i a := by
  rw [inclRight_apply]
  exact Submodule.subset_span ⟨0, 1, r, one_mem_polyPiece k n, by rw [sub_zero]; exact hr, rfl⟩

/-- The map `r ↦ 1 ⊗ r` is linear for the multiplication by the right factor. -/
theorem inclRight_X_mul (j : Fin n) (r : (MvPolynomial (Fin n) k)) :
    inclRight k n i ((MvPolynomial.X j : (MvPolynomial (Fin n) k)) * r) =
      (1 ⊗ₜ[invariants k n i] (MvPolynomial.X j : (MvPolynomial (Fin n) k))) * inclRight k n i r :=
          by
  rw [inclRight_apply, inclRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Algebra

section PsiZero

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The map `ψ₀ : F_i⁻¹(-2) → F_i` from the complex of a negative crossing, shifted by two in the
internal degree, to the complex of the positive crossing: multiplication by `x ⊗ 1 - 1 ⊗ x` from
the term `B_i` to the term `B_i`, with `x` the variable of the lower strand, and zero on the
term `R`. -/
def psiZero : ((negativeEH k n i).shift 2 0).carrier →ₗ[k] (positiveEH k n i).carrier :=
  posInl k n i ∘ₗ LinearMap.mulLeft k (Crossing.xi k n i (lo n i)) ∘ₗ negSnd k n i ∘ₗ
    (unshift (negativeEH k n i) 2 0).toLinearMap

/-- The `B`-component of `ψ₀`. -/
theorem posFst_psiZero (m : ((negativeEH k n i).shift 2 0).carrier) :
    posFst k n i (psiZero k n i m) =
      Crossing.xi k n i (lo n i) * negSnd k n i (unshift (negativeEH k n i) 2 0 m) := rfl

/-- The map `ψ₀` has no `R`-component. -/
theorem posSnd_psiZero (m : ((negativeEH k n i).shift 2 0).carrier) :
    posSnd k n i (psiZero k n i m) = 0 := rfl

/-- The map `ψ₀` is a chain map of bidegree `(0, 0)`. -/
theorem psiZero_isChainMap :
    IsChainMap ((negativeEH k n i).shift 2 0) (positiveEH k n i) 0 0 (psiZero k n i) := by
  refine IsChainMap.of_comm ⟨fun j m => pos_ext k n i ?_ ?_, fun j m => pos_ext k n i ?_ ?_,
    fun p q m hm => ?_⟩ fun m => pos_ext k n i ?_ ?_
  · rw [posFst_xl, posFst_psiZero, posFst_psiZero, unshift_xl, negSnd_xl, mul_left_comm]
  · rw [posSnd_xl, posSnd_psiZero, posSnd_psiZero, mul_zero]
  · rw [posFst_xr, posFst_psiZero, posFst_psiZero, unshift_xr, negSnd_xr, mul_left_comm]
  · rw [posSnd_xr, posSnd_psiZero, posSnd_psiZero, mul_zero]
  · rw [add_zero, add_zero, mem_positiveEH_piece_iff, posFst_psiZero, posSnd_psiZero]
    have h :=
        ((mem_negativeEH_piece_iff k n i _ _ _).1
            ((mem_shift_piece_iff (negativeEH k n i) 2 0).1 hm)).2
    rw [sub_zero] at h
    refine ⟨?_, zero_mem _⟩
    by_cases hq : q = 0
    · rw [if_pos hq] at h ⊢
      have h' := xi_mul_mem_soergelPiece k n i (lo n i) h
      rwa [show p - 2 + 1 + 2 = p + 1 by ring] at h'
    · rw [if_neg hq, Submodule.mem_bot] at h ⊢
      rw [h, mul_zero]
  · rw [posFst_psiZero, posFst_d, unshift_d, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul, negSnd_d, Crossing.xi_mul_unitMap]
  · rw [posSnd_psiZero, posSnd_d, posFst_psiZero, Crossing.mulMap_xi_mul]

/-- The symmetrizer on the two strands of the `i`-th crossing: the mapping cone
`R → B_i → B_i → R` of `ψ₀`. -/
abbrev psiZeroCone : BimoduleComplex k n :=
  mcone (psiZero k n i) (psiZero_isChainMap k n i)

end PsiZero

end Soergel
