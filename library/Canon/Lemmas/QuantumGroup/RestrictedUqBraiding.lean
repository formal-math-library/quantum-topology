/-
The R-matrix of the restricted quantum group over a field, at a parameter that is not a root of
unity, and the braiding of the modules of the quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedWordField
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix

/-!
# The restricted R-matrix and the braiding of the quantum group

Let `k` be a field and `s` a unit of `k` such that `q = s ^ D` is not a root of unity.  A module
`ρ` of the restricted quantum group at `q` with a finite basis `b` is a matrix module
`RestrictedUq.uqMatrix` of the quantum group `Uq k q`, in which `E_i`, `F_i` act as the first
divided powers.  For two such modules of type 1 the matrix of the R-matrix
`RestrictedUq.rMatrix` is the matrix that `QuantumGroup.braiding` applies after the exchange of
the two factors (`RestrictedUq.braiding_uqMatrix`), along every word.
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct Module

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}
  {b : Basis ι k V} {c : Basis ι' k W}

/-- In the matrix module of the quantum group given by a module of the restricted quantum group,
the generators `E_i` and `F_i` act as the first divided powers `E_i^(1)` and `F_i^(1)`. -/
theorem uqMatrix_E_F
    (hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (i : I) :
    uqMatrix hζ ρ b (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) =
        LinearMap.toMatrixAlgEquiv b (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1)) ∧
      uqMatrix hζ ρ b (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) =
        LinearMap.toMatrixAlgEquiv b (ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1)) := by
  constructor
  · change LinearMap.toMatrixAlgEquiv b
      (ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (Uq.E k _ _ i))) = _
    rw [ofUq_E]
  · change LinearMap.toMatrixAlgEquiv b
      (ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (Uq.F k _ _ i))) = _
    rw [ofUq_F]

/-- **The R-matrix of the restricted quantum group and the braiding of the quantum group.**
Over a field, at a parameter `q = s ^ D` that is not a root of unity, let `ρ` and `σ` be modules
of type 1 of the restricted quantum group with finite bases `b` and `c`.  Along every word `w`,
the braiding `QuantumGroup.braiding` of the matrix modules of `σ` and `ρ` over the quantum group
`Uq k q` is the exchange of the two factors followed by the matrix of the R-matrix
`RestrictedUq.rMatrix` of `ρ` and `σ`. -/
theorem braiding_uqMatrix (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (w : List I) :
    (QuantumGroup.braiding C s (uqMatrix hζ σ c) (uqMatrix hζ ρ b) w).submatrix id Prod.swap =
      Matrix.kroneckerAlgEquiv ι ι' k
        (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b) (LinearMap.toMatrixAlgEquiv c)
          (rMatrix C s ρ σ w)) := by
  by_cases hw : C.IsLongestWord w
  · rw [QuantumGroup.braiding_of_isLongestWord hw, rMatrix_eq_rMatrixAlong s ρ σ hw,
      congr_toMatrixAlgEquiv_rMatrixAlong (hζ := hζ) hq hρ hσ w]
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Prod.swap_swap_eq,
      Matrix.submatrix_id_id]
  · rw [QuantumGroup.braiding_of_not_isLongestWord hw, rMatrix_of_not_isLongestWord s ρ σ hw,
      map_zero, map_zero]
    rfl

end RestrictedUq

end QuantumGroup
