import Canon.Lemmas.Quantum.ProductOperator
import Canon.Quantum.Relabel

/-!
# Relabelling the qubits of a register: conjugation, algebra and product operators

The transport `Quantum.relabel g` of operators along a relabelling `g` of the qubits is the
conjugation by the unitary map that permutes the basis vectors along `g`. Hence it is linear and
multiplicative, and it carries product operators and Pauli operators to the same operators at the
relabelled qubits.
-/

namespace Quantum

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Relabelling the qubits along `g` reindexes the matrix of an operator by composition with `g`. -/
theorem relabel_toEuclideanCLM (g : ι ≃ κ) (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    relabel g (Matrix.toEuclideanCLM (𝕜 := ℂ) M) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (M.submatrix (fun x : κ → ZMod 2 => x ∘ g) (fun x : κ → ZMod 2 => x ∘ g)) := by
  unfold relabel
  rw [StarAlgEquiv.symm_apply_apply]
  rfl

/-- Relabelling the qubits along `g` is the conjugation by the unitary map that sends the basis
vector of a bit string `x` to the basis vector of `x ∘ g.symm`. -/
theorem relabel_eq_conj (g : ι ≃ κ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g A =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (g.arrowCongr (Equiv.refl (ZMod 2)))).toContinuousLinearEquiv.conjContinuousAlgEquiv A := by
  have hA := (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) A).symm
  generalize (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A = M at hA
  subst hA
  rw [relabel_toEuclideanCLM, conj_piLpCongrLeft_toEuclideanCLM]
  rfl

/-- Relabelling is multiplicative. -/
theorem relabel_mul (g : ι ≃ κ)
    (A B : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g (A * B) = relabel g A * relabel g B := by
  simp only [relabel_eq_conj, map_mul]

/-- Relabelling commutes with negation. -/
theorem relabel_neg (g : ι ≃ κ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g (-A) = -relabel g A := by
  simp only [relabel_eq_conj, map_neg]

/-- Relabelling commutes with finite sums. -/
theorem relabel_sum {α : Type*} (g : ι ≃ κ) (s : Finset α)
    (f : α → EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g (∑ i ∈ s, f i) = ∑ i ∈ s, relabel g (f i) := by
  simp only [relabel_eq_conj, map_sum]

/-- Relabelling commutes with multiplication by a real number. -/
theorem relabel_real_smul (g : ι ≃ κ) (c : ℝ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g (c • A) = c • relabel g A := by
  rw [relabel_eq_conj, relabel_eq_conj, ← Complex.coe_smul c A, map_smul, Complex.coe_smul]

/-- Relabelling the qubits of a product operator relabels the family of one-qubit matrices. -/
theorem relabel_tensorOp (g : ι ≃ κ) (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    relabel g (tensorOp u) = tensorOp (u ∘ g.symm) := by
  rw [tensorOp_eq_toEuclideanCLM, tensorOp_eq_toEuclideanCLM, relabel_toEuclideanCLM]
  congr 1
  ext x y
  simp only [Matrix.submatrix_apply, tensorMatrix_apply, Function.comp_apply]
  exact Fintype.prod_equiv g _ _ (fun j => by simp)

/-- Relabelling carries an operator on the qubit `e` to the same operator on the qubit `g e`. -/
theorem relabel_siteOp (g : ι ≃ κ) (e : ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    relabel g (siteOp e m) = siteOp (g e) m := by
  unfold siteOp
  rw [relabel_tensorOp]
  congr 1
  funext k
  by_cases hk : k = g e
  · subst hk; simp
  · have : g.symm k ≠ e := fun h => hk (by rw [← h]; simp)
    simp [Function.update_of_ne hk, Function.update_of_ne this]

/-- Relabelling carries `σʸ` on the qubit `e` to `σʸ` on the qubit `g e`. -/
theorem relabel_pauliY (g : ι ≃ κ) (e : ι) : relabel g (pauliY e) = pauliY (g e) := by
  rw [pauliY_eq_siteOp, pauliY_eq_siteOp, relabel_siteOp]

/-- Relabelling carries `σᶻ` on the qubit `e` to `σᶻ` on the qubit `g e`. -/
theorem relabel_pauliZ (g : ι ≃ κ) (e : ι) : relabel g (pauliZ e) = pauliZ (g e) := by
  rw [pauliZ_eq_siteOp, pauliZ_eq_siteOp, relabel_siteOp]

end Quantum
