/-
Operator matrices move the matrices that their homomorphisms transform by R-matrices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BlockOperators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Blocks
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Twist

/-!
# The rule `Ψ₁ P₂ = R P₂ R⁻¹ Ψ₁` for operator matrices

If a homomorphism `Λ_v` transforms a matrix `P` by the blocks of the R-matrix at the vertex `v`,
its operator matrix moves across left multiplication by `P` with the R-matrices of `v` and the two
vertices of `P`.

* `QuantumGroup.QuiverFrobenius.IsGauged.apply_true`, `IsGauged.apply_false`: the images of the
  entries by the two block forms.
* `QuantumGroup.QuiverFrobenius.intertwines_entryOp`: the rule.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*}
  [Ring A] [Algebra k A]

/-- The R-matrix of two vertices is the block of the R-matrix at the first, read at the second. -/
theorem vertexRMatrix_eq_block (p : kˣ) (v w : V) (a b : Fin (d v)) (i u : Fin (d w)) :
    (vertexRMatrix p d v w : Matrix _ _ A) (a, i) (b, u) =
      algebraMap k A (vertexFamily d v (glBlock p (d v) true) w i u a b) := by
  by_cases h : v = w
  · subst h
    simp [vertexRMatrix_self, glBlock_true, toBlock]
  · rw [vertexRMatrix_ne p d h, vertexFamily_ne d v _ (Ne.symm h)]
    by_cases h1 : i = u <;> by_cases h2 : a = b <;> simp [Matrix.one_apply, h1, h2]

/-- The flipped R-matrix of two vertices is the negative block at the second. -/
theorem vertexRMatrix_eq_block_false (p : kˣ) (v w : V) (a b : Fin (d v)) (i u : Fin (d w)) :
    (vertexRMatrix p⁻¹ d w v : Matrix _ _ A) (i, a) (u, b) =
      algebraMap k A (vertexFamily d v (glBlock p (d v) false) w i u a b) := by
  by_cases h : v = w
  · subst h
    simp [vertexRMatrix_self, glBlock_false, toBlock]
  · rw [vertexRMatrix_ne p⁻¹ d (Ne.symm h), vertexFamily_ne d v _ (Ne.symm h)]
    by_cases h1 : i = u <;> by_cases h2 : a = b <;> simp [Matrix.one_apply, h1, h2]

variable {r c v : V} {P : Matrix (Fin (d r)) (Fin (d c)) A}
  {Λ : A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A}

/-- The positive blocks transform `P` into `R P₂ R⁻¹`. -/
theorem IsGauged.apply_true (h : IsGauged Λ (vertexFamily d v (glBlock q (d v) true) r)
    (vertexFamily d v (glBlock q⁻¹ (d v) true) c) P) (i : Fin (d r)) (j : Fin (d c))
    (a b : Fin (d v)) :
    Λ (P i j) a b = ((vertexRMatrix q d v r : Matrix _ _ A) * legTwo (d v) P *
      (vertexRMatrix q⁻¹ d v c : Matrix _ _ A)) (a, i) (b, j) := by
  rw [h.apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul, Fintype.sum_prod_type,
    one_kronecker_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, vertexRMatrix_eq_block]
  rw [Finset.sum_comm]
  simp only [Algebra.smul_def, map_mul]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc, Algebra.commutes, mul_assoc, Algebra.commutes, ← Algebra.commutes _ (P u w)]

/-- The negative blocks transform `P` into `R⁻¹ P₁ R`. -/
theorem IsGauged.apply_false (h : IsGauged Λ (vertexFamily d v (glBlock q (d v) false) r)
    (vertexFamily d v (glBlock q⁻¹ (d v) false) c) P) (i : Fin (d r)) (j : Fin (d c))
    (a b : Fin (d v)) :
    Λ (P i j) a b = ((vertexRMatrix q⁻¹ d r v : Matrix _ _ A) * legOne P (d v) *
      (vertexRMatrix q d c v : Matrix _ _ A)) (i, a) (j, b) := by
  have hq : (vertexRMatrix q d c v : Matrix _ _ A) = vertexRMatrix q⁻¹⁻¹ d c v := by rw [inv_inv]
  rw [h.apply, hq]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul, Fintype.sum_prod_type,
    kronecker_one_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, vertexRMatrix_eq_block_false]
  rw [Finset.sum_comm]
  simp only [Algebra.smul_def, map_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc, Algebra.commutes, mul_assoc, Algebra.commutes, ← Algebra.commutes _ (P u w)]

/-- **The operator matrix moves across the matrix that its homomorphism transforms.** -/
theorem intertwines_entryOp (Λ : ∀ v, A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A) {r c : V}
    {P : Matrix (Fin (d r)) (Fin (d c)) A}
    (h : ∀ v, IsGauged (Λ v) (vertexFamily d v (glBlock q (d v) true) r)
      (vertexFamily d v (glBlock q⁻¹ (d v) true) c) P) :
    Intertwines q (fun v => entryOp (Λ v)) (P.map (Algebra.lmul k A)) := fun v => by
  have hmap : ((vertexRMatrix q d v r : Matrix _ _ A) * legTwo (d v) P *
      (vertexRMatrix q⁻¹ d v c : Matrix _ _ A)).map (Algebra.lmul k A) =
      vertexRMatrix q d v r * legTwo (d v) (P.map (Algebra.lmul k A)) *
        vertexRMatrix q⁻¹ d v c := by
    simp only [Matrix.map_mul, map_kronecker, map_one_matrix, map_vertexRMatrix]
  rw [← hmap]
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_
  rw [legOne_mul_legTwo_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.map_apply, kronecker_one_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [entryOp_mul_mulLeft]
  exact Finset.sum_congr rfl fun m _ =>
    congrArg (fun z => Algebra.lmul k A z * _) ((h v).apply_true i j a m)

end QuantumGroup.QuiverFrobenius

end
