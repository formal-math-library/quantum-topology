import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TensorMatrix
import Canon.LinearAlgebra.Matrix.FinKronecker

/-!
# Kronecker products with row-major numbering

Tensor products of representations number the pairs `(i, k)` with `i : Fin m`, `k : Fin p` by
`finProdFinEquiv` (`Matrix.finKron`).  We provide the tensor product of two matrices whose rows
are multi-indices and whose columns are numbered.
-/

namespace FreeOrth

open Matrix

variable {n k k' k'' l l' m m' m'' p p' r r' : ℕ}

/-- The tensor product of two matrices whose rows are multi-indices. -/
def kronM (A : Matrix (Fin k → Fin n) (Fin m) ℂ) (B : Matrix (Fin k' → Fin n) (Fin m') ℂ) :
    Matrix (Fin (k + k') → Fin n) (Fin (m * m')) ℂ :=
  Matrix.of fun I x =>
    A (fun i => I (Fin.castAdd k' i)) (finProdFinEquiv.symm x).1 *
      B (fun i => I (Fin.natAdd k i)) (finProdFinEquiv.symm x).2

/-- Entries of the tensor product of two matrices with multi-index rows. -/
@[simp]
theorem kronM_apply (A : Matrix (Fin k → Fin n) (Fin m) ℂ)
    (B : Matrix (Fin k' → Fin n) (Fin m') ℂ) (I : Fin (k + k') → Fin n) (x : Fin m)
    (x' : Fin m') :
    kronM A B I (finProdFinEquiv (x, x')) =
      A (fun i => I (Fin.castAdd k' i)) x * B (fun i => I (Fin.natAdd k i)) x' := by
  simp only [kronM, Matrix.of_apply, Equiv.symm_apply_apply]

/-- A sum over numbered pairs is a double sum. -/
theorem sum_finProd {M : Type*} [AddCommMonoid M] (f : Fin (m * m') → M) :
    ∑ x, f x = ∑ i : Fin m, ∑ j : Fin m', f (finProdFinEquiv (i, j)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm

/-- Two matrices with numbered pairs as columns agree when they agree at all pairs. -/
theorem ext_finProd_right {ι : Type*} {A B : Matrix ι (Fin (m * m')) ℂ}
    (h : ∀ x i j, A x (finProdFinEquiv (i, j)) = B x (finProdFinEquiv (i, j))) : A = B := by
  ext x y
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective y
  exact h x i j

/-- The interchange law for a tensor of frames and a Kronecker product. -/
theorem kronM_mul_finKron (A : Matrix (Fin k → Fin n) (Fin m) ℂ)
    (B : Matrix (Fin k' → Fin n) (Fin m') ℂ) (T : Matrix (Fin m) (Fin p) ℂ)
    (S : Matrix (Fin m') (Fin p') ℂ) :
    kronM A B * finKron T S = kronM (A * T) (B * S) := by
  refine ext_finProd_right fun I i j => ?_
  simp only [Matrix.mul_apply, kronM_apply, sum_finProd, finKron_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- A frame times an adjoint frame is a tensor product of operators. -/
theorem kronM_mul_conjTranspose (A : Matrix (Fin l → Fin n) (Fin m) ℂ)
    (B : Matrix (Fin l' → Fin n) (Fin m') ℂ) (A' : Matrix (Fin k → Fin n) (Fin m) ℂ)
    (B' : Matrix (Fin k' → Fin n) (Fin m') ℂ) :
    kronM A B * (kronM A' B')ᴴ = tens (A * A'ᴴ) (B * B'ᴴ) := by
  refine ext_append fun I I' J J' => ?_
  simp only [tens_append, Matrix.mul_apply, sum_finProd, conjTranspose_apply, kronM_apply,
    Fin.append_left, Fin.append_right, Finset.sum_mul_sum, star_mul']
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- An adjoint frame times a frame is a Kronecker product. -/
theorem kronM_conjTranspose_mul (A : Matrix (Fin k → Fin n) (Fin m) ℂ)
    (B : Matrix (Fin k' → Fin n) (Fin m') ℂ) (A' : Matrix (Fin k → Fin n) (Fin p) ℂ)
    (B' : Matrix (Fin k' → Fin n) (Fin p') ℂ) :
    (kronM A B)ᴴ * kronM A' B' = finKron (Aᴴ * A') (Bᴴ * B') := by
  refine finKron_ext fun i i' j j' => ?_
  simp only [Matrix.mul_apply, sum_append, conjTranspose_apply, kronM_apply, finKron_apply,
    Fin.append_left, Fin.append_right, Finset.sum_mul_sum, star_mul']
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- A numbered Kronecker product of sums, both sums pulled out. -/
theorem finKron_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (A : α → Matrix (Fin m) (Fin p) ℂ) (B : β → Matrix (Fin m') (Fin p') ℂ) :
    finKron (∑ a ∈ s, A a) (∑ b ∈ t, B b) = ∑ a ∈ s, ∑ b ∈ t, finKron (A a) (B b) := by
  refine finKron_ext fun i i' j j' => ?_
  simp only [Matrix.sum_apply, finKron_apply, Finset.sum_mul_sum]

/-- Entries of a product with a renumbering matrix. -/
theorem mul_castMat_apply {ι : Type*} {a b : ℕ} (h : a = b) (M : Matrix ι (Fin b) ℂ) (x : ι)
    (y : Fin a) : (M * castMat (R := ℂ) h) x y = M x (Fin.cast h y) := by
  subst h
  simp [castMat_rfl]

/-- Renumbering carries the triple `((i, j), k)` to `(i, (j, k))`. -/
theorem cast_mul_assoc_finProd (i : Fin m) (j : Fin m') (x : Fin m'') :
    Fin.cast (Nat.mul_assoc m m' m'') (finProdFinEquiv (finProdFinEquiv (i, j), x)) =
      finProdFinEquiv (i, finProdFinEquiv (j, x)) := by
  ext
  simp [finProdFinEquiv_apply_val]
  ring

/-- Renumbering the columns of a bracketed tensor of frames. -/
theorem kronM_mul_castMat (A : Matrix (Fin k → Fin n) (Fin m) ℂ)
    (B : Matrix (Fin k' → Fin n) (Fin m') ℂ) (C : Matrix (Fin k'' → Fin n) (Fin m'') ℂ) :
    kronM A (kronM B C) * castMat (R := ℂ) (Nat.mul_assoc m m' m'') =
      (kronM (kronM A B) C).submatrix (fun I i => I (Fin.cast (Nat.add_assoc k k' k'') i)) id := by
  ext I y
  obtain ⟨⟨z, x⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [mul_castMat_apply, cast_mul_assoc_finProd, kronM_apply, submatrix_apply, id_eq,
    mul_assoc]
  congr 2
  all_goals first | rfl | (congr 1; funext q; congr 1; ext; simp [Nat.add_assoc])

end FreeOrth
