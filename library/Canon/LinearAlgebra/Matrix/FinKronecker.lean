import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker products with row-major indices

The Kronecker product of matrices indexed by `Fin` types, indexed again by `Fin` types through
`finProdFinEquiv`.  In this row-major indexing it is associative and unital up to the casts of
index types, which are the matrices `Matrix.castMat`.
-/

namespace Matrix

variable {R S : Type*} {a b c d a' b' c' d' x y z w : ℕ}

/-- The Kronecker product of two matrices, with rows and columns numbered row-major. -/
def finKron [Mul R] (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin c) (Fin d) R) :
    Matrix (Fin (a * c)) (Fin (b * d)) R :=
  (kroneckerMap (· * ·) M N).reindex finProdFinEquiv finProdFinEquiv

theorem finKron_apply [Mul R] (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin c) (Fin d) R)
    (i : Fin a) (k : Fin c) (j : Fin b) (l : Fin d) :
    finKron M N (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = M i j * N k l := by
  simp [finKron]

theorem finKron_ext {M N : Matrix (Fin (a * c)) (Fin (b * d)) R}
    (h : ∀ i k j l, M (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      N (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))) : M = N := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  exact h i k j l

theorem finKron_map [Mul R] [Mul S] {F : Type*} [FunLike F R S] [MulHomClass F R S] (φ : F)
    (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin c) (Fin d) R) :
    (finKron M N).map φ = finKron (M.map φ) (N.map φ) :=
  finKron_ext fun i k j l => by simp [finKron_apply]

theorem finKron_one_one [MulZeroOneClass R] :
    finKron (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin c) (Fin c) R) = 1 :=
  finKron_ext fun i k j l => by
    rw [finKron_apply, one_apply, one_apply, one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_mul, one_mul, zero_mul, ite_and]

/-- The mixed product rule, when the inner entries commute. -/
theorem finKron_mul_finKron [Semiring R] (M : Matrix (Fin a) (Fin b) R)
    (N : Matrix (Fin c) (Fin d) R) (M' : Matrix (Fin b) (Fin x) R) (N' : Matrix (Fin d) (Fin y) R)
    (h : ∀ i j k l, Commute (N i j) (M' k l)) :
    finKron M N * finKron M' N' = finKron (M * M') (N * N') :=
  finKron_ext fun i k j l => by
    rw [finKron_apply, mul_apply, mul_apply, mul_apply, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finKron_apply, finKron_apply, mul_assoc, ← mul_assoc (N k p.2), (h k p.2 p.1 j).eq,
      mul_assoc, ← mul_assoc]

theorem finKron_add [NonUnitalNonAssocSemiring R] (M : Matrix (Fin a) (Fin b) R)
    (N N' : Matrix (Fin c) (Fin d) R) : finKron M (N + N') = finKron M N + finKron M N' :=
  finKron_ext fun i k j l => by simp [finKron_apply, mul_add]

theorem add_finKron [NonUnitalNonAssocSemiring R] (M M' : Matrix (Fin a) (Fin b) R)
    (N : Matrix (Fin c) (Fin d) R) : finKron (M + M') N = finKron M N + finKron M' N :=
  finKron_ext fun i k j l => by simp [finKron_apply, add_mul]

theorem finKron_zero [MulZeroClass R] (M : Matrix (Fin a) (Fin b) R) :
    finKron M (0 : Matrix (Fin c) (Fin d) R) = 0 :=
  finKron_ext fun i k j l => by simp [finKron_apply]

theorem zero_finKron [MulZeroClass R] (N : Matrix (Fin c) (Fin d) R) :
    finKron (0 : Matrix (Fin a) (Fin b) R) N = 0 :=
  finKron_ext fun i k j l => by simp [finKron_apply]

theorem finKron_smul [CommSemiring R] (t : R) (M : Matrix (Fin a) (Fin b) R)
    (N : Matrix (Fin c) (Fin d) R) : finKron M (t • N) = t • finKron M N :=
  finKron_ext fun i k j l => by simp [finKron_apply, mul_left_comm]

theorem smul_finKron [CommSemiring R] (t : R) (M : Matrix (Fin a) (Fin b) R)
    (N : Matrix (Fin c) (Fin d) R) : finKron (t • M) N = t • finKron M N :=
  finKron_ext fun i k j l => by simp [finKron_apply, mul_assoc]

theorem conjTranspose_finKron [CommSemigroup R] [StarMul R] (M : Matrix (Fin a) (Fin b) R)
    (N : Matrix (Fin c) (Fin d) R) :
    (finKron M N).conjTranspose = finKron M.conjTranspose N.conjTranspose :=
  finKron_ext fun i k j l => by simp [finKron_apply]

theorem finKron_assoc [Semigroup R] (M : Matrix (Fin a) (Fin a') R)
    (N : Matrix (Fin b) (Fin b') R) (P : Matrix (Fin c) (Fin c') R) :
    finKron (finKron M N) P =
      (finKron M (finKron N P)).submatrix (Fin.cast (mul_assoc a b c))
        (Fin.cast (mul_assoc a' b' c')) := by
  refine finKron_ext fun p k q l => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective q
  have key : ∀ {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c),
      Fin.cast (mul_assoc a b c) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
        finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
    intro a b c i j k
    refine Fin.ext ?_
    simp only [Fin.val_cast, finProdFinEquiv_apply_val]
    ring
  rw [finKron_apply, finKron_apply, submatrix_apply, key, key, finKron_apply, finKron_apply,
    mul_assoc]

theorem one_finKron [MulOneClass R] [Zero R] (M : Matrix (Fin a) (Fin b) R) :
    finKron (1 : Matrix (Fin 1) (Fin 1) R) M =
      M.submatrix (Fin.cast (one_mul a)) (Fin.cast (one_mul b)) := by
  refine finKron_ext fun i k j l => ?_
  rw [finKron_apply, submatrix_apply, Subsingleton.elim i j, one_apply_eq, one_mul]
  congr 1 <;> refine Fin.ext ?_ <;>
    simp [finProdFinEquiv_apply_val, Fin.eq_zero j]

theorem finKron_one [MulOneClass R] [Zero R] (M : Matrix (Fin a) (Fin b) R) :
    finKron M (1 : Matrix (Fin 1) (Fin 1) R) =
      M.submatrix (Fin.cast (mul_one a)) (Fin.cast (mul_one b)) := by
  refine finKron_ext fun i k j l => ?_
  rw [finKron_apply, submatrix_apply, Subsingleton.elim k l, one_apply_eq, mul_one]
  congr 1 <;> refine Fin.ext ?_ <;>
    simp [finProdFinEquiv_apply_val, Fin.eq_zero l]

/-- The matrix of the identification of two equal index types. -/
def castMat [Zero R] [One R] (h : a = b) : Matrix (Fin b) (Fin a) R :=
  (1 : Matrix (Fin a) (Fin a) R).submatrix (Fin.cast h.symm) id

theorem castMat_rfl [Zero R] [One R] : castMat (R := R) (rfl : a = a) = 1 := rfl

theorem castMat_mul_castMat [NonAssocSemiring R] (h : a = b) (h' : b = c) :
    castMat (R := R) h' * castMat h = castMat (h.trans h') := by
  subst h h'; simp [castMat_rfl]

theorem castMat_map [NonAssocSemiring R] [NonAssocSemiring S] (φ : R →+* S) (h : a = b) :
    (castMat (R := R) h).map φ = castMat h := by
  subst h; simp [castMat_rfl]

theorem conjTranspose_castMat [NonAssocSemiring R] [StarRing R] (h : a = b) :
    (castMat (R := R) h).conjTranspose = castMat h.symm := by
  subst h; simp [castMat_rfl]

theorem castMat_mul [NonAssocSemiring R] (h : a = b) (M : Matrix (Fin a) (Fin c) R) :
    castMat h * M = M.submatrix (Fin.cast h.symm) id := by
  subst h; simp [castMat_rfl]

theorem mul_castMat [NonAssocSemiring R] (h : a = b) (M : Matrix (Fin c) (Fin b) R) :
    M * castMat h = M.submatrix id (Fin.cast h) := by
  subst h; simp [castMat_rfl]

/-- Two matrices differing by casts are intertwined by the cast matrices. -/
theorem castMat_mul_eq_mul_castMat [NonAssocSemiring R] (h : a = b) (h' : a' = b')
    (M : Matrix (Fin a) (Fin a') R) (N : Matrix (Fin b) (Fin b') R)
    (hM : M = N.submatrix (Fin.cast h) (Fin.cast h')) : castMat h * M = N * castMat h' := by
  subst h h'; simpa [castMat_rfl] using hM

theorem castMat_finKron_castMat [MulZeroOneClass R] (h : a = b) (h' : c = d) :
    finKron (castMat (R := R) h) (castMat h') = castMat (congrArg₂ (· * ·) h h') := by
  subst h h'; simp [castMat_rfl, finKron_one_one]

end Matrix
