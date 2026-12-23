/-
The torsion of homotopy equivalent complexes over a group ring after a change to blocks of
Gaussian integers.
-/
import Canon.Lemmas.Torsion.AugmentedExact
import Canon.Lemmas.Torsion.GaussianParity
import Canon.Lemmas.Torsion.HomotopyEquivalence
import Mathlib.Data.Matrix.Composition

/-!
# Homotopy equivalences after a change to matrix blocks

A ring homomorphism `Φ : Λ → Mat_k(R)` turns a matrix over `Λ` into a matrix of blocks over `R`.
A homotopy equivalence of complexes over `Λ` becomes one over `R`, whose mapping cone has a
contraction made of sums and products of the blocks. If `R` is the ring of Gaussian integers and
all the blocks are parity triangular, the cone has torsion `±1`, so the torsions of the two
complexes agree up to sign in corresponding bases of the homology. In particular this holds for
two exact augmented complexes over `Λ` and any chain map between them that keeps the
augmentation.

* `Torsion.blockMatrix`: the matrix of blocks.
* `Torsion.coneContraction`: the contraction of the cone of a homotopy equivalence.
* `Torsion.exists_torsion_eq_or_neg_of_isAugmentedExact`: the invariance of the torsion.
-/

open CategoryTheory

namespace Torsion

section Block

variable {Λ : Type*} [Ring Λ] {R : Type*} [CommRing R] {k a b c : ℕ}
  (Φ : Λ →+* Matrix (Fin k) (Fin k) R)

/-- The matrix of the blocks `Φ (A x y)`, its indices listed in lexicographic order. -/
def blockMatrix (A : Matrix (Fin a) (Fin b) Λ) : Matrix (Fin (a * k)) (Fin (b * k)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ R (A.map Φ))

/-- The entries of the matrix of blocks. -/
theorem blockMatrix_apply (A : Matrix (Fin a) (Fin b) Λ) (x : Fin (a * k)) (y : Fin (b * k)) :
    blockMatrix Φ A x y =
      Φ (A (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1) (finProdFinEquiv.symm x).2
        (finProdFinEquiv.symm y).2 :=
  rfl

/-- Taking blocks respects products. -/
theorem blockMatrix_mul (A : Matrix (Fin a) (Fin b) Λ) (B : Matrix (Fin b) (Fin c) Λ) :
    blockMatrix Φ (A * B) = blockMatrix Φ A * blockMatrix Φ B := by
  ext x z
  rw [blockMatrix_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [blockMatrix_apply]

/-- Taking blocks respects sums. -/
theorem blockMatrix_add (A B : Matrix (Fin a) (Fin b) Λ) :
    blockMatrix Φ (A + B) = blockMatrix Φ A + blockMatrix Φ B := by
  ext x y
  simp [blockMatrix_apply]

/-- Taking blocks respects differences. -/
theorem blockMatrix_sub (A B : Matrix (Fin a) (Fin b) Λ) :
    blockMatrix Φ (A - B) = blockMatrix Φ A - blockMatrix Φ B := by
  ext x y
  simp [blockMatrix_apply]

/-- The blocks of zero. -/
@[simp] theorem blockMatrix_zero : blockMatrix Φ (0 : Matrix (Fin a) (Fin b) Λ) = 0 := by
  ext x y
  simp [blockMatrix_apply]

/-- The blocks of the identity. -/
@[simp] theorem blockMatrix_one : blockMatrix Φ (1 : Matrix (Fin a) (Fin a) Λ) = 1 := by
  rw [blockMatrix, Matrix.map_one _ (map_zero Φ) (map_one Φ), Matrix.comp_one,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- Consecutive matrices of blocks of a complex have product zero. -/
theorem blockMatrix_mul_eq_zero {N : ℕ → ℕ} {D : ∀ n, Matrix (Fin (N n)) (Fin (N (n + 1))) Λ}
    (hD : ∀ n, D n * D (n + 1) = 0) (n : ℕ) :
    blockMatrix Φ (D n) * blockMatrix Φ (D (n + 1)) = 0 := by
  rw [← blockMatrix_mul, hD n, blockMatrix_zero]

end Block

section Cone

variable {R : Type*} [CommRing R] {N N' : ℕ → ℕ}
  (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) R)
  (M' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) R)
  (f : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) R) (g : ∀ i, Matrix (Fin (N' i)) (Fin (N i)) R)
  (H : ∀ i, Matrix (Fin (N (i + 1))) (Fin (N i)) R)
  (H' : ∀ i, Matrix (Fin (N' (i + 1))) (Fin (N' i)) R)

/-- The matrices of a homotopy on the shift of a complex. -/
def shiftHomotopy : ∀ i, Matrix (Fin (shiftRank N' (i + 1))) (Fin (shiftRank N' i)) R
  | 0 => 0
  | i + 1 => H' i

/-- The first approximation `(x, y) ↦ (H x, (-1)^i g x + H' y)` to a contraction of the cone of
`f`, for homotopies `H` from `f g` and `H'` from `g f` to the identities. -/
def preContraction (i : ℕ) :
    Matrix (Fin (N (i + 1) + shiftRank N' (i + 1))) (Fin (N i + shiftRank N' i)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (H i) 0 ((-1 : R) ^ i • g i) (shiftHomotopy H' i))

/-- The contraction of the cone of a homotopy equivalence: the first approximation corrected by
the square-zero error `∂ s + s ∂ - 1`. -/
def coneContraction : ∀ i,
    Matrix (Fin (N (i + 1) + shiftRank N' (i + 1))) (Fin (N i + shiftRank N' i)) R
  | 0 => preContraction g H H' 0
  | i + 1 => preContraction g H H' (i + 1) *
      (1 + -(coneMatrix M M' f (i + 1) * preContraction g H H' (i + 1) +
        preContraction g H H' i * coneMatrix M M' f i + -1))

variable {M M' f g H H'}

/-- `(-1)^i (-1)^i = 1` as scalars on products of matrices. -/
theorem neg_one_pow_smul_mul_smul {a b c : ℕ} (i : ℕ) (A : Matrix (Fin a) (Fin b) R)
    (B : Matrix (Fin b) (Fin c) R) :
    ((-1 : R) ^ i • A) * ((-1 : R) ^ i • B) = A * B := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

/-- **The contraction of the cone of a homotopy equivalence.** -/
theorem coneContraction_spec (hM : ∀ i, M i * M (i + 1) = 0) (hM' : ∀ i, M' i * M' (i + 1) = 0)
    (hf : ∀ i, M i * f (i + 1) = f i * M' i) (hg : ∀ i, M' i * g (i + 1) = g i * M i)
    (hH0 : M 0 * H 0 = 1 - f 0 * g 0)
    (hH : ∀ i, M (i + 1) * H (i + 1) + H i * M i = 1 - f (i + 1) * g (i + 1))
    (hH'0 : M' 0 * H' 0 = 1 - g 0 * f 0)
    (hH' : ∀ i, M' (i + 1) * H' (i + 1) + H' i * M' i = 1 - g (i + 1) * f (i + 1)) :
    coneMatrix M M' f 0 * coneContraction M M' f g H H' 0 = 1 ∧
      ∀ i, coneMatrix M M' f (i + 1) * coneContraction M M' f g H H' (i + 1) +
        coneContraction M M' f g H H' i * coneMatrix M M' f i = 1 := by
  set A := coneMatrix M M' f
  set s := preContraction g H H'
  have hA : ∀ i, A i * A (i + 1) = 0 := coneMatrix_mul M M' f hM hM' hf
  have h0 : A 0 * s 0 = 1 := by
    simp only [A, s, coneMatrix, preContraction]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    have hTL : M 0 * H 0 + ((-1 : R) ^ 0 • f 0) * ((-1 : R) ^ 0 • g 0) = 1 := by
      rw [neg_one_pow_smul_mul_smul, hH0, sub_add_cancel]
    rw [hTL]
    refine (congrArg (fun X => Matrix.submatrix X finSumFinEquiv.symm finSumFinEquiv.symm)
      ?_).trans (Matrix.submatrix_one_equiv _)
    rw [← Matrix.fromBlocks_one]
    congr 1 <;> ext x y <;> first | exact x.elim0 | exact y.elim0
  have hblocks : ∀ i, ∃ ν, A (i + 1) * s (i + 1) + s i * A i + -1 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 ν 0 0) := by
    intro i
    refine ⟨(-1 : R) ^ (i + 1) • f (i + 1) * shiftHomotopy H' (i + 1) +
      H i * ((-1 : R) ^ i • f i), ?_⟩
    simp only [A, s, coneMatrix, preContraction]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    rw [← Matrix.submatrix_one_equiv (finSumFinEquiv (m := N (i + 1))
      (n := shiftRank N' (i + 1))).symm, ← Matrix.fromBlocks_one]
    have hTL : M (i + 1) * H (i + 1) + ((-1 : R) ^ (i + 1) • f (i + 1)) *
          ((-1 : R) ^ (i + 1) • g (i + 1)) + H i * M i + -1 = 0 := by
      rw [neg_one_pow_smul_mul_smul, add_right_comm (M (i + 1) * H (i + 1)), hH i, sub_add_cancel,
        add_neg_cancel]
    have hBL : M' i * ((-1 : R) ^ (i + 1) • g (i + 1)) + ((-1 : R) ^ i • g i) * M i = 0 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hg i, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    have hBR : M' i * H' i +
        (((-1 : R) ^ i • g i) * ((-1 : R) ^ i • f i) + shiftHomotopy H' i * shiftMatrix M' i) +
          -1 = 0 := by
      rw [neg_one_pow_smul_mul_smul]
      cases i with
      | zero =>
        rw [show shiftHomotopy H' 0 = 0 from rfl, Matrix.zero_mul, add_zero, hH'0, sub_add_cancel,
          add_neg_cancel]
      | succ i =>
        rw [show shiftHomotopy H' (i + 1) = H' i from rfl,
          show shiftMatrix M' (i + 1) = M' i from rfl,
          add_comm (g (i + 1) * f (i + 1)), ← add_assoc, hH' i, sub_add_cancel, add_neg_cancel]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    ext x y
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.submatrix_apply]
    generalize finSumFinEquiv.symm x = u
    generalize finSumFinEquiv.symm y = v
    rcases u with u | u <;> rcases v with v | v <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, neg_zero, add_zero]
    · exact congrFun (congrFun hTL u) v
    · simp [Matrix.add_apply]
    · exact congrFun (congrFun hBL u) v
    · exact congrFun (congrFun hBR u) v
  have hnn : ∀ i, (A (i + 1) * s (i + 1) + s i * A i + -1) *
      (A (i + 1) * s (i + 1) + s i * A i + -1) = 0 := by
    intro i
    obtain ⟨ν, hν⟩ := hblocks i
    rw [hν, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  refine ⟨h0, fun i => ?_⟩
  -- the error commutes with the differential
  have hcomm : ∀ i, (s i * A i) * (A (i + 1) * s (i + 1) + s i * A i + -1) =
      s i * (A i * s i * A i + -A i) := by
    intro i
    rw [Matrix.mul_assoc (s i) (A i), Matrix.mul_add (A i), Matrix.mul_add (A i), Matrix.mul_neg,
      Matrix.mul_one, ← Matrix.mul_assoc (A i) (A (i + 1)), hA i, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc (A i)]
  have hsA : coneContraction M M' f g H H' i * A i =
      s i * A i * (1 + -(A (i + 1) * s (i + 1) + s i * A i + -1)) := by
    have hz : coneContraction M M' f g H H' i * A i =
        s i * A i + -(s i * (A i * s i * A i + -A i)) := by
      cases i with
      | zero =>
        simp [show coneContraction M M' f g H H' 0 = s 0 from rfl, h0]
      | succ i =>
        rw [show coneContraction M M' f g H H' (i + 1) =
          s (i + 1) * (1 + -(A (i + 1) * s (i + 1) + s i * A i + -1)) from rfl,
          Matrix.mul_assoc (s (i + 1)), Matrix.add_mul, Matrix.one_mul, Matrix.neg_mul,
          Matrix.add_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul,
          Matrix.mul_assoc (s i) (A i), hA i, Matrix.mul_zero, add_zero, Matrix.mul_add,
          Matrix.mul_neg]
    rw [hz, Matrix.mul_add (s i * A i), Matrix.mul_one, Matrix.mul_neg, hcomm i]
  rw [hsA, show coneContraction M M' f g H H' (i + 1) =
    s (i + 1) * (1 + -(A (i + 1) * s (i + 1) + s i * A i + -1)) from rfl, ← Matrix.mul_assoc,
    ← Matrix.add_mul]
  have hn := hnn i
  generalize A (i + 1) * s (i + 1) + s i * A i = X at hn ⊢
  calc X * (1 + -(X + -1)) = 1 + -((X + -1) * (X + -1)) := by noncomm_ring
    _ = 1 := by rw [hn, neg_zero, add_zero]

end Cone

section Parity

variable {Λ : Type*} [Ring Λ] {K : Type} [Field K] {k : ℕ} {c : Fin k → Bool}
  {Φ : Λ →+* Matrix (Fin k) (Fin k) GaussianInt}

/-- The colour of an index of a matrix of blocks. -/
def blockColour (c : Fin k → Bool) (n : ℕ) (x : Fin (n * k)) : Bool :=
  c (finProdFinEquiv.symm x).2

/-- A matrix of parity triangular blocks is parity triangular. -/
theorem isParityTriangular_blockMatrix (hΦ : ∀ x, IsParityTriangular c c (Φ x)) {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) Λ) :
    IsParityTriangular (blockColour c a) (blockColour c b) (blockMatrix Φ A) :=
  ⟨fun _ _ => (hΦ _).dvd _ _, fun _ _ => (hΦ _).even _ _⟩

/-- The colours of the mapping cone. -/
def coneColour {N N' : ℕ → ℕ} (col : ∀ i, Fin (N i) → Bool) (col' : ∀ i, Fin (N' i) → Bool) :
    ∀ i, Fin (N i + shiftRank N' i) → Bool
  | 0 => Sum.elim (col 0) Fin.elim0 ∘ finSumFinEquiv.symm
  | i + 1 => Sum.elim (col (i + 1)) (col' i) ∘ finSumFinEquiv.symm

/-- A multiple by `(-1)^i` of a parity triangular matrix is parity triangular. -/
theorem IsParityTriangular.neg_one_pow_smul {α β : Type*} {p : α → Bool} {q : β → Bool}
    {A : Matrix α β GaussianInt} (hA : IsParityTriangular p q A) (i : ℕ) :
    IsParityTriangular p q ((-1 : GaussianInt) ^ i • A) := by
  rcases neg_one_pow_eq_or GaussianInt i with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [neg_one_smul]
    exact hA.neg

/-- A block matrix of parity triangular blocks is parity triangular. -/
theorem IsParityTriangular.fromBlocks {α β γ δ : Type*} {p : α → Bool} {q : β → Bool}
    {r : γ → Bool} {t : δ → Bool} {A : Matrix α β GaussianInt} {B : Matrix α δ GaussianInt}
    {C : Matrix γ β GaussianInt} {D : Matrix γ δ GaussianInt} (hA : IsParityTriangular p q A)
    (hB : IsParityTriangular p t B) (hC : IsParityTriangular r q C)
    (hD : IsParityTriangular r t D) :
    IsParityTriangular (Sum.elim p r) (Sum.elim q t) (Matrix.fromBlocks A B C D) := by
  rw [← Matrix.fromRows_fromCols_eq_fromBlocks]
  exact (hA.fromCols hB).fromRows (hC.fromCols hD)

/-- A matrix with an empty index type is parity triangular. -/
theorem IsParityTriangular.of_isEmpty_right {α β : Type*} [IsEmpty β] {p : α → Bool}
    {q : β → Bool} (A : Matrix α β GaussianInt) : IsParityTriangular p q A :=
  ⟨fun _ b => isEmptyElim b, fun _ b => isEmptyElim b⟩

/-- A matrix without rows is parity triangular. -/
theorem IsParityTriangular.of_isEmpty_left {α β : Type*} [IsEmpty α] {p : α → Bool}
    {q : β → Bool} (A : Matrix α β GaussianInt) : IsParityTriangular p q A :=
  ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩

/-- **Invariance of the torsion under homotopy equivalences with parity triangular matrices.** -/
theorem exists_torsion_eq_or_neg_of_isParityTriangular (φ : GaussianInt →+* K) {N N' : ℕ → ℕ}
    {M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) GaussianInt}
    {M' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) GaussianInt}
    (hM : ∀ i, M i * M (i + 1) = 0) (hM' : ∀ i, M' i * M' (i + 1) = 0)
    {f : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) GaussianInt}
    {g : ∀ i, Matrix (Fin (N' i)) (Fin (N i)) GaussianInt}
    {H : ∀ i, Matrix (Fin (N (i + 1))) (Fin (N i)) GaussianInt}
    {H' : ∀ i, Matrix (Fin (N' (i + 1))) (Fin (N' i)) GaussianInt}
    (hf : ∀ i, M i * f (i + 1) = f i * M' i) (hg : ∀ i, M' i * g (i + 1) = g i * M i)
    (hH0 : M 0 * H 0 = 1 - f 0 * g 0)
    (hH : ∀ i, M (i + 1) * H (i + 1) + H i * M i = 1 - f (i + 1) * g (i + 1))
    (hH'0 : M' 0 * H' 0 = 1 - g 0 * f 0)
    (hH' : ∀ i, M' (i + 1) * H' (i + 1) + H' i * M' i = 1 - g (i + 1) * f (i + 1))
    (col : ∀ i, Fin (N i) → Bool) (col' : ∀ i, Fin (N' i) → Bool)
    (pM : ∀ i, IsParityTriangular (col i) (col (i + 1)) (M i))
    (pM' : ∀ i, IsParityTriangular (col' i) (col' (i + 1)) (M' i))
    (pf : ∀ i, IsParityTriangular (col i) (col' i) (f i))
    (pg : ∀ i, IsParityTriangular (col' i) (col i) (g i))
    (pH : ∀ i, IsParityTriangular (col (i + 1)) (col i) (H i))
    (pH' : ∀ i, IsParityTriangular (col' (i + 1)) (col' i) (H' i))
    (hfK : ∀ i, (M i).map φ * (f (i + 1)).map φ = (f i).map φ * (M' i).map φ)
    {k : ℕ → ℕ}
    (h' : ∀ i, Module.Basis (Fin (k i)) K ((matrixComplex (fun i => (M' i).map φ)
      (map_mul_map_eq_zero φ hM')).homology i))
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ∃ h : ∀ i, Module.Basis (Fin (k i)) K ((matrixComplex (fun i => (M i).map φ)
        (map_mul_map_eq_zero φ hM)).homology i),
      (∀ i j, h i j = (HomologicalComplex.homologyMap
        (matrixChainMap (fun i => (M i).map φ) (map_mul_map_eq_zero φ hM)
          (fun i => (M' i).map φ) (map_mul_map_eq_zero φ hM') (fun i => (f i).map φ) hfK) i).hom
          (h' i j)) ∧
      (torsion _ (matrixBasis (fun i => (M i).map φ) (map_mul_map_eq_zero φ hM)
          fun _ => Equiv.refl _) h =
          torsion _ (matrixBasis (fun i => (M' i).map φ) (map_mul_map_eq_zero φ hM')
            fun _ => Equiv.refl _) h' ∨
        torsion _ (matrixBasis (fun i => (M i).map φ) (map_mul_map_eq_zero φ hM)
          fun _ => Equiv.refl _) h =
          -torsion _ (matrixBasis (fun i => (M' i).map φ) (map_mul_map_eq_zero φ hM')
            fun _ => Equiv.refl _) h') := by
  obtain ⟨hs0, hs⟩ := coneContraction_spec hM hM' hf hg hH0 hH hH'0 hH'
  have hA := coneMatrix_mul M M' f hM hM' hf
  have pA : ∀ i, IsParityTriangular (coneColour col col' i) (coneColour col col' (i + 1))
      (coneMatrix M M' f i) := fun i => match i with
    | 0 => ((pM 0).fromBlocks ((pf 0).neg_one_pow_smul 0) (.of_isEmpty_left _)
        (.of_isEmpty_left _)).submatrix _ _
    | i + 1 => ((pM (i + 1)).fromBlocks ((pf (i + 1)).neg_one_pow_smul (i + 1)) .zero
        (pM' i)).submatrix _ _
  have ps : ∀ i, IsParityTriangular (coneColour col col' (i + 1)) (coneColour col col' i)
      (preContraction g H H' i) := fun i => match i with
    | 0 => ((pH 0).fromBlocks .zero ((pg 0).neg_one_pow_smul 0)
        (.of_isEmpty_right _)).submatrix _ _
    | i + 1 => ((pH (i + 1)).fromBlocks .zero ((pg (i + 1)).neg_one_pow_smul (i + 1))
        (pH' i)).submatrix _ _
  have pS : ∀ i, IsParityTriangular (coneColour col col' (i + 1)) (coneColour col col' i)
      (coneContraction M M' f g H H' i) := fun i => match i with
    | 0 => ps 0
    | i + 1 => (ps (i + 1)).mul (IsParityTriangular.one.add
        ((((pA (i + 1)).mul (ps (i + 1))).add ((ps i).mul (pA i))).add
          IsParityTriangular.one.neg).neg)
  have hmc : ∀ i, m + 1 < i → IsEmpty (Fin (N i + shiftRank N' i)) := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have h1 := hm (i + 1) (by omega)
      have h2 := hm' i (by omega)
      rw [show N (i + 1) + shiftRank N' (i + 1) = 0 by show N (i + 1) + N' i = 0; omega]
      infer_instance
  have hcone : (fun i => (coneMatrix M M' f i).map φ) =
      coneMatrix (fun i => (M i).map φ) (fun i => (M' i).map φ) (fun i => (f i).map φ) :=
    funext (coneMatrix_map M M' f φ)
  have hA0 : (coneMatrix M M' f 0).map φ * (coneContraction M M' f g H H' 0).map φ = 1 := by
    rw [← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hA1 : ∀ i, (coneMatrix M M' f (i + 1)).map φ *
      (coneContraction M M' f g H H' (i + 1)).map φ +
      (coneContraction M M' f g H H' i).map φ * (coneMatrix M M' f i).map φ = 1 := fun i => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), hs i,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hac := acyclic_matrixComplex_of_contraction _ (map_mul_map_eq_zero φ hA)
    (fun i => (coneContraction M M' f g H H' i).map φ) hA0 hA1
  have hτ := acyclicTorsion_eq_one_or_neg_one_of_isParityTriangular φ (coneMatrix M M' f) hA _
    hs0 hs (coneColour col col') pA pS (m + 1) hmc fun _ => Equiv.refl _
  have htransfer : ∀ (X Y : ∀ i, Matrix (Fin (N i + shiftRank N' i))
      (Fin (N (i + 1) + shiftRank N' (i + 1))) K) (hX : ∀ i, X i * X (i + 1) = 0)
      (hY : ∀ i, Y i * Y (i + 1) = 0), X = Y →
      ((matrixComplex X hX).Acyclic → (matrixComplex Y hY).Acyclic) ∧
      acyclicTorsion (matrixComplex X hX) (matrixBasis X hX fun _ => Equiv.refl _) =
        acyclicTorsion (matrixComplex Y hY) (matrixBasis Y hY fun _ => Equiv.refl _) := by
    rintro X Y hX hY rfl
    exact ⟨id, rfl⟩
  have htr := htransfer _ _ (map_mul_map_eq_zero φ hA)
    (coneMatrix_mul _ _ _ (map_mul_map_eq_zero φ hM) (map_mul_map_eq_zero φ hM') hfK) hcone
  obtain ⟨h, hh, ν, hν⟩ := exists_torsion_eq_acyclicTorsion_coneMatrix_mul
    (fun i => (M i).map φ) (map_mul_map_eq_zero φ hM) (fun i => (M' i).map φ)
    (map_mul_map_eq_zero φ hM') (fun i => (f i).map φ) hfK (htr.1 hac) h' m hm hm'
  refine ⟨h, hh, ?_⟩
  rw [hν, ← htr.2]
  rcases hτ with hu | hu <;> rw [hu] <;> rcases neg_one_pow_eq_or K ν with hn | hn <;>
    rw [hn] <;> simp

/-- The blocks of a chain map over `Λ` form a chain map after a change of scalars. -/
theorem map_blockMatrix_comm (φ : GaussianInt →+* K) {a b a' b' : ℕ}
    {A : Matrix (Fin a) (Fin b) Λ} {A' : Matrix (Fin a') (Fin b') Λ}
    {f : Matrix (Fin a) (Fin a') Λ} {f' : Matrix (Fin b) (Fin b') Λ} (h : A * f' = f * A') :
    (blockMatrix Φ A).map φ * (blockMatrix Φ f').map φ =
      (blockMatrix Φ f).map φ * (blockMatrix Φ A').map φ := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← blockMatrix_mul, ← blockMatrix_mul, h]

/-- **The torsion does not depend on the exact augmented complex.**  Let `D` and `D'` be exact
augmented complexes over `Λ` and `f` a chain map that keeps the augmentation. After a change to
parity triangular blocks of Gaussian integers and to a field, `f` carries every basis of the
homology of `D'` to one of `D` with the same torsion up to sign. -/
theorem exists_torsion_eq_or_neg_of_isAugmentedExact (hΦ : ∀ x, IsParityTriangular c c (Φ x))
    (φ : GaussianInt →+* K) (ε : Λ →+* ℤ) {N N' : ℕ → ℕ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N (n + 1))) Λ}
    {D' : ∀ n, Matrix (Fin (N' n)) (Fin (N' (n + 1))) Λ}
    (hD : IsAugmentedExact ε D) (hD' : IsAugmentedExact ε D')
    (f : ∀ n, Matrix (Fin (N n)) (Fin (N' n)) Λ) (hf : ∀ n, D n * f (n + 1) = f n * D' n)
    (hf0 : ∀ q, ∑ p, ε (f 0 p q) = 1) {d : ℕ → ℕ}
    (h' : ∀ i, Module.Basis (Fin (d i)) K ((matrixComplex (fun i => (blockMatrix Φ (D' i)).map φ)
      (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD'.mul_succ))).homology i))
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ∃ h : ∀ i, Module.Basis (Fin (d i)) K ((matrixComplex (fun i => (blockMatrix Φ (D i)).map φ)
        (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD.mul_succ))).homology i),
      (∀ i j, h i j = (HomologicalComplex.homologyMap
        (matrixChainMap (fun i => (blockMatrix Φ (D i)).map φ)
          (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD.mul_succ))
          (fun i => (blockMatrix Φ (D' i)).map φ)
          (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD'.mul_succ))
          (fun i => (blockMatrix Φ (f i)).map φ) fun i => map_blockMatrix_comm φ (hf i)) i).hom
          (h' i j)) ∧
      (torsion _ (matrixBasis (fun i => (blockMatrix Φ (D i)).map φ)
          (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD.mul_succ)) fun _ => Equiv.refl _) h =
          torsion _ (matrixBasis (fun i => (blockMatrix Φ (D' i)).map φ)
            (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD'.mul_succ))
            fun _ => Equiv.refl _) h' ∨
        torsion _ (matrixBasis (fun i => (blockMatrix Φ (D i)).map φ)
          (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD.mul_succ)) fun _ => Equiv.refl _) h =
          -torsion _ (matrixBasis (fun i => (blockMatrix Φ (D' i)).map φ)
            (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Φ hD'.mul_succ))
            fun _ => Equiv.refl _) h') := by
  obtain ⟨g, hg, hg0⟩ := exists_augmented_chainMap ε hD' hD.mul_succ hD.aug_column
  have hone : ∀ {a : ℕ} (q : Fin a), ∑ p, ε ((1 : Matrix (Fin a) (Fin a) Λ) p q) = 1 :=
    fun q => by simp [Matrix.one_apply, apply_ite ε]
  obtain ⟨H, hH0, hH⟩ := exists_augmented_homotopy ε hD hD.mul_succ (fun _ => 1)
    (fun n => f n * g n) (fun n => by rw [Matrix.mul_one, Matrix.one_mul])
    (fun n => by rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, hg, Matrix.mul_assoc])
    (fun q => by simp [sum_map_mul_apply, hone, hf0, hg0])
  obtain ⟨H', hH'0, hH'⟩ := exists_augmented_homotopy ε hD' hD'.mul_succ (fun _ => 1)
    (fun n => g n * f n) (fun n => by rw [Matrix.mul_one, Matrix.one_mul])
    (fun n => by rw [← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, Matrix.mul_assoc])
    (fun q => by simp [sum_map_mul_apply, hone, hf0, hg0])
  refine exists_torsion_eq_or_neg_of_isParityTriangular φ
    (g := fun n => blockMatrix Φ (g n)) (H := fun n => blockMatrix Φ (H n))
    (H' := fun n => blockMatrix Φ (H' n))
    (blockMatrix_mul_eq_zero Φ hD.mul_succ) (blockMatrix_mul_eq_zero Φ hD'.mul_succ)
    (fun n => by rw [← blockMatrix_mul, ← blockMatrix_mul, hf])
    (fun n => by rw [← blockMatrix_mul, ← blockMatrix_mul, hg])
    ?_ ?_ ?_ ?_ (fun n => blockColour c (N n)) (fun n => blockColour c (N' n))
    (fun _ => isParityTriangular_blockMatrix hΦ _) (fun _ => isParityTriangular_blockMatrix hΦ _)
    (fun _ => isParityTriangular_blockMatrix hΦ _) (fun _ => isParityTriangular_blockMatrix hΦ _)
    (fun _ => isParityTriangular_blockMatrix hΦ _) (fun _ => isParityTriangular_blockMatrix hΦ _)
    _ h' (m) (fun i hi => by simp [hm i hi]) (fun i hi => by simp [hm' i hi])
  · rw [← blockMatrix_mul, hH0, blockMatrix_sub, blockMatrix_one, blockMatrix_mul]
  · intro n
    rw [← blockMatrix_mul, ← blockMatrix_mul, ← blockMatrix_add, hH n, blockMatrix_sub,
      blockMatrix_one, blockMatrix_mul]
  · rw [← blockMatrix_mul, hH'0, blockMatrix_sub, blockMatrix_one, blockMatrix_mul]
  · intro n
    rw [← blockMatrix_mul, ← blockMatrix_mul, ← blockMatrix_add, hH' n, blockMatrix_sub,
      blockMatrix_one, blockMatrix_mul]

end Parity

end Torsion
