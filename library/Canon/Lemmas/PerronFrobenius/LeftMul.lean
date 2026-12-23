import Canon.Lemmas.PerronFrobenius.Eigenvalue
import Canon.Lemmas.PerronFrobenius.Integer
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Largest eigenvalues of left multiplications in a ring with a `ℤ`-basis

This file imports only Mathlib and a Frobenius–Perron theorem. It contains the theory of
Frobenius–Perron dimensions in transitive `ℤ₊`-rings (Etingof–Gelaki–Nikshych–Ostrik,
Propositions 3.3.4, 3.3.6, 3.3.9 and 3.3.13 (1)) with every notion spelled out, so that it can
be used independently of other definitions.

Throughout, `A` is a ring with a `ℤ`-basis `b` indexed by a finite type.  For `x : A` the number
`sSup {r | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}` is the
supremum of the eigenvalues `≥ 0` of left multiplication by `x` on `ℝ ⊗ A`.

## Matrices

* `ZPlusRingB.leftMulReal b`, `ZPlusRingB.rightMulReal b`: left and right multiplication as real
  matrices; they commute.
* `ZPlusRingB.sSup_eigenvalues_mul_eq_perronRoot`: if the matrix of left multiplication by `x`
  has entries `≥ 0`, the supremum above is the Perron root of that matrix.
* `ZPlusRingB.isGreatest_eigenvalues_mul`: in that case the supremum is attained, so it is the
  largest eigenvalue `≥ 0`.
* `ZPlusRingB.sSup_eigenvalues_mul_eq_of_pos_left`: it equals `r` as soon as a vector with
  entries `> 0` is a left eigenvector of eigenvalue `r` of the matrix.

## Perron maps

The namespace `ZPlusRingB.PerronMap` holds the results on an additive map `D : A →+ ℝ` whose
value at each basis element `b i` is the supremum above for `x = b i` (hypothesis `hD`), under
the hypotheses `hb` (the products `b i * b j` have coordinates `≥ 0`) and `ht` (transitivity:
for all `x`, `z` some `b x * b y` and some `b y * b x` have a nonzero coordinate at `z`):
`map_mul`, `map_one`, `ringHom`, `basis_pos`, `one_le_basis`, `isIntegral`,
`norm_le_basis_of_aeval_minpoly`, `exists_regular_vector`, `regular_vector_unique`,
`eq_of_ringHom_pos`, `eq_of_ringHom_nonneg`, `eq_sSup_of_nonneg`, `antiHom`, `comp_ringHom`,
`map_regular_vector` (Proposition 3.3.13 (2), with `ZPlusRingB.homMatrixReal`, the real matrix
of a ring homomorphism in two bases).

## Idempotents, nilpotents and matrix units

* `ZPlusRingB.sSup_eigenvalues_mul_eq_zero_of_isNilpotent`,
  `ZPlusRingB.sSup_eigenvalues_mul_eq_one_of_isIdempotentElem`: the supremum above for a nilpotent
  and for an idempotent element.
* `ZPlusRingB.not_map_mul_stdBasis`, `ZPlusRingB.not_transitive_stdBasis`: the ring of integer
  matrices of size at least `2` with its basis of matrix units (Remark 3.3.7) is not
  transitive, and the additive extension of the largest eigenvalues of its basis elements is
  not multiplicative.
-/

open Module Matrix
open scoped TensorProduct

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

section Matrices

variable [Fintype ι] [DecidableEq ι]

/-- Left multiplication in a ring with a finite `ℤ`-basis, as a ring homomorphism to real
matrices: the entry `(k, j)` of the matrix of `x` is the coordinate at `k` of `x * b j`. -/
noncomputable def leftMulReal (b : Basis ι ℤ A) : A →+* Matrix ι ι ℝ :=
  (Int.castRingHom ℝ).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom

/-- The entries of the real matrix of left multiplication. -/
theorem leftMulReal_apply (b : Basis ι ℤ A) (x : A) (k j : ι) :
    leftMulReal b x k j = (b.repr (x * b j) k : ℝ) := by
  simp [leftMulReal, Algebra.leftMulMatrix_eq_repr_mul]

/-- The real matrix of left multiplication is the integer matrix of left multiplication with its
entries cast to the reals. -/
theorem leftMulReal_eq_map_leftMulMatrix (b : Basis ι ℤ A) (x : A) :
    leftMulReal b x = (Algebra.leftMulMatrix b x).map (Int.castRingHom ℝ) :=
  rfl

/-- The matrix of the base change to `ℝ` of left multiplication by `x`, in the basis induced by
`b`, is `leftMulReal b x`. -/
theorem toMatrix_baseChange_mul (b : Basis ι ℤ A) (x : A) :
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℝ b) (Algebra.TensorProduct.basis ℝ b)
      ((LinearMap.mul ℤ A x).baseChange ℝ) = leftMulReal b x := by
  rw [LinearMap.toMatrix_baseChange]
  ext k j
  simp [leftMulReal, Algebra.leftMulMatrix_eq_repr_mul, LinearMap.toMatrix_apply]

/-- Right multiplication in a ring with a finite `ℤ`-basis, as a real matrix: the entry `(k, j)`
of the matrix of `y` is the coordinate at `k` of `b j * y`. -/
noncomputable def rightMulReal (b : Basis ι ℤ A) (y : A) : Matrix ι ι ℝ :=
  (LinearMap.toMatrix b b (LinearMap.mulRight ℤ y)).map (Int.castRingHom ℝ)

/-- The entries of the real matrix of right multiplication. -/
theorem rightMulReal_apply (b : Basis ι ℤ A) (y : A) (k j : ι) :
    rightMulReal b y k j = (b.repr (b j * y) k : ℝ) := by
  simp [rightMulReal, LinearMap.toMatrix_apply]

/-- The real matrix of left multiplication is the matrix of the linear map `LinearMap.mulLeft`
with its entries cast to the reals. -/
theorem leftMulReal_eq_map (b : Basis ι ℤ A) (x : A) :
    leftMulReal b x = (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ x)).map (Int.castRingHom ℝ) := by
  ext k j
  simp [leftMulReal_apply, Algebra.leftMulMatrix_eq_repr_mul]

/-- Left and right multiplications commute: so do their real matrices. -/
theorem leftMulReal_mul_rightMulReal (b : Basis ι ℤ A) (x y : A) :
    leftMulReal b x * rightMulReal b y = rightMulReal b y * leftMulReal b x := by
  rw [leftMulReal_eq_map, rightMulReal, ← Matrix.map_mul, ← Matrix.map_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 2
  ext z
  simp [mul_assoc]

/-- The matrix of right multiplication by `1` is the identity matrix. -/
theorem rightMulReal_one (b : Basis ι ℤ A) : rightMulReal b 1 = 1 := by
  ext k j
  simp [rightMulReal_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- The matrix of right multiplication by a sum is the sum of the matrices. -/
theorem rightMulReal_add (b : Basis ι ℤ A) (y z : A) :
    rightMulReal b (y + z) = rightMulReal b y + rightMulReal b z := by
  ext k j
  simp [rightMulReal_apply, mul_add]

/-- The matrix of right multiplication by a product is the product of the matrices in the
opposite order. -/
theorem rightMulReal_mul (b : Basis ι ℤ A) (y z : A) :
    rightMulReal b (y * z) = rightMulReal b z * rightMulReal b y := by
  rw [rightMulReal, rightMulReal, rightMulReal, ← Matrix.map_mul, ← LinearMap.toMatrix_comp,
    LinearMap.mulRight_mul]

/-- For an element `x` of a ring with a finite nonempty `ℤ`-basis whose products `x * b j` have
coordinates `≥ 0`, the supremum of the eigenvalues `≥ 0` of left multiplication by `x` on
`ℝ ⊗ A` is the Perron root of the real matrix of left multiplication by `x`. -/
theorem sSup_eigenvalues_mul_eq_perronRoot [Nonempty ι] (b : Basis ι ℤ A) (x : A)
    (hx : ∀ j k, 0 ≤ b.repr (x * b j) k) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}
      = PerronFrobenius.perronRoot (leftMulReal b x) := by
  rw [PerronFrobenius.sSup_eigenvalues_eq_perronRoot (Algebra.TensorProduct.basis ℝ b)
    ((LinearMap.mul ℤ A x).baseChange ℝ), toMatrix_baseChange_mul]
  intro k j
  rw [toMatrix_baseChange_mul, leftMulReal_apply]
  exact_mod_cast hx j k

/-- **The largest eigenvalue exists.**  For an element `x` of a ring with a finite nonempty
`ℤ`-basis whose products `x * b j` have coordinates `≥ 0`, the set of the eigenvalues `≥ 0` of
left multiplication by `x` on `ℝ ⊗ A` has a greatest element, which is therefore its
supremum. -/
theorem isGreatest_eigenvalues_mul [Nonempty ι] (b : Basis ι ℤ A) (x : A)
    (hx : ∀ j k, 0 ≤ b.repr (x * b j) k) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}
      (sSup {r : ℝ | 0 ≤ r ∧
        Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}) := by
  have h := PerronFrobenius.isGreatest_eigenvalues (Algebra.TensorProduct.basis ℝ b)
    ((LinearMap.mul ℤ A x).baseChange ℝ) (fun k j => by
      rw [toMatrix_baseChange_mul, leftMulReal_apply]
      exact_mod_cast hx j k)
  rw [h.csSup_eq]
  exact h

end Matrices

section Computing

/-- **Computing lemma, left eigenvector.**  Let `x` be an element of a ring with a finite
nonempty `ℤ`-basis `b` whose products `x * b j` have coordinates `≥ 0`, and `d` a function on
the index set with values `> 0` such that `∑ k, (b.repr (x * b j) k) * d k = r * d j` for all
`j`.  Then `r` is the supremum of the eigenvalues `≥ 0` of left multiplication by `x` on
`ℝ ⊗ A`. -/
theorem sSup_eigenvalues_mul_eq_of_pos_left [Fintype ι] [Nonempty ι] (b : Basis ι ℤ A) (x : A)
    (hx : ∀ j k, 0 ≤ b.repr (x * b j) k) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (r : ℝ)
    (h : ∀ j, ∑ k, (b.repr (x * b j) k : ℝ) * d k = r * d j) :
    sSup {s : ℝ | 0 ≤ s ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) s}
      = r := by
  classical
  have hnn : ∀ k j, 0 ≤ leftMulReal b x k j := fun k j => by
    rw [leftMulReal_apply]
    exact_mod_cast hx j k
  rw [sSup_eigenvalues_mul_eq_perronRoot b x hx, ← PerronFrobenius.perronRoot_transpose hnn]
  symm
  refine PerronFrobenius.eq_perronRoot_of_pos_eigenvector (fun k j => hnn j k) hd ?_
  funext j
  simp only [Matrix.mulVec, dotProduct, leftMulReal_apply, Pi.smul_apply, smul_eq_mul]
  exact h j

/-- Two additive maps from a ring with a `ℤ`-basis to the reals that agree on the basis are
equal. -/
theorem addMonoidHom_ext_basis (b : Basis ι ℤ A) {f g : A →+ ℝ} (h : ∀ i, f (b i) = g (b i))
    (x : A) : f x = g x := by
  have : f.toIntLinearMap = g.toIntLinearMap := b.ext fun i => h i
  exact congrArg (fun F : A →ₗ[ℤ] ℝ => F x) this

/-- A ring homomorphism to the reals is determined on a finite basis:
`∑ k, (b.repr z k) * χ (b k) = χ z`. -/
theorem sum_repr_mul_map [Fintype ι] (b : Basis ι ℤ A) (χ : A →+* ℝ) (z : A) :
    ∑ k, (b.repr z k : ℝ) * χ (b k) = χ z := by
  conv_rhs => rw [← b.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul, map_mul χ, map_intCast χ]

/-- A ring homomorphism to the reals is compatible with the structure constants of a finite
basis: `∑ k, c i j k * χ (b k) = χ (b i) * χ (b j)`. -/
theorem sum_repr_mul_ringHom [Fintype ι] (b : Basis ι ℤ A) (χ : A →+* ℝ) (i j : ι) :
    ∑ k, (b.repr (b i * b j) k : ℝ) * χ (b k) = χ (b i) * χ (b j) := by
  rw [sum_repr_mul_map, map_mul]

/-- A ring with an empty `ℤ`-basis is trivial. -/
theorem subsingleton_of_isEmpty [IsEmpty ι] (b : Basis ι ℤ A) : Subsingleton A :=
  b.repr.toEquiv.subsingleton

/-- The matrix of left multiplication by an element with coordinates `≥ 0`, in a finite basis
whose products have coordinates `≥ 0`, has entries `≥ 0`. -/
theorem repr_mul_basis_nonneg [Finite ι] (b : Basis ι ℤ A)
    (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) (j k : ι) :
    0 ≤ b.repr (x * b j) k := by
  classical
  cases nonempty_fintype ι
  conv_rhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (hx i) (hb i j k)

end Computing

namespace PerronMap

section Basis

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})

include hb hD

/-- **Computing lemma.**  Let `b` be a finite basis whose products have coordinates `≥ 0`, `D` an
additive map whose value at each `b i` is the largest eigenvalue `≥ 0` of left multiplication by
`b i`, and `d` a function with values `> 0` such that `∑ k, c i j k * d k = d i * d j`, where
`c i j k` is the coordinate at `k` of `b i * b j`.  Then `D (b i) = d i`. -/
theorem basis_eq_of_pos [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ∑ k, (b.repr (b i * b j) k : ℝ) * d k = d i * d j) (i : ι) : D (b i) = d i := by
  have : Nonempty ι := ⟨i⟩
  rw [hD i]
  exact sSup_eigenvalues_mul_eq_of_pos_left b (b i) (fun j k => hb i j k) d hd (d i) (h i)

/-- **A positive character is the Perron map.**  Let `b` be a finite basis whose products have
coordinates `≥ 0` and `D` an additive map whose value at each `b i` is the largest eigenvalue
`≥ 0` of left multiplication by `b i`.  If `χ : A →+* ℝ` is a ring homomorphism with
`χ (b i) > 0` for all `i`, then `D x = χ x` for every `x`. -/
theorem eq_of_ringHom_pos [Finite ι] (χ : A →+* ℝ) (hχ : ∀ i, 0 < χ (b i)) (x : A) :
    D x = χ x := by
  cases nonempty_fintype ι
  refine addMonoidHom_ext_basis b (g := χ.toAddMonoidHom) (fun i => ?_) x
  exact basis_eq_of_pos b hb D hD (fun i => χ (b i)) hχ (sum_repr_mul_ringHom b χ) i

/-- The value of the Perron map at a basis element is the Perron root of the integer matrix of
its left multiplication. -/
theorem basis_eq_perronRoot [Fintype ι] [DecidableEq ι] (i : ι) :
    D (b i)
      = PerronFrobenius.perronRoot ((Algebra.leftMulMatrix b (b i)).map (Int.castRingHom ℝ)) := by
  have : Nonempty ι := ⟨i⟩
  rw [hD i, sSup_eigenvalues_mul_eq_perronRoot b (b i) (fun j k => hb i j k),
    leftMulReal_eq_map_leftMulMatrix]

/-- The value of the Perron map at a basis element is an algebraic integer. -/
theorem isIntegral_basis [Finite ι] (i : ι) : IsIntegral ℤ (D (b i)) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  rw [basis_eq_perronRoot b hb D hD i]
  refine PerronFrobenius.isIntegral_perronRoot _ fun k j => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact hb i j k

/-- **The value of the Perron map at a basis element dominates its conjugates**: every complex
root of the minimal polynomial over `ℤ` of `D (b i)` has norm at most `D (b i)`. -/
theorem norm_le_basis_of_aeval_minpoly [Finite ι] (i : ι) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (D (b i))) = 0) : ‖z‖ ≤ D (b i) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  rw [basis_eq_perronRoot b hb D hD i] at hz ⊢
  refine PerronFrobenius.norm_le_perronRoot_of_aeval_minpoly _ (fun k j => ?_) hz
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact hb i j k

end Basis

section Transitive

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k)
  (ht : ∀ x z : ι, (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0)

include hb

/-- The matrix of left multiplication by a basis element has entries `≥ 0`. -/
theorem leftMulReal_basis_nonneg [Fintype ι] [DecidableEq ι] (i k j : ι) :
    0 ≤ leftMulReal b (b i) k j := by
  rw [leftMulReal_apply]
  exact_mod_cast hb i j k

/-- The matrix of right multiplication by a basis element has entries `≥ 0`. -/
theorem rightMulReal_basis_nonneg [Fintype ι] [DecidableEq ι] (i k j : ι) :
    0 ≤ rightMulReal b (b i) k j := by
  rw [rightMulReal_apply]
  exact_mod_cast hb j i k

include ht

/-- In a transitive ring, the matrix of right multiplication by the sum of the basis elements
has entries `> 0`. -/
theorem rightMulReal_sum_pos [Fintype ι] [DecidableEq ι] (k j : ι) :
    0 < rightMulReal b (∑ i, b i) k j := by
  rw [rightMulReal_apply, Finset.mul_sum, map_sum]
  obtain ⟨y, hy⟩ := (ht j k).1
  have h : (0 : ℤ) < (∑ i, b.repr (b j * b i)) k := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun i _ => hb j i k)
      ⟨y, Finset.mem_univ y, lt_of_le_of_ne (hb j y k) (Ne.symm hy)⟩
  exact_mod_cast h

/-- In a transitive ring, the matrix of left multiplication by the sum of the basis elements has
entries `> 0`. -/
theorem leftMulReal_sum_pos [Fintype ι] [DecidableEq ι] (k j : ι) :
    0 < leftMulReal b (∑ i, b i) k j := by
  rw [leftMulReal_apply, Finset.sum_mul, map_sum]
  obtain ⟨y, hy⟩ := (ht j k).2
  have h : (0 : ℤ) < (∑ i, b.repr (b i * b j)) k := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun i _ => hb i j k)
      ⟨y, Finset.mem_univ y, lt_of_le_of_ne (hb y j k) (Ne.symm hy)⟩
  exact_mod_cast h

/-- **Existence of the dimension character.**  Let `b` be a finite nonempty basis of a ring `A`
whose products have coordinates `≥ 0` and which is transitive.  There are a vector `r` with
entries `> 0` and sum `1` and a ring homomorphism `χ : A →+* ℝ` with `χ (b i) > 0` such that
left multiplication by every `x` sends `r` to `χ x • r`. -/
theorem exists_pos_vector_ringHom [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ (r : ι → ℝ) (χ : A →+* ℝ), (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧ (∀ i, 0 < χ (b i)) ∧
      ∀ x, leftMulReal b x *ᵥ r = χ x • r := by
  set M := rightMulReal b (∑ i, b i) with hM
  have hMpos : ∀ k j, 0 < M k j := rightMulReal_sum_pos b hb ht
  obtain ⟨r, hr, hrpos, hreq, -⟩ := PerronFrobenius.exists_pos_eigenvector hMpos
  have hrsum : ∑ i, r i = 1 := hr.2
  set d : A → ℝ := fun x => ∑ i, (leftMulReal b x *ᵥ r) i with hd
  have key : ∀ x, leftMulReal b x *ᵥ r = d x • r := by
    intro x
    have h1 : M *ᵥ (leftMulReal b x *ᵥ r)
        = PerronFrobenius.perronRoot M • (leftMulReal b x *ᵥ r) := by
      rw [Matrix.mulVec_mulVec, hM, ← leftMulReal_mul_rightMulReal, ← Matrix.mulVec_mulVec,
        ← hM, hreq, Matrix.mulVec_smul]
    obtain ⟨c, hc⟩ := PerronFrobenius.eigenvector_unique hMpos hrpos hreq h1
    have hdc : d x = c := by
      simp only [hd, hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrsum, mul_one]
    rw [hdc, hc]
  have hd1 : d 1 = 1 := by
    simp only [hd, map_one, Matrix.one_mulVec, hrsum]
  have hdmul : ∀ x y, d (x * y) = d x * d y := by
    intro x y
    have h2 : leftMulReal b (x * y) *ᵥ r = (d x * d y) • r := by
      rw [map_mul, ← Matrix.mulVec_mulVec, key y, Matrix.mulVec_smul, key x, smul_smul, mul_comm]
    have h3 := key (x * y)
    rw [h2] at h3
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h4 := congrFun h3 i
    simp only [Pi.smul_apply, smul_eq_mul] at h4
    exact (mul_right_cancel₀ (hrpos i).ne' h4).symm
  have hdadd : ∀ x y, d (x + y) = d x + d y := by
    intro x y
    simp only [hd, map_add, Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib]
  have hd0 : d 0 = 0 := by
    simp only [hd, map_zero, Matrix.zero_mulVec, Pi.zero_apply, Finset.sum_const_zero]
  let χ : A →+* ℝ :=
    { toFun := d
      map_one' := hd1
      map_mul' := hdmul
      map_zero' := hd0
      map_add' := hdadd }
  refine ⟨r, χ, hrpos, hrsum, fun i => ?_, key⟩
  change 0 < d (b i)
  obtain ⟨k⟩ := ‹Nonempty ι›
  obtain ⟨y, hy⟩ := (ht i k).1
  have hpos : 0 < (leftMulReal b (b i) *ᵥ r) k := by
    simp only [Matrix.mulVec, dotProduct]
    have hyk : 0 < leftMulReal b (b i) k y := by
      rw [leftMulReal_apply]
      exact_mod_cast lt_of_le_of_ne (hb i y k) (Ne.symm hy)
    calc 0 < leftMulReal b (b i) k y * r y := mul_pos hyk (hrpos y)
      _ ≤ ∑ j, leftMulReal b (b i) k j * r j :=
          Finset.single_le_sum (f := fun j => leftMulReal b (b i) k j * r j)
            (fun j _ => mul_nonneg (leftMulReal_basis_nonneg b hb i k j) (hrpos j).le)
            (Finset.mem_univ y)
  rw [key (b i)] at hpos
  simp only [Pi.smul_apply, smul_eq_mul] at hpos
  exact pos_of_mul_pos_left hpos (hrpos k).le

/-- **Uniqueness of the regular vector.**  In a transitive ring, let `r` be a vector with
entries `> 0` that left multiplication by the sum of the basis elements multiplies by `μ`.  Then
every vector `w` with the same property is a multiple of `r`. -/
theorem regular_vector_unique [Fintype ι] [DecidableEq ι] {r w : ι → ℝ} {μ : ℝ}
    (hr : ∀ i, 0 < r i) (hreq : leftMulReal b (∑ i, b i) *ᵥ r = μ • r)
    (hweq : leftMulReal b (∑ i, b i) *ᵥ w = μ • w) : ∃ c : ℝ, w = c • r :=
  PerronFrobenius.eigenvector_unique (fun k j => leftMulReal_sum_pos b hb ht k j) hr hreq hweq

variable (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})

include hD

/-- In a transitive ring there is a vector `r` with entries `> 0` and sum `1` which left
multiplication by every `x` multiplies by `D x`. -/
theorem exists_pos_vector [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧ ∀ x, leftMulReal b x *ᵥ r = D x • r := by
  obtain ⟨r, χ, hr, hsum, hχ, h⟩ := exists_pos_vector_ringHom b hb ht
  refine ⟨r, hr, hsum, fun x => ?_⟩
  rw [eq_of_ringHom_pos b hb D hD χ hχ x]
  exact h x

/-- **The Perron map is multiplicative** in a transitive ring. -/
theorem map_mul [Finite ι] (x y : A) : D (x * y) = D x * D y := by
  classical
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := subsingleton_of_isEmpty b
    rw [Subsingleton.elim (x * y) 0, Subsingleton.elim x 0, _root_.map_zero, zero_mul]
  · obtain ⟨r, χ, -, -, hχ, -⟩ := exists_pos_vector_ringHom b hb ht
    simp only [eq_of_ringHom_pos b hb D hD χ hχ, _root_.map_mul]

/-- **The Perron map sends `1` to `1`** in a transitive ring with a nonempty basis. -/
theorem map_one [Finite ι] [Nonempty ι] : D 1 = 1 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨r, χ, -, -, hχ, -⟩ := exists_pos_vector_ringHom b hb ht
  rw [eq_of_ringHom_pos b hb D hD χ hχ, _root_.map_one]

/-- The Perron map of a transitive ring with a nonempty basis, as a ring homomorphism to the
reals. -/
noncomputable def ringHom [Finite ι] [Nonempty ι] : A →+* ℝ :=
  { D with
    map_one' := map_one b hb ht D hD
    map_mul' := map_mul b hb ht D hD }

/-- The ring homomorphism `ringHom` has the values of `D`. -/
theorem ringHom_apply [Finite ι] [Nonempty ι] (x : A) : ringHom b hb ht D hD x = D x :=
  rfl

/-- **Basis elements have positive value** under the Perron map of a transitive ring. -/
theorem basis_pos [Finite ι] (i : ι) : 0 < D (b i) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  obtain ⟨r, χ, -, -, hχ, -⟩ := exists_pos_vector_ringHom b hb ht
  rw [eq_of_ringHom_pos b hb D hD χ hχ]
  exact hχ i

/-- **Basis elements have value at least `1`** under the Perron map of a transitive ring. -/
theorem one_le_basis [Finite ι] (i : ι) : 1 ≤ D (b i) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  obtain ⟨r, hr, -, h⟩ := exists_pos_vector b hb ht D hD
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨y, hy⟩ := (ht i k).1
  have hL : ∀ j, 0 ≤ leftMulReal b (b i) k j := leftMulReal_basis_nonneg b hb i k
  have h1 : (1 : ℝ) ≤ ∑ j, leftMulReal b (b i) k j := by
    have hy' : (1 : ℝ) ≤ leftMulReal b (b i) k y := by
      rw [leftMulReal_apply]
      have : (1 : ℤ) ≤ b.repr (b i * b y) k :=
        Int.add_one_le_iff.mpr (lt_of_le_of_ne (hb i y k) (Ne.symm hy))
      exact_mod_cast this
    exact hy'.trans (Finset.single_le_sum (f := fun j => leftMulReal b (b i) k j)
      (fun j _ => hL j) (Finset.mem_univ y))
  have h2 : (∑ j, leftMulReal b (b i) k j) * r k ≤ D (b i) * r k := by
    have h3 := congrFun (h (b i)) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h3
    rw [← h3, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hL j)
  exact h1.trans (le_of_mul_le_mul_right h2 (hr k))

/-- **Uniqueness of the dimension character.**  In a transitive ring, a ring homomorphism to the
reals with values `≥ 0` on the basis is the Perron map. -/
theorem eq_of_ringHom_nonneg [Finite ι] (χ : A →+* ℝ) (hχ : ∀ i, 0 ≤ χ (b i)) (x : A) :
    D x = χ x := by
  classical
  cases nonempty_fintype ι
  set N := leftMulReal b (∑ i, b i) with hN
  have hNpos : ∀ k j, 0 < Nᵀ k j := fun k j => leftMulReal_sum_pos b hb ht j k
  have hv0 : (fun k => χ (b k)) ≠ 0 := by
    intro h0
    have h1 := sum_repr_mul_map b χ 1
    have h2 : ∀ k, χ (b k) = 0 := fun k => congrFun h0 k
    simp only [h2, mul_zero, Finset.sum_const_zero, _root_.map_one] at h1
    exact zero_ne_one h1
  have heq : Nᵀ *ᵥ (fun k => χ (b k)) = χ (∑ i, b i) • fun k => χ (b k) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      hN, leftMulReal_apply]
    rw [sum_repr_mul_map b χ, _root_.map_mul]
  exact eq_of_ringHom_pos b hb D hD χ
    (PerronFrobenius.pos_of_nonneg_eigenvector hNpos hχ hv0 heq).2 x

/-- **The value of the Perron map at an element with coordinates `≥ 0`** in a transitive ring
with a nonempty basis is the largest eigenvalue `≥ 0` of its left multiplication. -/
theorem eq_sSup_of_nonneg [Finite ι] [Nonempty ι] {x : A} (hx : ∀ i, 0 ≤ b.repr x i) :
    D x = sSup {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r} := by
  classical
  cases nonempty_fintype ι
  obtain ⟨r, hr, -, h⟩ := exists_pos_vector b hb ht D hD
  have hnn : ∀ j k, 0 ≤ b.repr (x * b j) k := repr_mul_basis_nonneg b hb hx
  rw [sSup_eigenvalues_mul_eq_perronRoot b x hnn]
  refine PerronFrobenius.eq_perronRoot_of_pos_eigenvector (fun k j => ?_) hr (h x)
  rw [leftMulReal_apply]
  exact_mod_cast hnn j k

/-- **Invariance under anti-automorphisms.**  In a transitive ring, the Perron map is invariant
under every additive map `σ` that reverses products, fixes `1` and sends basis elements to basis
elements. -/
theorem antiHom [Finite ι] (σ : A →+ A) (h1 : σ 1 = 1) (hmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσ : ∀ i, ∃ j, σ (b i) = b j) (x : A) : D (σ x) = D x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := subsingleton_of_isEmpty b
    rw [Subsingleton.elim (σ x) x]
  let χ : A →+* ℝ :=
    { toFun := fun z => D (σ z)
      map_one' := by rw [h1, map_one b hb ht D hD]
      map_mul' := fun y z => by rw [hmul, map_mul b hb ht D hD, mul_comm]
      map_zero' := by rw [_root_.map_zero, _root_.map_zero]
      map_add' := fun y z => by rw [_root_.map_add, _root_.map_add] }
  refine (eq_of_ringHom_pos b hb D hD χ (fun i => ?_) x).symm
  obtain ⟨j, hj⟩ := hσ i
  change 0 < D (σ (b i))
  rw [hj]
  exact basis_pos b hb ht D hD j

/-- **Values of the Perron map are algebraic integers** in a transitive ring with a nonempty
basis. -/
theorem isIntegral [Finite ι] [Nonempty ι] (x : A) : IsIntegral ℤ (D x) := by
  have : Module.Finite ℤ A := Module.Finite.of_basis b
  have hx : IsIntegral ℤ x := IsIntegral.of_finite ℤ x
  rw [← ringHom_apply b hb ht D hD]
  exact hx.map (ringHom b hb ht D hD).toIntAlgHom

/-- **Existence of the regular vector.**  In a transitive ring with a nonempty basis there is a
vector `r` with entries `> 0` and sum `1` such that left multiplication by every `x` and right
multiplication by every `y` multiply `r` by `D x` and by `D y`: the coordinates of a regular
element. -/
theorem exists_regular_vector [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      (∀ x, leftMulReal b x *ᵥ r = D x • r) ∧ ∀ y, rightMulReal b y *ᵥ r = D y • r := by
  obtain ⟨r, hr, hsum, h⟩ := exists_pos_vector b hb ht D hD
  refine ⟨r, hr, hsum, h, ?_⟩
  set d : A → ℝ := fun y => ∑ i, (rightMulReal b y *ᵥ r) i with hd
  have key : ∀ y, rightMulReal b y *ᵥ r = d y • r := by
    intro y
    have h1 : leftMulReal b (∑ i, b i) *ᵥ (rightMulReal b y *ᵥ r)
        = D (∑ i, b i) • (rightMulReal b y *ᵥ r) := by
      rw [Matrix.mulVec_mulVec, leftMulReal_mul_rightMulReal, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul]
    obtain ⟨c, hc⟩ := regular_vector_unique b hb ht hr (h _) h1
    have hdc : d y = c := by
      simp only [hd, hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
    rw [hdc, hc]
  have hd1 : d 1 = 1 := by
    simp only [hd, rightMulReal_one, Matrix.one_mulVec, hsum]
  have hdmul : ∀ x y, d (x * y) = d x * d y := by
    intro x y
    have h2 : rightMulReal b (x * y) *ᵥ r = (d x * d y) • r := by
      rw [rightMulReal_mul, ← Matrix.mulVec_mulVec, key x, Matrix.mulVec_smul, key y, smul_smul]
    have h3 := key (x * y)
    rw [h2] at h3
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h4 := congrFun h3 i
    simp only [Pi.smul_apply, smul_eq_mul] at h4
    exact (mul_right_cancel₀ (hr i).ne' h4).symm
  have hdadd : ∀ x y, d (x + y) = d x + d y := by
    intro x y
    simp only [hd, rightMulReal_add, Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib]
  have hd0 : d 0 = 0 := by
    have h5 := hdadd 0 0
    rw [add_zero] at h5
    linarith
  let χ : A →+* ℝ :=
    { toFun := d
      map_one' := hd1
      map_mul' := hdmul
      map_zero' := hd0
      map_add' := hdadd }
  have hχ : ∀ i, 0 ≤ χ (b i) := by
    intro i
    change 0 ≤ d (b i)
    exact Finset.sum_nonneg fun k _ => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (rightMulReal_basis_nonneg b hb i k j) (hr j).le
  intro y
  rw [eq_of_ringHom_nonneg b hb ht D hD χ hχ y]
  exact key y

end Transitive

/-- **Homomorphisms with matrix entries `≥ 0` preserve the Perron maps.**  Let `f : A →+* A'` be a
ring homomorphism between transitive rings with finite bases `b`, `b'` whose products have
coordinates `≥ 0`, the second nonempty, such that each `f (b i)` has coordinates `≥ 0`.  Then the
Perron maps `D`, `D'` of the two rings satisfy `D' (f x) = D x`. -/
theorem comp_ringHom {ι' A' : Type*} [Ring A'] [Finite ι] [Finite ι'] [Nonempty ι']
    (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k)
    (ht : ∀ x z : ι, (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0)
    (D : A →+ ℝ)
    (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})
    (b' : Basis ι' ℤ A') (hb' : ∀ i j k, 0 ≤ b'.repr (b' i * b' j) k)
    (ht' : ∀ x z : ι', (∃ y, b'.repr (b' x * b' y) z ≠ 0) ∧ ∃ y, b'.repr (b' y * b' x) z ≠ 0)
    (D' : A' →+ ℝ)
    (hD' : ∀ i, D' (b' i) = sSup {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A' (b' i)).baseChange ℝ) r})
    (f : A →+* A') (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j) (x : A) : D' (f x) = D x := by
  classical
  cases nonempty_fintype ι'
  refine (eq_of_ringHom_nonneg b hb ht D hD ((ringHom b' hb' ht' D' hD').comp f)
    (fun i => ?_) x).symm
  change 0 ≤ D' (f (b i))
  rw [← ringHom_apply b' hb' ht' D' hD',
    ← sum_repr_mul_map b' (ringHom b' hb' ht' D' hD') (f (b i))]
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ ?_
  · exact_mod_cast hf i j
  · exact (basis_pos b' hb' ht' D' hD' j).le

end PerronMap

section HomMatrix

variable {ι' A' : Type*} [Ring A']

/-- The coordinates of a product `x * b j` in terms of the coordinates of `x` and of the
products of basis elements. -/
theorem repr_mul_basis_eq_sum [Fintype ι] (b : Basis ι ℤ A) (x : A) (j k : ι) :
    b.repr (x * b j) k = ∑ i, b.repr x i * b.repr (b i * b j) k := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

variable [Fintype ι] [DecidableEq ι] [Fintype ι']

/-- The matrix of a ring homomorphism `f : A →+* A'` in finite `ℤ`-bases `b`, `b'`, with real
entries: the entry `(j, i)` is the coordinate at `j` of `f (b i)`. -/
noncomputable def homMatrixReal (b : Basis ι ℤ A) (b' : Basis ι' ℤ A') (f : A →+* A') :
    Matrix ι' ι ℝ :=
  (LinearMap.toMatrix b b' f.toIntAlgHom.toLinearMap).map (Int.castRingHom ℝ)

/-- The entries of the real matrix of a ring homomorphism. -/
theorem homMatrixReal_apply (b : Basis ι ℤ A) (b' : Basis ι' ℤ A') (f : A →+* A') (j : ι')
    (i : ι) : homMatrixReal b b' f j i = (b'.repr (f (b i)) j : ℝ) := by
  simp [homMatrixReal, LinearMap.toMatrix_apply]

/-- The coordinates of the image of a real vector under the matrix of a ring homomorphism. -/
theorem homMatrixReal_mulVec (b : Basis ι ℤ A) (b' : Basis ι' ℤ A') (f : A →+* A')
    (r : ι → ℝ) (j : ι') :
    (homMatrixReal b b' f *ᵥ r) j = ∑ i, (b'.repr (f (b i)) j : ℝ) * r i := by
  simp only [Matrix.mulVec, dotProduct, homMatrixReal_apply]

/-- A ring homomorphism intertwines the left multiplications: the matrix of `f` carries left
multiplication by `x` to left multiplication by `f x`. -/
theorem leftMulReal_mul_homMatrixReal [DecidableEq ι'] (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (f : A →+* A') (x : A) :
    leftMulReal b' (f x) * homMatrixReal b b' f = homMatrixReal b b' f * leftMulReal b x := by
  rw [leftMulReal_eq_map, leftMulReal_eq_map, homMatrixReal, ← Matrix.map_mul, ← Matrix.map_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 2
  ext z
  simp

end HomMatrix

namespace PerronMap

section Hom

variable {ι' A' : Type*} [Ring A'] [Fintype ι] [DecidableEq ι] [Fintype ι']
  (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k)
  (ht : ∀ x z : ι, (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0)
  (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})
  (b' : Basis ι' ℤ A') (hb' : ∀ i j k, 0 ≤ b'.repr (b' i * b' j) k)
  (ht' : ∀ x z : ι', (∃ y, b'.repr (b' x * b' y) z ≠ 0) ∧ ∃ y, b'.repr (b' y * b' x) z ≠ 0)
  (D' : A' →+ ℝ)
  (hD' : ∀ i, D' (b' i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A' (b' i)).baseChange ℝ) r})
  (f : A →+* A') (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j)
  (hsurj : ∀ j, ∃ i, b'.repr (f (b i)) j ≠ 0)

omit [DecidableEq ι] in
include hb' ht' hf hsurj in
/-- Let `f` be a ring homomorphism into a transitive ring whose matrix has entries `≥ 0` and
such that every basis element of the target occurs in the image of a basis element of the
source.  Then the matrix of left multiplication by the image of the sum of the basis elements
has entries `> 0`. -/
theorem leftMulReal_map_sum_pos [DecidableEq ι'] (k l : ι') :
    0 < leftMulReal b' (f (∑ i, b i)) k l := by
  rw [leftMulReal_apply, map_sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  obtain ⟨y, hy⟩ := (ht' l k).2
  obtain ⟨i₀, hi₀⟩ := hsurj y
  have hnn : ∀ i, 0 ≤ b'.repr (f (b i) * b' l) k := fun i =>
    repr_mul_basis_nonneg b' hb' (hf i) l k
  have hpos : 0 < b'.repr (f (b i₀) * b' l) k := by
    rw [repr_mul_basis_eq_sum]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hf i₀ j) (hb' j l k))
      ⟨y, Finset.mem_univ y, mul_pos (lt_of_le_of_ne (hf i₀ y) (Ne.symm hi₀))
        (lt_of_le_of_ne (hb' y l k) (Ne.symm hy))⟩
  have h : (0 : ℤ) < ∑ i, b'.repr (f (b i) * b' l) k :=
    Finset.sum_pos' (fun i _ => hnn i) ⟨i₀, Finset.mem_univ i₀, hpos⟩
  exact_mod_cast h

include hf hsurj in
/-- The matrix of a ring homomorphism with entries `≥ 0`, each of whose rows has a nonzero
entry, carries vectors with entries `> 0` to vectors with entries `> 0`. -/
theorem homMatrixReal_mulVec_pos {r : ι → ℝ} (hr : ∀ i, 0 < r i) (j : ι') :
    0 < (homMatrixReal b b' f *ᵥ r) j := by
  rw [homMatrixReal_mulVec]
  obtain ⟨i₀, hi₀⟩ := hsurj j
  refine Finset.sum_pos' (fun i _ => mul_nonneg ?_ (hr i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos ?_ (hr i₀)⟩
  · exact_mod_cast hf i j
  · exact_mod_cast lt_of_le_of_ne (hf i₀ j) (Ne.symm hi₀)

include hb ht hD hb' ht' hD' hf hsurj in
/-- **Homomorphisms carry regular vectors to regular vectors** (Proposition 3.3.13 (2)).  Let
`f : A →+* A'` be a ring homomorphism between transitive rings with finite bases whose matrix has
entries `≥ 0` and such that every basis element of `A'` occurs in the image of a basis element
of `A`.  If left multiplication by every `x` multiplies the vector `r` by `D x`, then left
multiplication by every `y` multiplies the image of `r` under the matrix of `f` by `D' y`. -/
theorem map_regular_vector [DecidableEq ι'] [Nonempty ι'] {r : ι → ℝ}
    (hr : ∀ x, leftMulReal b x *ᵥ r = D x • r) (y : A') :
    leftMulReal b' y *ᵥ (homMatrixReal b b' f *ᵥ r) = D' y • (homMatrixReal b b' f *ᵥ r) := by
  have hint : ∀ x, leftMulReal b' (f x) *ᵥ (homMatrixReal b b' f *ᵥ r)
      = D' (f x) • (homMatrixReal b b' f *ᵥ r) := by
    intro x
    rw [Matrix.mulVec_mulVec, leftMulReal_mul_homMatrixReal, ← Matrix.mulVec_mulVec, hr x,
      Matrix.mulVec_smul, comp_ringHom b hb ht D hD b' hb' ht' D' hD' f hf x]
  obtain ⟨r', hr'pos, -, hr'left, -⟩ := exists_regular_vector b' hb' ht' D' hD'
  obtain ⟨c, hc⟩ := PerronFrobenius.eigenvector_unique
    (leftMulReal_map_sum_pos b b' hb' ht' f hf hsurj) hr'pos (hr'left _) (hint (∑ i, b i))
  rw [hc, Matrix.mulVec_smul, hr'left y, smul_comm]

include hb ht hD hf hsurj in
/-- In the situation of `map_regular_vector`, the image of a nonzero regular vector is not
zero. -/
theorem map_regular_vector_ne_zero [Nonempty ι] [Nonempty ι'] {r : ι → ℝ}
    (hr : ∀ x, leftMulReal b x *ᵥ r = D x • r) (hr0 : r ≠ 0) :
    homMatrixReal b b' f *ᵥ r ≠ 0 := by
  obtain ⟨r₀, hr₀pos, -, hr₀left, -⟩ := exists_regular_vector b hb ht D hD
  obtain ⟨c, hc⟩ := regular_vector_unique b hb ht hr₀pos (hr₀left _) (hr (∑ i, b i))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hr0 (by rw [hc, zero_smul])
  obtain ⟨j⟩ := ‹Nonempty ι'›
  intro h0
  have h1 := congrFun h0 j
  rw [hc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hc0 h2
  · exact (homMatrixReal_mulVec_pos b b' f hf hsurj hr₀pos j).ne' h2

end Hom

end PerronMap

section Special

/-- Left multiplication by a power is the power of the left multiplication, after base change
to `ℝ`. -/
theorem baseChange_mul_pow (x : A) (n : ℕ) :
    (LinearMap.mul ℤ A (x ^ n)).baseChange ℝ = (LinearMap.mul ℤ A x).baseChange ℝ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    ext
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih, ← LinearMap.baseChange_mul]
    congr 1
    ext y
    simp [mul_assoc]

/-- Left multiplication by a nilpotent element has no eigenvalue other than `0`, so the supremum
of its eigenvalues `≥ 0` on `ℝ ⊗ A` is `0`. -/
theorem sSup_eigenvalues_mul_eq_zero_of_isNilpotent {x : A} (hx : IsNilpotent x) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}
      = 0 := by
  obtain ⟨n, hn⟩ := hx
  have hsub : {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}
      ⊆ {0} := by
    rintro r ⟨-, hr⟩
    obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    have h1 := hv.pow_apply n
    rw [← baseChange_mul_pow, hn] at h1
    have h2 : (LinearMap.mul ℤ A 0).baseChange ℝ = 0 := by
      ext
      simp
    rw [h2, LinearMap.zero_apply] at h1
    have h3 : r ^ n = 0 := by
      rcases smul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hv.2
    by_contra hr0
    exact pow_ne_zero n hr0 h3
  rcases Set.subset_singleton_iff_eq.1 hsub with h | h
  · rw [h, Real.sSup_empty]
  · rw [h, csSup_singleton]

/-- Left multiplication by an idempotent element `x` with `1 ⊗ x ≠ 0` in `ℝ ⊗ A` has largest
eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_eq_one_of_isIdempotentElem {x : A} (hx : IsIdempotentElem x)
    (h : (1 : ℝ) ⊗ₜ[ℤ] x ≠ 0) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}
      = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨zero_le_one, ?_⟩, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : ℝ) ⊗ₜ[ℤ] x) ⟨?_, h⟩
    rw [Module.End.mem_eigenspace_iff, LinearMap.baseChange_tmul, one_smul, LinearMap.mul_apply',
      hx.eq]
  · rintro r ⟨-, hr⟩
    obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    have h1 := hv.pow_apply 2
    rw [← baseChange_mul_pow, pow_two, hx.eq, hv.apply_eq_smul] at h1
    have h2 : r = r ^ 2 := smul_left_injective ℝ hv.2 h1
    nlinarith

/-- In a ring with a `ℤ`-basis a nonzero element `x` gives a nonzero element `1 ⊗ x` of
`ℝ ⊗ A`. -/
theorem one_tmul_ne_zero (b : Basis ι ℤ A) {x : A} (hx : x ≠ 0) : (1 : ℝ) ⊗ₜ[ℤ] x ≠ 0 := by
  intro h
  apply hx
  apply b.repr.map_eq_zero_iff.1
  ext i
  have h1 := congrArg (fun y => (Algebra.TensorProduct.basis ℝ b).repr y i) h
  simpa using h1

end Special

section MatrixUnits

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A diagonal matrix unit is idempotent. -/
theorem isIdempotentElem_stdBasis_diag (i : n) :
    IsIdempotentElem (Matrix.stdBasis ℤ n n (i, i)) := by
  rw [Matrix.stdBasis_eq_single, IsIdempotentElem, Matrix.single_mul_single_same, mul_one]

/-- An off-diagonal matrix unit has square zero. -/
theorem isNilpotent_stdBasis_offDiag {i j : n} (h : i ≠ j) :
    IsNilpotent (Matrix.stdBasis ℤ n n (i, j)) := by
  refine ⟨2, ?_⟩
  rw [Matrix.stdBasis_eq_single, pow_two, Matrix.single_mul_single_of_ne (h := h.symm)]

/-- In the ring of integer matrices with its basis of matrix units, left multiplication by a
diagonal matrix unit has largest eigenvalue `1`. -/
theorem sSup_eigenvalues_mul_stdBasis_diag (i : n) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (Matrix n n ℤ) (Matrix.stdBasis ℤ n n (i, i))).baseChange ℝ) r} = 1 :=
  sSup_eigenvalues_mul_eq_one_of_isIdempotentElem (isIdempotentElem_stdBasis_diag i)
    (one_tmul_ne_zero (Matrix.stdBasis ℤ n n) ((Matrix.stdBasis ℤ n n).ne_zero (i, i)))

/-- In the ring of integer matrices with its basis of matrix units, left multiplication by an
off-diagonal matrix unit has no eigenvalue `> 0`. -/
theorem sSup_eigenvalues_mul_stdBasis_offDiag {i j : n} (h : i ≠ j) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (Matrix n n ℤ) (Matrix.stdBasis ℤ n n (i, j))).baseChange ℝ) r} = 0 :=
  sSup_eigenvalues_mul_eq_zero_of_isNilpotent (isNilpotent_stdBasis_offDiag h)

/-- The product of two distinct diagonal matrix units is zero. -/
theorem stdBasis_diag_mul_diag {i j : n} (h : i ≠ j) :
    Matrix.stdBasis ℤ n n (i, i) * Matrix.stdBasis ℤ n n (j, j) = 0 := by
  rw [Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single,
    Matrix.single_mul_single_of_ne (h := h)]

/-- **The unit is needed for multiplicativity** (Remark 3.3.7).  On the ring of integer matrices
of size at least `2` with its basis of matrix units, an additive map whose value at each basis
element is the largest eigenvalue `≥ 0` of left multiplication is not multiplicative: it is `1`
at two distinct diagonal matrix units and `0` at their product. -/
theorem not_map_mul_stdBasis (D : Matrix n n ℤ →+ ℝ)
    (hD : ∀ p, D (Matrix.stdBasis ℤ n n p) = sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (Matrix n n ℤ) (Matrix.stdBasis ℤ n n p)).baseChange ℝ) r})
    {i j : n} (h : i ≠ j) :
    D (Matrix.stdBasis ℤ n n (i, i) * Matrix.stdBasis ℤ n n (j, j))
      ≠ D (Matrix.stdBasis ℤ n n (i, i)) * D (Matrix.stdBasis ℤ n n (j, j)) := by
  rw [stdBasis_diag_mul_diag h, map_zero, hD, hD, sSup_eigenvalues_mul_stdBasis_diag,
    sSup_eigenvalues_mul_stdBasis_diag]
  norm_num

/-- The ring of integer matrices of size at least `2` with its basis of matrix units is not
transitive: no product of the first diagonal matrix unit with a matrix unit has a nonzero
coordinate at another diagonal matrix unit. -/
theorem not_transitive_stdBasis {i j : n} (h : i ≠ j) :
    ¬ ∀ x z : n × n,
      (∃ y, (Matrix.stdBasis ℤ n n).repr (Matrix.stdBasis ℤ n n x * Matrix.stdBasis ℤ n n y) z ≠ 0)
        ∧ ∃ y, (Matrix.stdBasis ℤ n n).repr
          (Matrix.stdBasis ℤ n n y * Matrix.stdBasis ℤ n n x) z ≠ 0 := by
  intro ht
  obtain ⟨⟨a, c⟩, hy⟩ := (ht (i, i) (j, j)).1
  apply hy
  rw [Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
  by_cases hia : i = a
  · subst hia
    rw [Matrix.single_mul_single_same, mul_one, ← Matrix.stdBasis_eq_single, Basis.repr_self,
      Finsupp.single_apply, if_neg]
    intro hEq
    exact h (Prod.ext_iff.1 hEq).1
  · rw [Matrix.single_mul_single_of_ne (h := hia), map_zero, Finsupp.zero_apply]

end MatrixUnits

end ZPlusRingB
