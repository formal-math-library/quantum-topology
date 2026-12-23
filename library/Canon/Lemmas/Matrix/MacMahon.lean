import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# MacMahon's master theorem

For a square matrix `B` over a commutative ring and an exponent vector `a`, let `G_B(a)` be the
coefficient of `x ^ a` in `∏ i, (∑ j, B i j * x j) ^ a i` (`Matrix.symCoeff`).  It is the
diagonal entry at `x ^ a` of the algebra substitution `x i ↦ ∑ j, B i j * x j`, so that the sum
`h_k(B)` of the `G_B(a)` over the exponents of total degree `k` (`Matrix.symTrace`) is the
trace of the `k`-th symmetric power of `B`.

MacMahon's master theorem says that `∑ a, G_B(a) = 1 / det (1 - B)`.  This file proves it in
several forms, none of which needs a topology:

* `Matrix.finsum_symCoeff_mul_det`: if the entries of `B` lie in a nilpotent ideal, then only
  finitely many `G_B(a)` are non-zero and `(∑ a, G_B(a)) * det (1 - B) = 1`;
* `Matrix.sum_symCoeff_mul_det_sub_one_mem`: if the entries of `B` lie in an ideal `J`, then the
  sum of the `G_B(a)` over `a` of degree `< K` inverts `det (1 - B)` modulo `J ^ K`;
* `Matrix.mk_symTrace_mul_charpolyRev`: for every `B`, the generating series `∑ k, h_k(B) X ^ k`
  is the inverse of `det (1 - X B)` in the ring of formal power series; coefficientwise this is
  `Matrix.sum_antidiagonal_symTrace_mul_coeff_charpolyRev`;
* `Matrix.sum_symCoeff_mul_det_sub_one_mem_of_tail`: for every `B`, if the `G_B(a)` with
  `K - card n ≤ |a| < K` lie in `J ^ D`, then the sum of the `G_B(a)` over `|a| < K` inverts
  `det (1 - B)` modulo `J ^ D`.

The proof of the first form is by induction on the size of the matrix: the sum over the first
exponent is evaluated by a one-variable identity
(`Polynomial.finsum_coeff_linear_pow_mul`), which replaces `B` by the Schur complement of its
corner (`Matrix.headSchur`), and the determinant factors accordingly
(`Matrix.det_one_sub_eq_mul_det_headSchur`).  The other forms follow by passing to quotient
rings.
-/

/-- A finitely supported sum over the natural numbers splits off its first term. -/
theorem finsum_nat_eq_zero_add_finsum_succ {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (hg : Function.HasFiniteSupport g) : ∑ᶠ k, g k = g 0 + ∑ᶠ k, g (k + 1) := by
  obtain ⟨m, hm⟩ := Set.Finite.bddAbove hg
  have h1 : Function.support g ⊆ (Finset.range (m + 1) : Set ℕ) := by
    intro k hk
    have := hm hk
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  have h2 : (Function.support fun k => g (k + 1)) ⊆ (Finset.range m : Set ℕ) := by
    intro k hk
    have := hm (a := k + 1) hk
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [finsum_eq_sum_of_support_subset g h1, finsum_eq_sum_of_support_subset _ h2,
    Finset.sum_range_succ', add_comm]

namespace Polynomial

variable {S : Type*} [CommRing S]

/-- The coefficients of a power of the linear polynomial `β X + c`. -/
theorem coeff_C_mul_X_add_C_pow (β c : S) (k i : ℕ) :
    ((C β * X + C c) ^ k).coeff i = c ^ (k - i) * (k.choose i) * β ^ i := by
  have h : (C β * X + C c) ^ k = ((X + C c) ^ k).comp (C β * X) := by
    simp
  rw [h, comp_C_mul_X_coeff, coeff_X_add_C_pow]

/-- If `β ^ N = 0`, the powers of `β X + c` have no coefficients in degrees `≥ N`. -/
theorem coeff_C_mul_X_add_C_pow_eq_zero (β c : S) {N : ℕ} (hβ : β ^ N = 0) (k : ℕ) {i : ℕ}
    (hi : N ≤ i) : ((C β * X + C c) ^ k).coeff i = 0 := by
  rw [coeff_C_mul_X_add_C_pow, pow_eq_zero_of_le hi hβ, mul_zero]

/-- If `β ^ N = 0`, the coefficient of `X ^ k` in `(β X + c) ^ k * F` vanishes for large `k`. -/
theorem coeff_linear_pow_mul_eq_zero (β c : S) {N : ℕ} (hβ : β ^ N = 0) (F : S[X]) {k : ℕ}
    (hk : N + F.natDegree < k) : ((C β * X + C c) ^ k * F).coeff k = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : N ≤ p.1
  · rw [coeff_C_mul_X_add_C_pow_eq_zero β c hβ k h1, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := F) (by omega), mul_zero]

/-- If `β` is nilpotent, only finitely many of the coefficients of `X ^ k` in
`(β X + c) ^ k * F` are non-zero. -/
theorem hasFiniteSupport_coeff_linear_pow_mul (β c : S) {N : ℕ} (hβ : β ^ N = 0) (F : S[X]) :
    Function.HasFiniteSupport fun k : ℕ => ((C β * X + C c) ^ k * F).coeff k := by
  refine (Set.finite_Iic (N + F.natDegree)).subset fun k hk => ?_
  rw [Function.mem_support] at hk
  by_contra h
  exact hk (coeff_linear_pow_mul_eq_zero β c hβ F (by simpa using h))

/-- The one-variable identity behind MacMahon's master theorem (a formal residue computation):
for nilpotent `β` with `(1 - β) * w = 1`,
`∑ k, [X ^ k] ((β X + c) ^ k * F) = w * F (w * c)`. -/
theorem finsum_coeff_linear_pow_mul (β c w : S) {N : ℕ} (hβ : β ^ N = 0) (hw : (1 - β) * w = 1)
    (F : S[X]) :
    ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * F).coeff k = w * F.eval (w * c) := by
  have hfin := hasFiniteSupport_coeff_linear_pow_mul β c hβ
  -- multiplying `F` by `X` multiplies the sum by `w * c`
  have keyX : ∀ F : S[X], ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * (X * F)).coeff k
      = w * c * ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * F).coeff k := by
    intro F
    have hstep : ∀ k : ℕ, ((C β * X + C c) ^ (k + 1) * (X * F)).coeff (k + 1)
        = β * ((C β * X + C c) ^ k * (X * F)).coeff k
          + c * ((C β * X + C c) ^ k * F).coeff k := by
      intro k
      have e1 : (C β * X + C c) ^ (k + 1) * (X * F)
          = (C β * ((C β * X + C c) ^ k * (X * F)) + C c * ((C β * X + C c) ^ k * F)) * X := by
        ring
      rw [e1, coeff_mul_X, coeff_add, coeff_C_mul, coeff_C_mul]
    have h0 : ((C β * X + C c) ^ 0 * (X * F)).coeff 0 = 0 := by simp
    have hA : Function.HasFiniteSupport
        fun k : ℕ => β * ((C β * X + C c) ^ k * (X * F)).coeff k :=
      (hfin (X * F)).subset fun k hk => by
        rw [Function.mem_support] at hk ⊢
        exact fun h => hk (by rw [h, mul_zero])
    have hB : Function.HasFiniteSupport
        fun k : ℕ => c * ((C β * X + C c) ^ k * F).coeff k :=
      (hfin F).subset fun k hk => by
        rw [Function.mem_support] at hk ⊢
        exact fun h => hk (by rw [h, mul_zero])
    have hrec : ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * (X * F)).coeff k
        = β * ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * (X * F)).coeff k
          + c * ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * F).coeff k := by
      conv_lhs => rw [finsum_nat_eq_zero_add_finsum_succ _ (hfin (X * F)), h0, zero_add]
      simp_rw [hstep]
      rw [finsum_add_distrib hA hB, mul_finsum' _ _ (hfin (X * F)), mul_finsum' _ _ (hfin F)]
    set P := ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * (X * F)).coeff k
    set Q := ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * F).coeff k
    calc P = (1 - β) * w * P := by rw [hw, one_mul]
      _ = w * (P - β * P) := by ring
      _ = w * (β * P + c * Q - β * P) := by rw [← hrec]
      _ = w * c * Q := by ring
  -- scalars come out of the sum
  have keyC : ∀ (s : S) (F : S[X]), ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * (C s * F)).coeff k
      = s * ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * F).coeff k := by
    intro s F
    rw [mul_finsum' _ _ (hfin F)]
    refine finsum_congr fun k => ?_
    rw [mul_left_comm, coeff_C_mul]
  -- the constant polynomial `1` gives the geometric series of `β`
  have key1 : ∑ᶠ k : ℕ, ((C β * X + C c) ^ k * (1 : S[X])).coeff k = w := by
    have h1 : ∀ k : ℕ, ((C β * X + C c) ^ k * (1 : S[X])).coeff k = β ^ k := by
      intro k
      rw [mul_one, coeff_C_mul_X_add_C_pow]
      simp
    simp_rw [h1]
    have hsupp : (Function.support fun k : ℕ => β ^ k) ⊆ (Finset.range N : Set ℕ) := by
      intro k hk
      rw [Function.mem_support] at hk
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hk (pow_eq_zero_of_le (not_lt.mp h) hβ)
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hgeom : (1 - β) * ∑ i ∈ Finset.range N, β ^ i = 1 := by
      rw [mul_neg_geom_sum, hβ, sub_zero]
    calc ∑ i ∈ Finset.range N, β ^ i = (1 - β) * w * ∑ i ∈ Finset.range N, β ^ i := by
          rw [hw, one_mul]
      _ = w * ((1 - β) * ∑ i ∈ Finset.range N, β ^ i) := by ring
      _ = w := by rw [hgeom, mul_one]
  induction F using Polynomial.induction_on with
  | C a =>
    have := keyC a 1
    rw [mul_one] at this
    rw [this, key1, eval_C, mul_comm]
  | add p q hp hq =>
    simp_rw [mul_add, coeff_add]
    rw [finsum_add_distrib (hfin p) (hfin q), hp, hq, eval_add, mul_add]
  | monomial n a h =>
    have e : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [e, keyX, h]
    simp only [eval_mul, eval_C, eval_X, eval_pow]
    ring

end Polynomial

namespace Matrix

open MvPolynomial

variable {R : Type*} [CommRing R]

/-! ### The Schur complement of the corner -/

/-- For `w` an inverse of `1 - B 0 0`, the matrix `D + v * w * u`, where `B` has the blocks
`B 0 0`, `u` (first row), `v` (first column) and `D`: then `1 - headSchur B w` is the Schur
complement of the corner of `1 - B`. -/
def headSchur {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (w : R) :
    Matrix (Fin n) (Fin n) R :=
  of fun i j => B i.succ j.succ + B i.succ 0 * w * B 0 j.succ

/-- The entries of `headSchur B w` lie in every ideal that contains the entries of `B`. -/
theorem headSchur_mem {n : ℕ} (I : Ideal R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hB : ∀ i j, B i j ∈ I) (w : R) (i j : Fin n) : headSchur B w i j ∈ I :=
  I.add_mem (hB _ _) (I.mul_mem_left _ (hB _ _))

/-- The determinant of `1 - B` is the corner `1 - B 0 0` times the determinant of the Schur
complement. -/
theorem det_one_sub_eq_mul_det_headSchur {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (w : R) (hw : (1 - B 0 0) * w = 1) :
    det (1 - B) = (1 - B 0 0) * det (1 - headSchur B w) := by
  -- clear the first column below the corner by row operations
  let c : Fin (n + 1) → R := Fin.cons 0 fun i => B i.succ 0 * w
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := of fun i j => (1 - B) i j + c i * (1 - B) 0 j
  have h1 : det M' = det (1 - B) :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) fun i j => rfl
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hcol : ∀ i : Fin n, M' i.succ 0 = 0 := by
    intro i
    simp only [M', c, of_apply, sub_apply, Fin.cons_succ, one_apply_eq]
    rw [one_apply_ne (Fin.succ_ne_zero i)]
    linear_combination (B i.succ 0) * hw
  have hsub : M'.submatrix (Fin.succAbove 0) Fin.succ = 1 - headSchur B w := by
    ext i j
    simp only [M', c, submatrix_apply, of_apply, sub_apply, Fin.succAbove_zero, Fin.cons_succ,
      headSchur]
    rw [one_apply_ne (Fin.succ_ne_zero j).symm]
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · rw [one_apply_ne hij, one_apply_ne (fun h => hij (Fin.succ_injective _ h))]
      ring
  have h00 : M' 0 0 = 1 - B 0 0 := by
    simp [M', c]
  rw [Finset.sum_eq_zero (fun i _ => by rw [hcol i]; ring), add_zero, hsub, h00]
  simp

/-! ### The diagonal coefficients of a linear substitution -/

/-- The coefficient of `x ^ a` in `∏ i, (∑ j, B i j * x j) ^ a i`: the diagonal entry at the
monomial `x ^ a` of the algebra substitution `x i ↦ ∑ j, B i j * x j`. -/
noncomputable def symCoeff {n : Type*} [Fintype n] (B : Matrix n n R) (a : n →₀ ℕ) : R :=
  coeff a (∏ i, B.toMvPolynomial i ^ a i)

/-- The linear form of a row, as a sum of scalar multiples of the variables. -/
theorem toMvPolynomial_eq_sum_C_mul_X {m n : Type*} [Fintype n] (B : Matrix m n R) (i : m) :
    B.toMvPolynomial i = ∑ j, C (B i j) * X j := by
  rw [toMvPolynomial]
  exact Finset.sum_congr rfl fun j _ => (C_mul_X_eq_monomial).symm

/-- `symCoeff B a` is the coefficient of `x ^ a` in the image of `x ^ a` under the substitution
`x i ↦ ∑ j, B i j * x j`. -/
theorem symCoeff_eq_coeff_bind₁ {n : Type*} [Fintype n] (B : Matrix n n R) (a : n →₀ ℕ) :
    symCoeff B a = coeff a (bind₁ B.toMvPolynomial (monomial a 1)) := by
  rw [symCoeff, bind₁_monomial, C_1, one_mul]
  congr 1
  refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- The row forms of a matrix with entries in an ideal `I` have their coefficients in `I`. -/
theorem toMvPolynomial_mem_map_C {m n : Type*} [Fintype n] (I : Ideal R) (B : Matrix m n R)
    (hB : ∀ i j, B i j ∈ I) (i : m) : B.toMvPolynomial i ∈ Ideal.map C I := by
  rw [mem_map_C_iff]
  intro d
  classical
  rw [toMvPolynomial, coeff_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hB i j
  · exact I.zero_mem

/-- If the entries of `B` lie in an ideal `I`, then `symCoeff B a` lies in `I ^ |a|`. -/
theorem symCoeff_mem_pow {n : Type*} [Fintype n] (I : Ideal R) (B : Matrix n n R)
    (hB : ∀ i j, B i j ∈ I) (a : n →₀ ℕ) : symCoeff B a ∈ I ^ (Finsupp.degree a) := by
  have h : ∏ i, B.toMvPolynomial i ^ a i ∈ Ideal.map C (I ^ Finsupp.degree a) := by
    rw [Ideal.map_pow, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (toMvPolynomial_mem_map_C I B hB i) _
  exact mem_map_C_iff.mp h a

/-- If the entries of `B` lie in an ideal `I` with `I ^ K = 0`, then `symCoeff B a` vanishes
for `a` of total degree at least `K`. -/
theorem symCoeff_eq_zero {n : Type*} [Fintype n] (I : Ideal R) {K : ℕ} (hI : I ^ K = ⊥)
    (B : Matrix n n R) (hB : ∀ i j, B i j ∈ I) {a : n →₀ ℕ} (ha : K ≤ Finsupp.degree a) :
    symCoeff B a = 0 := by
  have h := Ideal.pow_le_pow_right ha (symCoeff_mem_pow I B hB a)
  rwa [hI, Ideal.mem_bot] at h

/-- If the entries of `B` lie in a nilpotent ideal, only finitely many `symCoeff B a` are
non-zero. -/
theorem hasFiniteSupport_symCoeff {n : Type*} [Fintype n] (I : Ideal R) {K : ℕ} (hI : I ^ K = ⊥)
    (B : Matrix n n R) (hB : ∀ i j, B i j ∈ I) :
    Function.HasFiniteSupport (symCoeff B) := by
  refine (Finsupp.finite_of_degree_lt K).subset fun a ha => ?_
  rw [Function.mem_support] at ha
  by_contra h
  exact ha (symCoeff_eq_zero I hI B hB (not_lt.mp h))

section Natural

variable {n : Type*} [Fintype n] {A : Type*} [CommRing A]

/-- `symCoeff` commutes with ring homomorphisms. -/
theorem symCoeff_map (φ : R →+* A) (B : Matrix n n R) (a : n →₀ ℕ) :
    symCoeff (B.map φ) a = φ (symCoeff B a) := by
  rw [symCoeff, symCoeff, ← coeff_map, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toMvPolynomial_map, map_pow]

/-- Scaling the rows of a matrix scales its row forms. -/
theorem toMvPolynomial_diagonal_mul [DecidableEq n] (d : n → R) (B : Matrix n n R) (i : n) :
    (diagonal d * B).toMvPolynomial i = C (d i) * B.toMvPolynomial i := by
  rw [toMvPolynomial_eq_sum_C_mul_X, toMvPolynomial_eq_sum_C_mul_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, C_mul, mul_assoc]

/-- Scaling row `i` by `d i` multiplies `symCoeff B a` by `∏ i, d i ^ a i`. -/
theorem symCoeff_diagonal_mul [DecidableEq n] (d : n → R) (B : Matrix n n R) (a : n →₀ ℕ) :
    symCoeff (diagonal d * B) a = (∏ i, d i ^ a i) * symCoeff B a := by
  rw [symCoeff, symCoeff, ← coeff_C_mul, map_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toMvPolynomial_diagonal_mul, mul_pow, C_pow]

/-- `symCoeff (c • B) a = c ^ |a| * symCoeff B a`. -/
theorem symCoeff_smul [DecidableEq n] (c : R) (B : Matrix n n R) (a : n →₀ ℕ) :
    symCoeff (c • B) a = c ^ Finsupp.degree a * symCoeff B a := by
  rw [smul_eq_diagonal_mul, symCoeff_diagonal_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum]

end Natural

section Reindex

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Reindexing a matrix along an equivalence renames the variables of its row forms. -/
theorem toMvPolynomial_submatrix_equiv (B : Matrix n n R) (e : m ≃ n) (i : m) :
    (B.submatrix e e).toMvPolynomial i = rename e.symm (B.toMvPolynomial (e i)) := by
  rw [toMvPolynomial, toMvPolynomial, map_sum, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rename_monomial, Finsupp.mapDomain_single, submatrix_apply, Equiv.apply_symm_apply]

/-- `symCoeff` is invariant under reindexing the matrix and the exponent. -/
theorem symCoeff_submatrix_equiv (B : Matrix n n R) (e : m ≃ n) (a : n →₀ ℕ) :
    symCoeff (B.submatrix e e) (a.mapDomain e.symm) = symCoeff B a := by
  rw [symCoeff, symCoeff, ← coeff_rename_mapDomain e.symm e.symm.injective, map_prod,
    ← Equiv.prod_comp e.symm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toMvPolynomial_submatrix_equiv, Equiv.apply_symm_apply, map_pow,
    Finsupp.mapDomain_apply e.symm.injective]

end Reindex

/-! ### Eliminating the first variable -/

/-- The constant polynomials of `R[x₀, …, xₙ]`, seen in `R[x₁, …, xₙ][X]`. -/
theorem finSuccEquiv_C_eq {n : ℕ} (r : R) :
    finSuccEquiv R n (C r) = Polynomial.C (C r) := by
  rw [finSuccEquiv_apply]
  simp

/-- A row form in the variables `x₀, …, xₙ`, as a polynomial of degree one in `x₀`. -/
theorem finSuccEquiv_toMvPolynomial {m : Type*} {n : ℕ} (B : Matrix m (Fin (n + 1)) R) (i : m) :
    finSuccEquiv R n (B.toMvPolynomial i)
      = Polynomial.C (C (B i 0)) * Polynomial.X
        + Polynomial.C ((B.submatrix id Fin.succ).toMvPolynomial i) := by
  rw [toMvPolynomial_eq_sum_C_mul_X, toMvPolynomial_eq_sum_C_mul_X, Fin.sum_univ_succ, map_add,
    map_mul, finSuccEquiv_C_eq, finSuccEquiv_X_zero, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, finSuccEquiv_C_eq, finSuccEquiv_X_succ, map_mul, submatrix_apply, id]

/-- Substituting `x₀ = w * (first row form without x₀)` in a later row form gives the row form
of the Schur complement. -/
theorem eval_finSuccEquiv_toMvPolynomial_succ {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (w : R) (i : Fin n) :
    Polynomial.eval (C w * (B.submatrix id Fin.succ).toMvPolynomial 0)
        (finSuccEquiv R n (B.toMvPolynomial i.succ))
      = (headSchur B w).toMvPolynomial i := by
  rw [finSuccEquiv_toMvPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C]
  simp only [toMvPolynomial_eq_sum_C_mul_X, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [submatrix_apply, id, headSchur, of_apply, map_add, map_mul]
  ring

/-- Summing `symCoeff B` over the first exponent replaces `B` by the Schur complement of its
corner: `∑ k, G_B(k, a) = w * G_{headSchur B w}(a)`. -/
theorem finsum_symCoeff_cons {n : ℕ} (I : Ideal R) {K : ℕ} (hI : I ^ K = ⊥)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hB : ∀ i j, B i j ∈ I) (w : R)
    (hw : (1 - B 0 0) * w = 1) (a : Fin n →₀ ℕ) :
    ∑ᶠ k : ℕ, symCoeff B (a.cons k) = w * symCoeff (headSchur B w) a := by
  set c : MvPolynomial (Fin n) R := (B.submatrix id Fin.succ).toMvPolynomial 0 with hc
  set F : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ i : Fin n, (finSuccEquiv R n (B.toMvPolynomial i.succ)) ^ a i with hF
  have h1 : ∀ k : ℕ, symCoeff B (a.cons k)
      = coeffAddMonoidHom a
          (((Polynomial.C (C (B 0 0)) * Polynomial.X + Polynomial.C c) ^ k * F).coeff k) := by
    intro k
    rw [symCoeff, ← finSuccEquiv_coeff_coeff, map_prod, Fin.prod_univ_succ, map_pow,
      Finsupp.cons_zero, finSuccEquiv_toMvPolynomial, coeffAddMonoidHom_apply]
    congr 3
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, Finsupp.cons_succ]
  have hβ : (C (B 0 0) : MvPolynomial (Fin n) R) ^ K = 0 := by
    have h0 : B 0 0 ^ K ∈ I ^ K := Ideal.pow_mem_pow (hB 0 0) K
    rw [hI, Ideal.mem_bot] at h0
    rw [← C_pow, h0, C_0]
  have hw' : (1 - (C (B 0 0) : MvPolynomial (Fin n) R)) * C w = 1 := by
    rw [← C_1, ← C_sub, ← C_mul, hw]
  simp_rw [h1]
  rw [← AddMonoidHom.map_finsum _ (Polynomial.hasFiniteSupport_coeff_linear_pow_mul _ _ hβ F),
    Polynomial.finsum_coeff_linear_pow_mul _ _ _ hβ hw' F, coeffAddMonoidHom_apply, coeff_C_mul,
    symCoeff, hF, Polynomial.eval_prod]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_pow, eval_finSuccEquiv_toMvPolynomial_succ]

/-! ### The master theorem -/

/-- MacMahon's master theorem for matrices indexed by `Fin n` with entries in a nilpotent
ideal. -/
theorem finsum_symCoeff_mul_det_fin (I : Ideal R) {K : ℕ} (hI : I ^ K = ⊥) :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) R), (∀ i j, B i j ∈ I) →
      (∑ᶠ a : Fin n →₀ ℕ, symCoeff B a) * det (1 - B) = 1 := by
  intro n
  induction n with
  | zero =>
    intro B _
    rw [finsum_unique, det_isEmpty, mul_one, symCoeff]
    simp
  | succ n ih =>
    intro B hB
    have hnil : IsNilpotent (B 0 0) := by
      refine ⟨K, ?_⟩
      have h0 : B 0 0 ^ K ∈ I ^ K := Ideal.pow_mem_pow (hB 0 0) K
      rwa [hI, Ideal.mem_bot] at h0
    obtain ⟨w, hw⟩ := hnil.isUnit_one_sub.exists_right_inv
    have hS := headSchur_mem I B hB w
    have hfin := hasFiniteSupport_symCoeff I hI B hB
    -- exponents on `Fin (n + 1)` are pairs of a tail and a head
    let e : (Fin n →₀ ℕ) × ℕ ≃ (Fin (n + 1) →₀ ℕ) :=
      { toFun := fun p => p.1.cons p.2
        invFun := fun a => (a.tail, a 0)
        left_inv := fun p => by simp [Finsupp.tail_cons, Finsupp.cons_zero]
        right_inv := fun a => Finsupp.cons_tail a }
    have hsum : ∑ᶠ a : Fin (n + 1) →₀ ℕ, symCoeff B a
        = w * ∑ᶠ a : Fin n →₀ ℕ, symCoeff (headSchur B w) a := by
      rw [← finsum_comp_equiv e, finsum_curry]
      · rw [mul_finsum' _ _ (hasFiniteSupport_symCoeff I hI _ hS)]
        exact finsum_congr fun a => finsum_symCoeff_cons I hI B hB w hw a
      · exact Set.Finite.preimage e.injective.injOn hfin
    rw [hsum, det_one_sub_eq_mul_det_headSchur B w hw]
    calc w * (∑ᶠ a : Fin n →₀ ℕ, symCoeff (headSchur B w) a)
          * ((1 - B 0 0) * det (1 - headSchur B w))
        = ((1 - B 0 0) * w) * ((∑ᶠ a : Fin n →₀ ℕ, symCoeff (headSchur B w) a)
          * det (1 - headSchur B w)) := by ring
      _ = 1 := by rw [hw, ih _ hS, mul_one]

/-- **MacMahon's master theorem**, nilpotent form: if the entries of `B` lie in an ideal `I`
with `I ^ K = 0`, then the (finitely supported) sum over all exponents `a` of the coefficients
of `x ^ a` in `∏ i, (∑ j, B i j * x j) ^ a i` is the inverse of `det (1 - B)`. -/
theorem finsum_symCoeff_mul_det {n : Type*} [Fintype n] [DecidableEq n] (I : Ideal R) {K : ℕ}
    (hI : I ^ K = ⊥) (B : Matrix n n R) (hB : ∀ i j, B i j ∈ I) :
    (∑ᶠ a : n →₀ ℕ, symCoeff B a) * det (1 - B) = 1 := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have h := finsum_symCoeff_mul_det_fin I hI _ (B.submatrix e e) fun i j => hB _ _
  have h1 : (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) R) - B.submatrix e e
      = (1 - B).submatrix e e := by
    ext i j
    simp [submatrix_apply, sub_apply, one_apply, e.injective.eq_iff]
  rw [h1, det_submatrix_equiv_self] at h
  rw [← h]
  congr 1
  rw [← finsum_comp_equiv (Finsupp.domCongr e.symm).toEquiv]
  refine finsum_congr fun a => ?_
  rw [← symCoeff_submatrix_equiv B e a]
  congr 1
  ext i
  simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

/-- **MacMahon's master theorem**, congruence form: if the entries of `M` lie in an ideal `J`,
then the sum of `symCoeff M a` over the exponents `a` of total degree `< K` is an inverse of
`det (1 - M)` modulo `J ^ K`. -/
theorem sum_symCoeff_mul_det_sub_one_mem {n : Type*} [Fintype n] [DecidableEq n] (J : Ideal R)
    (M : Matrix n n R) (hM : ∀ i j, M i j ∈ J) (K : ℕ) :
    (∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, symCoeff M a) * det (1 - M) - 1
      ∈ J ^ K := by
  set π := Ideal.Quotient.mk (J ^ K) with hπ
  have hI : (Ideal.map π J) ^ K = ⊥ := by
    rw [← Ideal.map_pow, hπ, Ideal.map_quotient_self]
  have hM' : ∀ i j, (M.map π) i j ∈ Ideal.map π J := fun i j =>
    Ideal.mem_map_of_mem π (hM i j)
  have h := finsum_symCoeff_mul_det (Ideal.map π J) hI (M.map π) hM'
  have hsum : ∑ᶠ a : n →₀ ℕ, symCoeff (M.map π) a
      = π (∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, symCoeff M a) := by
    rw [map_sum]
    simp_rw [symCoeff_map]
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    rw [Function.mem_support] at ha
    rw [Set.Finite.coe_toFinset]
    change Finsupp.degree a < K
    by_contra hlt
    refine ha ?_
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (not_lt.mp hlt) (symCoeff_mem_pow J M hM a)
  have hdet : det (1 - M.map π) = π (det (1 - M)) := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [map_apply, sub_apply, one_apply]
  rw [hsum, hdet, ← map_mul] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hπ, map_sub, h, map_one, sub_self]

section Formal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of `symCoeff B a` over all exponents `a` of total degree `k`: the trace of the
`k`-th symmetric power of `B` (the complete homogeneous symmetric function of degree `k` in
the eigenvalues). -/
noncomputable def symTrace (B : Matrix n n R) (k : ℕ) : R :=
  ∑ a ∈ (Finset.univ : Finset n).finsuppAntidiag k, symCoeff B a

/-- Among the exponents of degree `< K`, those of degree `k < K` are the points of the
antidiagonal of `k`. -/
theorem filter_degree_eq_finsuppAntidiag {K k : ℕ} (hk : k < K) :
    ((Finsupp.finite_of_degree_lt (σ := n) K).toFinset.filter fun a => Finsupp.degree a = k)
      = (Finset.univ : Finset n).finsuppAntidiag k := by
  ext a
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, Finsupp.degree_eq_sum]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    change ∑ i, a i < K
    rw [h]
    exact hk

/-- A sum over the exponents of degree `< K`, arranged by degree. -/
theorem sum_degree_lt_eq_sum_range {M : Type*} [AddCommMonoid M] (F : (n →₀ ℕ) → M) (K : ℕ) :
    ∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, F a
      = ∑ k ∈ Finset.range K, ∑ a ∈ (Finset.univ : Finset n).finsuppAntidiag k, F a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : n →₀ ℕ => Finsupp.degree a)
    (t := Finset.range K)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [filter_degree_eq_finsuppAntidiag (Finset.mem_range.mp hk)]
  · intro a ha
    rw [Set.Finite.mem_toFinset] at ha
    exact Finset.mem_range.mpr ha

/-- The truncated sum of `symCoeff (X • B)` is the truncated generating polynomial of
`symTrace B`. -/
theorem sum_symCoeff_X_smul (B : Matrix n n R) (K : ℕ) :
    ∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset,
        symCoeff ((Polynomial.X : Polynomial R) • B.map Polynomial.C) a
      = ∑ k ∈ Finset.range K, Polynomial.C (symTrace B k) * Polynomial.X ^ k := by
  rw [sum_degree_lt_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [symTrace, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [symCoeff_smul, symCoeff_map, mul_comm]
  congr 2
  rw [Finset.mem_finsuppAntidiag] at ha
  rw [Finsupp.degree_eq_sum, ha.1]

/-- **MacMahon's master theorem**, formal one-variable form: the generating series of the traces
of the symmetric powers of `B` is the inverse of `det (1 - X B)`. -/
theorem mk_symTrace_mul_charpolyRev (B : Matrix n n R) :
    PowerSeries.mk (symTrace B) * (B.charpolyRev : PowerSeries R) = 1 := by
  ext j
  set T : Polynomial R :=
    ∑ k ∈ Finset.range (j + 1), Polynomial.C (symTrace B k) * Polynomial.X ^ k with hT
  have hTcoeff : ∀ u, u ≤ j → T.coeff u = symTrace B u := by
    intro u hu
    rw [hT, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)) h
  have hmem := sum_symCoeff_mul_det_sub_one_mem (Ideal.span {(Polynomial.X : Polynomial R)})
    ((Polynomial.X : Polynomial R) • B.map Polynomial.C)
    (fun i k => Ideal.mem_span_singleton.mpr ⟨Polynomial.C (B i k), rfl⟩) (j + 1)
  rw [sum_symCoeff_X_smul, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff] at hmem
  have h0 := hmem j (Nat.lt_succ_self j)
  rw [Polynomial.coeff_sub, sub_eq_zero] at h0
  have hdet : det (1 - (Polynomial.X : Polynomial R) • B.map Polynomial.C) = B.charpolyRev := rfl
  rw [hdet, Polynomial.coeff_mul] at h0
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ← Polynomial.coeff_one, ← h0]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, hTcoeff p.1 (by omega)]

/-- MacMahon's master theorem, coefficientwise: the traces `h_k` of the symmetric powers of `B`
and the coefficients `c_j` of `det (1 - X B)` satisfy `∑_{i + j = k} h_i * c_j = 0` for
`k ≥ 1`, and `h_0 * c_0 = 1`. -/
theorem sum_antidiagonal_symTrace_mul_coeff_charpolyRev (B : Matrix n n R) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, symTrace B p.1 * B.charpolyRev.coeff p.2
      = if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) (mk_symTrace_mul_charpolyRev B)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]

/-- The degree of `det (1 - X B)` is at most the size of the matrix. -/
theorem natDegree_charpolyRev_le (B : Matrix n n R) :
    B.charpolyRev.natDegree ≤ Fintype.card n := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Polynomial.natDegree_of_subsingleton]
    exact Nat.zero_le _
  · rw [← reverse_charpoly]
    exact (Polynomial.reverse_natDegree_le _).trans (le_of_eq B.charpoly_natDegree_eq_dim)

/-- The value of `det (1 - X B)` at `X = 1` is `det (1 - B)`. -/
theorem eval_one_charpolyRev (B : Matrix n n R) :
    B.charpolyRev.eval 1 = det (1 - B) := by
  rw [charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [one_apply]
  split_ifs <;> simp

/-- The sum of `symCoeff B a` over the exponents of degree `< K` is the sum of the traces
`symTrace B k` for `k < K`. -/
theorem sum_symCoeff_eq_sum_symTrace (B : Matrix n n R) (K : ℕ) :
    ∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, symCoeff B a
      = ∑ k ∈ Finset.range K, symTrace B k :=
  sum_degree_lt_eq_sum_range _ K

/-- **MacMahon's master theorem**, congruence form with a hypothesis on the tail only: if
`symCoeff B a` lies in `J ^ D` for the exponents `a` of the last `card n` degrees below `K`,
then the sum of `symCoeff B a` over the exponents of degree `< K` is an inverse of `det (1 - B)`
modulo `J ^ D`.  No assumption is made on the entries of `B`. -/
theorem sum_symCoeff_mul_det_sub_one_mem_of_tail (J : Ideal R) (B : Matrix n n R) (K D : ℕ)
    (hK : 1 ≤ K)
    (h : ∀ a : n →₀ ℕ, Finsupp.degree a < K → K ≤ Finsupp.degree a + Fintype.card n →
      symCoeff B a ∈ J ^ D) :
    (∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, symCoeff B a) * det (1 - B) - 1
      ∈ J ^ D := by
  -- the traces of the last degrees lie in `J ^ D`
  have htr : ∀ i, i < K → K ≤ i + Fintype.card n → symTrace B i ∈ J ^ D := by
    intro i hi hi'
    refine Ideal.sum_mem _ fun a ha => ?_
    rw [Finset.mem_finsuppAntidiag] at ha
    have hdeg : Finsupp.degree a = i := by rw [Finsupp.degree_eq_sum, ha.1]
    exact h a (by rw [hdeg]; exact hi) (by rw [hdeg]; exact hi')
  set P : Polynomial R :=
    ∑ k ∈ Finset.range K, Polynomial.C (symTrace B k) * Polynomial.X ^ k with hP
  have hPcoeff : ∀ u, P.coeff u = if u < K then symTrace B u else 0 := by
    intro u
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hu
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb
        rw [if_neg (Ne.symm hb)]
      · intro h'
        exact absurd (Finset.mem_range.mpr hu) h'
    · refine Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]
      rintro rfl
      exact hu (Finset.mem_range.mp hb)
  have hPeval : P.eval 1 = ∑ k ∈ Finset.range K, symTrace B k := by
    rw [hP, Polynomial.eval_finsetSum]
    simp
  -- the coefficients of `P * det (1 - X B)`
  have hlow : ∀ k, k < K → (P * B.charpolyRev).coeff k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [Polynomial.coeff_mul, ← sum_antidiagonal_symTrace_mul_coeff_charpolyRev B k]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hPcoeff, if_pos (by omega)]
  have hhigh : ∀ k, K ≤ k → (P * B.charpolyRev).coeff k ∈ J ^ D := by
    intro k hk
    rw [Polynomial.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hPcoeff]
    split_ifs with h1
    · by_cases h2 : p.2 ≤ Fintype.card n
      · exact Ideal.mul_mem_right _ _ (htr p.1 h1 (by omega))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_charpolyRev_le B) (not_le.mp h2)), mul_zero]
        exact Ideal.zero_mem _
    · rw [zero_mul]
      exact Ideal.zero_mem _
  -- evaluate at `X = 1`
  have heval : (P * B.charpolyRev).eval 1
      = (∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, symCoeff B a) * det (1 - B) := by
    rw [Polynomial.eval_mul, hPeval, eval_one_charpolyRev, sum_symCoeff_eq_sum_symTrace]
  rw [← heval]
  set p := P * B.charpolyRev with hp
  have hsum : p.eval 1 = ∑ k ∈ Finset.range (K + (p.natDegree + 1)), p.coeff k := by
    rw [Polynomial.eval_eq_sum_range' (n := K + (p.natDegree + 1)) (by omega)]
    simp
  rw [hsum, Finset.sum_range_add, Finset.sum_congr rfl fun k hk => hlow k (Finset.mem_range.mp hk)]
  have h1 : ∑ k ∈ Finset.range K, (if k = 0 then (1 : R) else 0) = 1 := by
    rw [Finset.sum_ite_eq' (Finset.range K) 0 fun _ => (1 : R), if_pos (Finset.mem_range.mpr hK)]
  rw [h1, add_sub_cancel_left]
  exact Ideal.sum_mem _ fun k _ => hhigh _ (Nat.le_add_right _ _)

end Formal

end Matrix
