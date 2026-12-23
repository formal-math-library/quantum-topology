/-
The degree and the size of the coefficients of an integer polynomial.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polynomials of bounded size

An integer polynomial has size at most `S` in degree at most `d` if its total degree is at most
`d` and the absolute values of its coefficients add up to at most `S`. Sums, products, determinants,
substitutions, derivatives and the coefficients in one variable keep explicit bounds, and the size
bounds the values.

## Main definitions

* `LowDimensionalTopology.RootBound.coeffSize`
* `LowDimensionalTopology.RootBound.IsSized`

## Main results

* `LowDimensionalTopology.RootBound.IsSized.det`
* `LowDimensionalTopology.RootBound.IsSized.aeval`
* `LowDimensionalTopology.RootBound.IsSized.norm_aeval_le`

This file contains lemmas and auxiliary definitions only.
-/

open MvPolynomial Finset

noncomputable section

namespace LowDimensionalTopology.RootBound

variable {σ τ : Type*}

/-- The sum of the absolute values of the coefficients. -/
def coeffSize (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

/-- Degree at most `d` and size at most `S`. -/
structure IsSized (p : MvPolynomial σ ℤ) (d S : ℕ) : Prop where
  /-- The degree bound. -/
  degree_le : p.totalDegree ≤ d
  /-- The size bound. -/
  size_le : coeffSize p ≤ S

variable {p q : MvPolynomial σ ℤ} {d e S T : ℕ}

/-- The size as a sum over a larger set of exponents. -/
theorem coeffSize_eq_sum {s : Finset (σ →₀ ℕ)} (h : p.support ⊆ s) :
    coeffSize p = ∑ m ∈ s, (p.coeff m).natAbs :=
  sum_subset h fun m _ hm => by simp [notMem_support_iff.1 hm]

/-- The size of a sum. -/
theorem coeffSize_add_le (p q : MvPolynomial σ ℤ) :
    coeffSize (p + q) ≤ coeffSize p + coeffSize q := by
  classical
  rw [coeffSize_eq_sum (s := p.support ∪ q.support) support_add,
    coeffSize_eq_sum (p := p) subset_union_left, coeffSize_eq_sum (p := q) subset_union_right,
    ← sum_add_distrib]
  exact sum_le_sum fun m _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

/-- The size of a monomial. -/
theorem coeffSize_monomial_le (m : σ →₀ ℕ) (a : ℤ) : coeffSize (monomial m a) ≤ a.natAbs := by
  classical
  rw [coeffSize_eq_sum (s := {m}) support_monomial_subset, sum_singleton, coeff_monomial,
    if_pos rfl]

/-- The size of a finite sum. -/
theorem coeffSize_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSize (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSize (f i) :=
  le_sum_of_subadditive coeffSize (by simp [coeffSize]) coeffSize_add_le s f

/-- The size of a product. -/
theorem coeffSize_mul_le (p q : MvPolynomial σ ℤ) :
    coeffSize (p * q) ≤ coeffSize p * coeffSize q := by
  conv_lhs => rw [p.as_sum, q.as_sum, sum_mul_sum]
  refine (coeffSize_sum_le _ _).trans ?_
  rw [coeffSize, coeffSize, sum_mul_sum]
  refine sum_le_sum fun a _ => (coeffSize_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [monomial_mul, ← Int.natAbs_mul]
  exact coeffSize_monomial_le _ _

namespace IsSized

/-- Larger bounds are allowed. -/
theorem mono (h : IsSized p d S) (hd : d ≤ e) (hS : S ≤ T) : IsSized p e T :=
  ⟨h.degree_le.trans hd, h.size_le.trans hS⟩

/-- A constant. -/
theorem const (a : ℤ) : IsSized (C a : MvPolynomial σ ℤ) 0 a.natAbs :=
  ⟨(totalDegree_C a).le, coeffSize_monomial_le 0 a⟩

/-- The zero polynomial. -/
theorem zero (d S : ℕ) : IsSized (0 : MvPolynomial σ ℤ) d S :=
  ⟨by simp, by simp [coeffSize]⟩

/-- The polynomial one. -/
theorem one : IsSized (1 : MvPolynomial σ ℤ) 0 1 := by
  simpa using const (σ := σ) 1

/-- A variable. -/
theorem var (i : σ) : IsSized (X i : MvPolynomial σ ℤ) 1 1 :=
  ⟨(totalDegree_X i).le, coeffSize_monomial_le _ 1⟩

/-- A sum. -/
theorem add (hp : IsSized p d S) (hq : IsSized q d T) : IsSized (p + q) d (S + T) :=
  ⟨(totalDegree_add p q).trans (max_le hp.degree_le hq.degree_le),
    (coeffSize_add_le p q).trans (Nat.add_le_add hp.size_le hq.size_le)⟩

/-- A product. -/
theorem mul (hp : IsSized p d S) (hq : IsSized q e T) : IsSized (p * q) (d + e) (S * T) :=
  ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.degree_le hq.degree_le),
    (coeffSize_mul_le p q).trans (Nat.mul_le_mul hp.size_le hq.size_le)⟩

/-- A negative. -/
theorem neg (hp : IsSized p d S) : IsSized (-p) d S := by
  simpa using (const (σ := σ) (-1)).mul hp

/-- A difference. -/
theorem sub (hp : IsSized p d S) (hq : IsSized q d T) : IsSized (p - q) d (S + T) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- A power. -/
theorem pow (hp : IsSized p d S) : ∀ n, IsSized (p ^ n) (n * d) (S ^ n)
  | 0 => by simpa using one (σ := σ)
  | n + 1 => by
    simpa [pow_succ, Nat.succ_mul] using (hp.pow n).mul hp

/-- A finite sum. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ s, IsSized (f i) d S) : IsSized (∑ i ∈ s, f i) d (s.card * S) :=
  ⟨totalDegree_finsetSum_le fun i hi => (h i hi).degree_le,
    (coeffSize_sum_le s f).trans
      (by simpa using sum_le_card_nsmul s _ S fun i hi => (h i hi).size_le)⟩

/-- A finite product. -/
theorem prod {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} {d' S' : ι → ℕ}
    (h : ∀ i ∈ s, IsSized (f i) (d' i) (S' i)) :
    IsSized (∏ i ∈ s, f i) (∑ i ∈ s, d' i) (∏ i ∈ s, S' i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one (σ := σ)
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A determinant. -/
theorem det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n (MvPolynomial σ ℤ)}
    (h : ∀ i j, IsSized (A i j) d S) :
    IsSized A.det (Fintype.card n * d) (Fintype.card n ^ Fintype.card n * S ^ Fintype.card n) := by
  rw [Matrix.det_apply]
  refine (sum (d := Fintype.card n * d) (S := S ^ Fintype.card n) fun π _ => ?_).mono le_rfl ?_
  · have hprod : IsSized (∏ i, A (π i) i) (Fintype.card n * d) (S ^ Fintype.card n) := by
      simpa using prod (s := univ) (d' := fun _ => d) (S' := fun _ => S) fun i _ => h (π i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with g | g <;> rw [g]
    · simpa using hprod
    · simpa using hprod.neg
  · rw [card_univ, Fintype.card_perm]
    exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)

/-- A substitution of polynomials of degree one. -/
theorem aeval (hp : IsSized p d S) {g : σ → MvPolynomial τ ℤ} (hg : ∀ i, IsSized (g i) 1 T)
    (hT : 1 ≤ T) : IsSized (aeval g p) d (S * T ^ d) := by
  have hterm : ∀ m ∈ p.support,
      IsSized (MvPolynomial.aeval g (monomial m (p.coeff m))) d ((p.coeff m).natAbs * T ^ d) := by
    intro m hm
    have hdeg : ∑ i ∈ m.support, m i ≤ d := (le_totalDegree hm).trans hp.degree_le
    rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    refine ((const (p.coeff m)).mul (prod (d' := fun i => m i) (S' := fun i => T ^ m i)
      fun i _ => by simpa using (hg i).pow (m i))).mono (by simpa using hdeg) ?_
    rw [prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT hdeg)
  conv in MvPolynomial.aeval g p => rw [p.as_sum, map_sum]
  refine ⟨totalDegree_finsetSum_le fun m hm => (hterm m hm).degree_le,
    ((coeffSize_sum_le _ _).trans (sum_le_sum fun m hm => (hterm m hm).size_le)).trans ?_⟩
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ hp.size_le

/-- A derivative. -/
theorem pderiv (hp : IsSized p d S) (i : σ) : IsSized (pderiv i p) d (d * S) := by
  classical
  have hterm : ∀ m ∈ p.support, IsSized (MvPolynomial.pderiv i (monomial m (p.coeff m))) d
      (d * (p.coeff m).natAbs) := by
    intro m hm
    rw [pderiv_monomial]
    have hle : (m.sum fun _ e => e) ≤ d := (le_totalDegree hm).trans hp.degree_le
    have hmi : m i ≤ d := by
      by_cases h : i ∈ m.support
      · exact (single_le_sum (fun j _ => Nat.zero_le (m j)) h).trans hle
      · simp [Finsupp.notMem_support_iff.1 h]
    refine ⟨(totalDegree_monomial_le _ _).trans ((Finsupp.sum_le_sum_index tsub_le_self
      (fun _ _ => monotone_id) fun _ _ => rfl).trans hle), (coeffSize_monomial_le _ _).trans ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm d]
    exact Nat.mul_le_mul_left _ hmi
  rw [show MvPolynomial.pderiv i p = _ from congrArg (MvPolynomial.pderiv i) p.as_sum, map_sum]
  refine ⟨totalDegree_finsetSum_le fun m hm => (hterm m hm).degree_le,
    ((coeffSize_sum_le _ _).trans (sum_le_sum fun m hm => (hterm m hm).size_le)).trans ?_⟩
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ hp.size_le

/-- The coefficients in the first variable. -/
theorem coeff_finSuccEquiv {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℤ} (hp : IsSized p d S)
    (i : ℕ) : IsSized ((finSuccEquiv ℤ n p).coeff i) d S := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases hi : (finSuccEquiv ℤ n p).coeff i = 0
    · simp [hi]
    · exact (Nat.le_add_right _ i).trans ((totalDegree_coeff_finSuccEquiv_add_le p i hi).trans
        hp.degree_le)
  · refine le_trans ?_ hp.size_le
    calc coeffSize ((finSuccEquiv ℤ n p).coeff i)
        = ∑ m ∈ ((finSuccEquiv ℤ n p).coeff i).support.image (Finsupp.cons i),
            (p.coeff m).natAbs := by
          rw [sum_image fun a _ b _ h => by simpa using congrArg Finsupp.tail h, coeffSize]
          exact sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]
      _ ≤ coeffSize p := sum_le_sum_of_subset fun m hm => by
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hm
          exact mem_support_coeff_finSuccEquiv.1 ha

/-- The size bounds the values. -/
theorem norm_aeval_le (hp : IsSized p d S) {x : σ → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) : ‖MvPolynomial.aeval x p‖ ≤ S * R ^ d := by
  conv_lhs => rw [p.as_sum, map_sum]
  calc ‖∑ m ∈ p.support, MvPolynomial.aeval x (monomial m (p.coeff m))‖
      ≤ ∑ m ∈ p.support, ‖MvPolynomial.aeval x (monomial m (p.coeff m))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ p.support, ((p.coeff m).natAbs : ℝ) * R ^ d := sum_le_sum fun m hm => by
        rw [aeval_monomial, norm_mul, algebraMap_int_eq, eq_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs, Finsupp.prod, norm_prod]
        gcongr
        calc ∏ i ∈ m.support, ‖x i ^ m i‖
            ≤ ∏ i ∈ m.support, R ^ m i :=
              prod_le_prod (fun i _ => norm_nonneg _) fun i _ => by
                rw [norm_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
          _ ≤ R ^ d := by
              rw [prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ hR ((le_totalDegree hm).trans hp.degree_le)
    _ ≤ S * R ^ d := by
        rw [← sum_mul, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hp.size_le) (by positivity)

end IsSized

end LowDimensionalTopology.RootBound

end
