import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over multi-degrees weighted by polynomial coefficients

Threading polynomials `P i` along the components of a framed link replaces the link by the
combination `∑ k, (∏ i, (P i).coeff (k i)) • g k`, where `k` runs over all multi-degrees and
`g k` is the class of the link in which the `i`-th component is replaced by `k i` parallel copies.
This file studies that sum for an arbitrary function `g` of the multi-degree with values in a
module, with no reference to links.

## Main definitions

* `Skein.threadSum P g`: the sum above, taken over the product of the supports of the `P i`.

## Main results

* `Skein.threadSum_eq_sum_of_subset`: the sum may be taken over any larger box of multi-degrees.
* `Skein.threadSum_update_add`, `Skein.threadSum_update_smul`: it is additive and homogeneous in
  each polynomial.
* `Skein.threadSum_monomial`, `Skein.threadSum_X`, `Skein.threadSum_one`, `Skein.threadSum_X_pow`:
  its values on monomials.
* `Skein.threadSum_unique`: for one component it is `Polynomial.sum`.
* `Skein.map_threadSum`: it commutes with linear maps.
* `Skein.threadSum_prod_pow`: if `g k = ∏ i, x i ^ k i` in a commutative algebra, the sum is
  `∏ i, aeval (x i) (P i)`.
* `Skein.threadSum_pow_sum_smul`: if `g k = c ^ (∑ i, k i) • m`, the sum is
  `(∏ i, (P i).eval c) • m`.
* `Skein.threadSum_succ`: for components indexed by `Fin (n + 1)`, the first polynomial may be
  threaded after the others.
* `Skein.threadSum_ofFn_prod_pow`: the ordered product version of `Skein.threadSum_prod_pow`, in
  an algebra that need not be commutative.
-/

open Polynomial

namespace Skein

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- The sum `∑ k, (∏ i, (P i).coeff (k i)) • g k` over all multi-degrees `k : ι → ℕ` with `k i` in
the support of `P i` for every `i`: the multi-degree `k` is weighted by the product of the
coefficients of `X ^ k i` in `P i`. -/
def threadSum (P : ι → R[X]) (g : (ι → ℕ) → M) : M :=
  ∑ k ∈ Fintype.piFinset (fun i => (P i).support), (∏ i, (P i).coeff (k i)) • g k

/-- The sum defining `threadSum` may be taken over any box `∏ i, s i` of multi-degrees such that
`s i` contains the support of `P i`: the additional terms vanish. -/
theorem threadSum_eq_sum_of_subset (P : ι → R[X]) (g : (ι → ℕ) → M) (s : ι → Finset ℕ)
    (hs : ∀ i, (P i).support ⊆ s i) :
    threadSum P g = ∑ k ∈ Fintype.piFinset s, (∏ i, (P i).coeff (k i)) • g k := by
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun k _ hk => ?_
  rw [Fintype.mem_piFinset, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (Polynomial.notMem_support_iff.mp hi), zero_smul]

/-- The product of coefficients of a family of polynomials in which the `i`-th member is
replaced by `x`. -/
theorem prod_coeff_update (P : ι → R[X]) (i : ι) (x : R[X]) (k : ι → ℕ) :
    ∏ j, (Function.update P i x j).coeff (k j) =
      x.coeff (k i) * ∏ j ∈ Finset.univ \ {i}, (P j).coeff (k j) := by
  have h : (fun j => (Function.update P i x j).coeff (k j)) =
      Function.update (fun j => (P j).coeff (k j)) i (x.coeff (k i)) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ i)]

/-- `threadSum` is additive in each polynomial. -/
theorem threadSum_update_add (P : ι → R[X]) (i : ι) (p q : R[X]) (g : (ι → ℕ) → M) :
    threadSum (Function.update P i (p + q)) g =
      threadSum (Function.update P i p) g + threadSum (Function.update P i q) g := by
  set s : ι → Finset ℕ := fun j => (Function.update P i (p + q) j).support ∪
    ((Function.update P i p j).support ∪ (Function.update P i q j).support) with hs
  rw [threadSum_eq_sum_of_subset _ g s fun j => Finset.subset_union_left,
    threadSum_eq_sum_of_subset _ g s fun j =>
      Finset.subset_union_left.trans Finset.subset_union_right,
    threadSum_eq_sum_of_subset _ g s fun j =>
      Finset.subset_union_right.trans Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [prod_coeff_update, prod_coeff_update, prod_coeff_update, coeff_add, add_mul, add_smul]

/-- `threadSum` is homogeneous in each polynomial. -/
theorem threadSum_update_smul (P : ι → R[X]) (i : ι) (c : R) (p : R[X]) (g : (ι → ℕ) → M) :
    threadSum (Function.update P i (c • p)) g = c • threadSum (Function.update P i p) g := by
  set s : ι → Finset ℕ := fun j => (Function.update P i (c • p) j).support ∪
    (Function.update P i p j).support with hs
  rw [threadSum_eq_sum_of_subset _ g s fun j => Finset.subset_union_left,
    threadSum_eq_sum_of_subset _ g s fun j => Finset.subset_union_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [prod_coeff_update, prod_coeff_update, coeff_smul, smul_eq_mul, mul_assoc, mul_smul]

/-- `threadSum` vanishes as soon as one of the polynomials is zero. -/
theorem threadSum_eq_zero (P : ι → R[X]) (g : (ι → ℕ) → M) {i : ι} (hi : P i = 0) :
    threadSum P g = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, coeff_zero]), zero_smul]

/-- On a family of monomials `c i • X ^ k i` the sum `threadSum` has the single term
`(∏ i, c i) • g k`. -/
theorem threadSum_monomial (k : ι → ℕ) (c : ι → R) (g : (ι → ℕ) → M) :
    threadSum (fun i => monomial (k i) (c i)) g = (∏ i, c i) • g k := by
  rw [threadSum_eq_sum_of_subset _ g (fun i => {k i}) fun i => support_monomial_subset _ _,
    Fintype.piFinset_singleton, Finset.sum_singleton]
  simp

/-- Threading `X` along every component: `threadSum (fun _ => X) g = g 1`. -/
theorem threadSum_X (g : (ι → ℕ) → M) : threadSum (fun _ : ι => (X : R[X])) g = g 1 := by
  have h := threadSum_monomial (R := R) (fun _ : ι => 1) (fun _ => 1) g
  simpa [← Polynomial.X_pow_eq_monomial, Pi.one_def] using h

/-- Threading the constant polynomial `1` along every component:
`threadSum (fun _ => 1) g = g 0`. -/
theorem threadSum_one (g : (ι → ℕ) → M) : threadSum (fun _ : ι => (1 : R[X])) g = g 0 := by
  have h := threadSum_monomial (R := R) (fun _ : ι => 0) (fun _ => 1) g
  simpa [Pi.zero_def] using h

/-- Threading the powers `X ^ k i`: `threadSum (fun i => X ^ k i) g = g k`. -/
theorem threadSum_X_pow (k : ι → ℕ) (g : (ι → ℕ) → M) :
    threadSum (fun i => (X : R[X]) ^ k i) g = g k := by
  have h := threadSum_monomial (R := R) k (fun _ => 1) g
  simpa [← Polynomial.X_pow_eq_monomial] using h

/-- For a single component, `threadSum` is the sum `∑ j, (P i).coeff j • g (fun _ => j)` over the
support of the polynomial. -/
theorem threadSum_unique [Unique ι] (P : ι → R[X]) (g : (ι → ℕ) → M) :
    threadSum P g = (P default).sum fun j a => a • g fun _ => j := by
  rw [Polynomial.sum_def, threadSum]
  refine Finset.sum_nbij' (fun k => k default) (fun j _ => j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact Fintype.mem_piFinset.mp hk default
  · intro j hj
    rw [Fintype.mem_piFinset]
    intro i
    rwa [Unique.eq_default i]
  · intro k _
    funext i
    rw [Unique.eq_default i]
  · intro j _
    rfl
  · intro k _
    have hk : (fun _ : ι => k default) = k := by
      funext i
      rw [Unique.eq_default i]
    rw [Fintype.prod_unique, hk]

/-- Linear maps commute with `threadSum`. -/
theorem map_threadSum {M' : Type*} [AddCommMonoid M'] [Module R M'] (f : M →ₗ[R] M')
    (P : ι → R[X]) (g : (ι → ℕ) → M) : f (threadSum P g) = threadSum P fun k => f (g k) := by
  simp only [threadSum, map_sum, map_smul]

/-- If `g k = ∏ i, x i ^ k i` for elements `x i` of a commutative algebra, then `threadSum P g`
is the product of the values `aeval (x i) (P i)`. -/
theorem threadSum_prod_pow {B : Type*} [CommSemiring B] [Algebra R B] (P : ι → R[X])
    (x : ι → B) : threadSum P (fun k => ∏ i, x i ^ k i) = ∏ i, aeval (x i) (P i) := by
  have h : ∀ i, aeval (x i) (P i) = ∑ j ∈ (P i).support, (P i).coeff j • x i ^ j := by
    intro i
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    simp only [Algebra.smul_def]
  simp only [h, Finset.prod_univ_sum, threadSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]

/-- If `g k = c ^ (∑ i, k i) • m`, then `threadSum P g = (∏ i, (P i).eval c) • m`. -/
theorem threadSum_pow_sum_smul (P : ι → R[X]) (c : R) (m : M) :
    threadSum P (fun k => c ^ (∑ i, k i) • m) = (∏ i, (P i).eval c) • m := by
  have h : ∀ i, (P i).eval c = ∑ j ∈ (P i).support, (P i).coeff j * c ^ j := by
    intro i
    rw [eval_eq_sum, Polynomial.sum_def]
  simp only [h, Finset.prod_univ_sum, threadSum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_smul]

/-- Splitting off the first component: for a family of polynomials indexed by `Fin (n + 1)`,
`threadSum` is obtained by threading the first polynomial over the sums for the remaining
ones. -/
theorem threadSum_succ {n : ℕ} (P : Fin (n + 1) → R[X]) (g : (Fin (n + 1) → ℕ) → M) :
    threadSum P g =
      (P 0).sum fun j a => a • threadSum (Fin.tail P) fun k => g (Fin.cons j k) := by
  rw [Polynomial.sum_def]
  simp only [threadSum, Finset.smul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun k => (k 0, Fin.tail k)) (fun x => Fin.cons x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_product]
    exact Fin.mem_piFinset_iff_zero_tail.mp hk
  · intro x hx
    rw [Finset.mem_product] at hx
    rw [Fin.mem_piFinset_iff_zero_tail, Fin.cons_zero, Fin.tail_cons]
    exact hx
  · intro k _
    exact Fin.cons_self_tail k
  · intro x _
    simp
  · intro k _
    simp only [Fin.cons_self_tail, Fin.prod_univ_succ, mul_smul, Fin.tail]

/-- If `g k` is the ordered product of the powers `x i ^ k i` in an algebra that need not be
commutative, then `threadSum P g` is the ordered product of the values `aeval (x i) (P i)`. -/
theorem threadSum_ofFn_prod_pow {B : Type*} [Semiring B] [Algebra R B] :
    ∀ {n : ℕ} (P : Fin n → R[X]) (x : Fin n → B),
      threadSum P (fun k => (List.ofFn fun i => x i ^ k i).prod) =
        (List.ofFn fun i => aeval (x i) (P i)).prod
  | 0, P, x => by
    simp [threadSum, Fintype.piFinset_of_isEmpty]
  | n + 1, P, x => by
    have ih := threadSum_ofFn_prod_pow (Fin.tail P) (Fin.tail x)
    rw [threadSum_succ, List.ofFn_succ, List.prod_cons]
    have h0 : aeval (x 0) (P 0) = (P 0).sum fun j a => a • x 0 ^ j := by
      rw [aeval_def, eval₂_eq_sum]
      simp only [Algebra.smul_def]
    have hstep : ∀ j : ℕ, (threadSum (Fin.tail P) fun k =>
        (List.ofFn fun i => x i ^ (Fin.cons j k : Fin (n + 1) → ℕ) i).prod) =
          x 0 ^ j * (List.ofFn fun i => aeval (x i.succ) (P i.succ)).prod := by
      intro j
      have e : (fun k : Fin n → ℕ =>
          (List.ofFn fun i => x i ^ (Fin.cons j k : Fin (n + 1) → ℕ) i).prod) =
            fun k => (LinearMap.mulLeft R (x 0 ^ j))
              ((List.ofFn fun i => Fin.tail x i ^ k i).prod) := by
        funext k
        simp [List.ofFn_succ, Fin.tail]
      rw [e, ← map_threadSum, ih]
      simp [Fin.tail]
    simp only [hstep]
    rw [h0, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc]

end Skein
