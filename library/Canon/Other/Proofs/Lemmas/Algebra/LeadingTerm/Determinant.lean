import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants with a dominating diagonal exponent

If the entry `(i, j)` of a square matrix of Laurent polynomials has no term above the exponent
`e i j`, the diagonal entries do have a term at theirs, and the identity is the only permutation
maximising the sum of the exponents along it, then the determinant is not zero.

## Main statements

* `Canon.det_ne_zero_of_dominant_exponents`
-/

open LaurentPolynomial Matrix

namespace Canon

variable {A : Type*} [CommRing A] {ι : Type*}

/-- The coefficient of a product at a sum of bounds of the factors, and above it. -/
theorem coeff_mul_bound {p q : A[T;T⁻¹]} {a b : ℤ} (hp : ∀ n, a < n → p.coeff n = 0)
    (hq : ∀ n, b < n → q.coeff n = 0) :
    (∀ n, a + b < n → (p * q).coeff n = 0) ∧ (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  classical
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    rw [Finsupp.mem_support_iff] at hx hy
    refine if_neg fun hxy => ?_
    rcases lt_or_ge a x with h | h
    · exact hx (hp x h)
    · exact hy (hq y (by omega))
  · rw [AddMonoidAlgebra.coeff_mul]
    refine (Finsupp.sum_eq_single a (fun x hx _ => ?_) (by simp)).trans
      ((Finsupp.sum_eq_single b (fun y hy _ => ?_) (by simp)).trans (if_pos rfl))
    · refine Finset.sum_eq_zero fun y hy => if_neg fun hxy => ?_
      rw [Finsupp.mem_support_iff] at hy
      rcases lt_trichotomy x a with h | h | h
      · exact hy (hq y (by omega))
      · exact absurd h ‹x ≠ a›
      · exact hx (hp x h)
    · exact if_neg fun hxy => by omega

/-- A product of Laurent polynomials bounded above by exponents is bounded by their sum, and its
coefficient there is the product of theirs. -/
theorem prod_exponent_bound {s : Finset ι} {p : ι → A[T;T⁻¹]} {e : ι → ℤ}
    (h : ∀ i ∈ s, ∀ n, e i < n → (p i).coeff n = 0) :
    (∀ n, ∑ i ∈ s, e i < n → (∏ i ∈ s, p i).coeff n = 0) ∧
      (∏ i ∈ s, p i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (p i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun n hn => ?_, by
      rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]⟩
    simp only [Finset.sum_empty] at hn
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    simp [hn.ne']
  | @insert a s ha ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ← ih₂]
    exact coeff_mul_bound (h a (Finset.mem_insert_self a s)) ih₁

/-- A matrix of Laurent polynomials with a dominating diagonal exponent has non-zero determinant. -/
theorem det_ne_zero_of_dominant_exponents [IsDomain A] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A[T;T⁻¹]) (e : ι → ι → ℤ) (hbound : ∀ i j n, e i j < n → (M i j).coeff n = 0)
    (hdiag : ∀ i, (M i i).coeff (e i i) ≠ 0)
    (hperm : ∀ σ : Equiv.Perm ι, σ ≠ 1 → ∑ i, e (σ i) i < ∑ i, e i i) : M.det ≠ 0 := by
  intro h0
  have h := congrArg (fun p : A[T;T⁻¹] => p.coeff (∑ i, e i i)) h0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Matrix.det_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single 1 (fun σ _ hσ => ?_) (by simp)] at h
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply] at h
    rw [(prod_exponent_bound fun i _ => hbound i i).2] at h
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hdiag i) h
  · have := (prod_exponent_bound (s := Finset.univ) fun i _ => hbound (σ i) i).1 _ (hperm σ hσ)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h' <;> simp [h', this]

end Canon
