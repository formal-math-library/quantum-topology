import Canon.MatrixFactorization.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Homogeneous polynomials in variables of degree two

Closure properties of the predicate `MatrixFactorization.HasDegree` on polynomials with rational
coefficients: variables, constants, differences, powers, finite sums, renaming of the variables,
and division by a nonzero homogeneous polynomial.
-/

namespace MatrixFactorization

variable {ι κ : Type}

/-- A variable is homogeneous of degree `2`. -/
theorem HasDegree.X (i : ι) : HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 :=
  MvPolynomial.isWeightedHomogeneous_X ℚ _ i

/-- A constant is homogeneous of degree `0`. -/
theorem HasDegree.C (c : ℚ) : HasDegree (MvPolynomial.C c : MvPolynomial ι ℚ) 0 :=
  MvPolynomial.isWeightedHomogeneous_C _ c

/-- An integer constant is homogeneous of degree `0`. -/
theorem HasDegree.intCast (z : ℤ) : HasDegree (z : MvPolynomial ι ℚ) 0 := by
  have h : (z : MvPolynomial ι ℚ) = MvPolynomial.C (z : ℚ) := by simp
  rw [h]
  exact HasDegree.C _

/-- A homogeneous polynomial of degree `k` is homogeneous of any degree equal to `k`. -/
theorem HasDegree.congr {p : MvPolynomial ι ℚ} {k k' : ℤ} (hp : HasDegree p k) (h : k = k') :
    HasDegree p k' :=
  h ▸ hp

/-- A difference of two polynomials homogeneous of degree `k` is homogeneous of degree `k`. -/
theorem HasDegree.sub {p q : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) (hq : HasDegree q k) :
    HasDegree (p - q) k := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- The `m`-th power of a polynomial homogeneous of degree `k` is homogeneous of degree `m k`. -/
theorem HasDegree.pow {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) (m : ℕ) :
    HasDegree (p ^ m) (m * k) := by
  have := MvPolynomial.IsWeightedHomogeneous.pow hp m
  simpa [HasDegree, nsmul_eq_mul] using this

/-- A finite sum of polynomials homogeneous of degree `k` is homogeneous of degree `k`. -/
theorem HasDegree.sum {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℚ) (k : ℤ)
    (h : ∀ a ∈ s, HasDegree (f a) k) : HasDegree (∑ a ∈ s, f a) k :=
  MvPolynomial.IsWeightedHomogeneous.sum s f k h

/-- Renaming the variables, by any map, preserves homogeneity and the degree. -/
theorem HasDegree.rename (f : ι → κ) {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) :
    HasDegree (MvPolynomial.rename f p) k := by
  classical
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero f p d hd
  have h := hp hu
  rw [Finsupp.weight_apply] at h ⊢
  rw [Finsupp.sum_mapDomain_index (by simp) (fun a m₁ m₂ => add_smul m₁ m₂ (2 : ℤ))]
  exact h

/-- If `p v = h` with `v` nonzero and homogeneous of degree `k` and `h` homogeneous of degree `m`,
then `p` is homogeneous of degree `m - k`. -/
theorem HasDegree.of_mul_eq {p v h : MvPolynomial ι ℚ} {k m : ℤ} (hv : HasDegree v k)
    (hv0 : v ≠ 0) (hh : HasDegree h m) (e : p * v = h) : HasDegree p (m - k) := by
  classical
  let _ := MvPolynomial.weightedGradedAlgebra ℚ (fun _ : ι => (2 : ℤ))
  let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : ι => (2 : ℤ))
  have hv' : v ∈ 𝒜 k := hv
  have hh' : h ∈ 𝒜 m := hh
  have key : ∀ j : ℤ, j ≠ m - k → (DirectSum.decompose 𝒜 p j : MvPolynomial ι ℚ) = 0 := by
    intro j hj
    have h1 : (DirectSum.decompose 𝒜 (p * v) (j + k) : MvPolynomial ι ℚ)
        = (DirectSum.decompose 𝒜 p j : MvPolynomial ι ℚ) * v :=
      DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 hv'
    rw [e, DirectSum.decompose_of_mem_ne 𝒜 hh' (by omega)] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hv0
  have hp : p = (DirectSum.decompose 𝒜 p (m - k) : MvPolynomial ι ℚ) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 p]
    refine Finset.sum_eq_single (m - k) (fun j _ hj => key j hj) fun hmem => ?_
    have h0 : DirectSum.decompose 𝒜 p (m - k) = 0 := by
      simpa [DFinsupp.mem_support_toFun] using hmem
    rw [h0]
    rfl
  rw [hp]
  exact (DirectSum.decompose 𝒜 p (m - k)).2

end MatrixFactorization
