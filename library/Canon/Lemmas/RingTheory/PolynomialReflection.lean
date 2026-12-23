import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reflections of a polynomial ring

Let `k[x_l : l ∈ σ]` be the ring of polynomial functions on the space `k^σ`. A linear form
`α = ∑ a_l x_l` (a root) and a vector `c` (its coroot) with `α(c) = ∑ a_l c_l = 2` give the
reflection `v ↦ v - α(v) c` of `k^σ`; it acts on the polynomial functions through
`x_l ↦ x_l - c_l α`. This file proves the properties of this action used for the Bott–Samelson
bimodule: it is an involution, it sends `α` to `-α`, every `p - s p` is divisible by `α`
(the Demazure operator), and it preserves the grading in which the linear forms have degree `2`.
-/

open MvPolynomial

namespace PolynomialReflection

variable {σ k : Type*} [Fintype σ] [CommRing k]

/-- The linear form `∑ a_l x_l`. -/
noncomputable def root (a : σ → k) : MvPolynomial σ k :=
  ∑ l, C (a l) * X l

/-- The action on polynomial functions of the reflection with root `∑ a_l x_l` and coroot `c`:
the algebra map with `x_l ↦ x_l - c_l · ∑ a_m x_m`. -/
noncomputable def hom (a c : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun l => X l - C (c l) * root a

variable {a c : σ → k}

/-- The reflection `hom a c` sends the variable `X l` to `X l - C (c l) * root a`. -/
@[simp]
theorem hom_X (l : σ) : hom a c (X l) = X l - C (c l) * root a :=
  aeval_X _ l

/-- The reflection `hom a c` fixes the constant polynomials. -/
@[simp]
theorem hom_C (r : k) : hom a c (C r) = C r := by
  rw [hom, aeval_C, algebraMap_eq]

/-- The reflection sends its root to the opposite. -/
theorem hom_root (h : ∑ l, a l * c l = 2) : hom a c (root a) = -root a := by
  have h2 : ∑ l, C (a l) * C (c l) = (2 : MvPolynomial σ k) := by
    simp_rw [← C_mul]
    rw [← map_sum, h]
    rfl
  calc hom a c (root a) = ∑ l, (C (a l) * X l - C (a l) * C (c l) * root a) := by
        rw [root, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, hom_X, hom_C, root]
        ring
    _ = root a - (∑ l, C (a l) * C (c l)) * root a := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, root]
    _ = -root a := by rw [h2]; ring

/-- The reflection is an involution. -/
theorem hom_hom (h : ∑ l, a l * c l = 2) (p : MvPolynomial σ k) : hom a c (hom a c p) = p := by
  have : (hom a c).comp (hom a c) = AlgHom.id k (MvPolynomial σ k) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, hom_X, map_sub, map_mul, hom_X, hom_root h, hom_C, AlgHom.id_apply]
    ring
  exact DFunLike.congr_fun this p

/-- The root divides `p - s p`: the Demazure operator is defined. -/
theorem root_dvd (p : MvPolynomial σ k) : root a ∣ p - hom a c p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [hom_C, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p l hp =>
    have : p * X l - hom a c (p * X l) =
        (p - hom a c p) * X l + hom a c p * C (c l) * root a := by
      rw [map_mul, hom_X]
      ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hp _) (Dvd.intro_left _ rfl)

/-- The root is not zero when `2` is not. -/
theorem root_ne_zero (h : ∑ l, a l * c l = 2) (h2 : (2 : k) ≠ 0) : root a ≠ 0 := by
  intro h0
  have h1 : eval c (root a) = 2 := by
    rw [root, map_sum, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, eval_C, eval_X]
  rw [h0, map_zero] at h1
  exact h2 h1.symm

/-- Over a domain in which `2` is not zero the root is a regular element. -/
theorem root_mul_eq_zero [IsDomain k] (h : ∑ l, a l * c l = 2) (h2 : (2 : k) ≠ 0)
    (r : MvPolynomial σ k) (hr : root a * r = 0) : r = 0 :=
  (mul_eq_zero.mp hr).resolve_left (root_ne_zero h h2)

omit [Fintype σ] in
/-- `2` is not zero in `k` when it is invertible in the polynomial ring. -/
theorem two_ne_zero_of_invertible [Nontrivial k] [Invertible (2 : MvPolynomial σ k)] :
    (2 : k) ≠ 0 := by
  intro h0
  have h1 : (2 : MvPolynomial σ k) = 0 := by
    rw [← map_ofNat (C (σ := σ) (R := k)) 2, h0, map_zero]
  exact (Invertible.ne_zero (2 : MvPolynomial σ k)) h1

/-- The inverse of `2` in the polynomial ring, from an inverse in `k`. -/
@[instance_reducible]
noncomputable def invertibleTwo (σ : Type*) [Invertible (2 : k)] :
    Invertible (2 : MvPolynomial σ k) where
  invOf := C ⅟2
  invOf_mul_self := by
    rw [← map_ofNat (C (σ := σ) (R := k)) 2, ← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by
    rw [← map_ofNat (C (σ := σ) (R := k)) 2, ← map_mul, mul_invOf_self, map_one]

/-- The root has degree `2` when the variables have degree `2`. -/
theorem root_mem : root a ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) 2 := by
  refine sum_mem fun l _ => ?_
  exact (isWeightedHomogeneous_X k _ l).C_mul (a l)

/-- The reflection preserves the grading in which the variables have degree `2`. -/
theorem hom_mem (i : ℤ) (r : MvPolynomial σ k)
    (hr : r ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) i) :
    hom a c r ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) i := by
  rw [mem_weightedHomogeneousSubmodule] at hr ⊢
  rw [← r.support_sum_monomial_coeff, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw : Finsupp.weight (fun _ : σ => (2 : ℤ)) d = i := hr (mem_support_iff.mp hd)
  have hgen : ∀ l, IsWeightedHomogeneous (fun _ : σ => (2 : ℤ)) (X l - C (c l) * root a) 2 :=
    fun l => (isWeightedHomogeneous_X k _ l).sub ((root_mem (a := a)).C_mul (c l))
  rw [hom, aeval_monomial, ← hw, algebraMap_eq, Finsupp.weight_apply]
  refine IsWeightedHomogeneous.C_mul ?_ _
  exact IsWeightedHomogeneous.prod _ _ _ fun l _ => (hgen l).pow (d l)

omit [Fintype σ] in
/-- There are no polynomials of negative degree. -/
theorem eq_zero_of_mem_of_neg {i : ℤ} (hi : i < 0) {r : MvPolynomial σ k}
    (hr : r ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) i) : r = 0 := by
  refine IsWeightedHomogeneous.eq_zero_of_no_monomials hr fun d hd => ?_
  have h0 : 0 ≤ Finsupp.weight (fun _ : σ => (2 : ℤ)) d := by
    rw [Finsupp.weight_apply]
    exact Finset.sum_nonneg fun l _ => nsmul_nonneg (by norm_num) _
  omega

end PolynomialReflection
