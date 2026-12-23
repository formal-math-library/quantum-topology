/-
The degree of a divided difference, all variables having one weight.
-/
import Canon.Lemmas.Soergel.DemazureRelations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Divided differences and degrees

Give every variable of a polynomial ring `k[x_σ]` the same weight `w`. Exchanging two variables
preserves the weighted degree, and the divided difference operator `Soergel.demazure a b` of two
distinct variables lowers it by `w`: it maps the polynomials of degree `d + w` to polynomials of
degree `d`, and it kills the polynomials of degree less than `w`.
-/

namespace Soergel

open MvPolynomial

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- Exchanging two variables preserves the weighted degree, all variables having the weight
`w`. -/
theorem rename_swap_mem_weightedHomogeneousSubmodule (w : ℕ) (a b : σ) {d : ℕ}
    {f : MvPolynomial σ k} (hf : f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) d) :
    rename (Equiv.swap a b) f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) d := by
  intro m hm
  obtain ⟨v, rfl, hv⟩ := coeff_rename_ne_zero _ f m hm
  have hv' : Finsupp.weight (fun _ : σ => w) v = d := hf hv
  rw [← hv']
  exact Finsupp.linearCombination_mapDomain ℕ (v' := fun _ : σ => w) (Equiv.swap a b) v

/-- All variables having the weight `w`, the divided difference of a polynomial `f` of degree `e`
is a polynomial of degree `d` whenever `d + w = e`, and it vanishes when there is no such `d`. -/
theorem demazure_mem_weightedHomogeneousSubmodule_and (w : ℕ) {a b : σ} (hab : a ≠ b) {e : ℕ}
    {f : MvPolynomial σ k} (hf : f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) e) :
    (∀ d : ℕ, d + w = e → demazure a b f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) d) ∧
      ((∀ d : ℕ, d + w ≠ e) → demazure a b f = 0) := by
  classical
  let _ := weightedGradedAlgebra k (fun _ : σ => w)
  have ha : (X a - X b : MvPolynomial σ k) ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) w :=
    Submodule.sub_mem _ (isWeightedHomogeneous_X k (fun _ : σ => w) a)
      (isWeightedHomogeneous_X k (fun _ : σ => w) b)
  have hm : (X a - X b) * demazure a b f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) e := by
    rw [demazure_spec]
    exact Submodule.sub_mem _ hf (rename_swap_mem_weightedHomogeneousSubmodule w a b hf)
  have key : ∀ d : ℕ, d + w ≠ e →
      (DirectSum.decompose (weightedHomogeneousSubmodule k (fun _ : σ => w)) (demazure a b f) d :
        MvPolynomial σ k) = 0 := by
    intro d hd
    have h₁ := DirectSum.coe_decompose_mul_add_of_left_mem
      (weightedHomogeneousSubmodule k (fun _ : σ => w)) (j := d) (b := demazure a b f) ha
    rw [DirectSum.decompose_of_mem_ne _ hm (by omega)] at h₁
    exact (isRegular_X_sub_X hab).left (h₁.symm.trans (mul_zero _).symm)
  have hsum := DirectSum.sum_support_decompose (weightedHomogeneousSubmodule k (fun _ : σ => w))
    (demazure a b f)
  refine ⟨fun d hd => ?_, fun h => ?_⟩
  · rw [← hsum]
    refine Submodule.sum_mem _ fun d' _ => ?_
    by_cases he : d' = d
    · subst he
      exact SetLike.coe_mem _
    · rw [key d' (by omega)]
      exact Submodule.zero_mem _
  · rw [← hsum]
    exact Finset.sum_eq_zero fun d _ => key d (h d)

/-- All variables having the weight `w`, the divided difference operator of two distinct
variables maps the polynomials of degree `d + w` to polynomials of degree `d`. -/
theorem demazure_mem_weightedHomogeneousSubmodule (w : ℕ) {a b : σ} (hab : a ≠ b) {d : ℕ}
    {f : MvPolynomial σ k} (hf : f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) (d + w)) :
    demazure a b f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) d :=
  (demazure_mem_weightedHomogeneousSubmodule_and w hab hf).1 d rfl

/-- All variables having the weight `w`, the divided difference operator of two distinct
variables kills the polynomials of degree less than `w`. -/
theorem demazure_eq_zero_of_mem_weightedHomogeneousSubmodule (w : ℕ) {a b : σ} (hab : a ≠ b)
    {e : ℕ} {f : MvPolynomial σ k}
    (hf : f ∈ weightedHomogeneousSubmodule k (fun _ : σ => w) e) (he : e < w) :
    demazure a b f = 0 :=
  (demazure_mem_weightedHomogeneousSubmodule_and w hab hf).2 fun d => by omega

end Soergel
