import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Elements of different weights are linearly independent

In a ring without zero divisors over a ring of scalars that embeds in it, let `g i` be nonzero
elements and `y a` nonzero elements that commute with each `g i` up to scalars,
`g i * y a = c a i • (y a * g i)`.  If different indices `a` have different scalars, the family
`y` is linearly independent.  With a grading of the module that the elements come from, it is
enough to separate the indices of one degree.

## Main results

* `linearIndepOn_of_smul_commute`: the result in a ring without zero divisors.
* `linearIndependent_of_smul_commute_of_degree`: the graded form.
-/

variable {R D κ ι : Type*} [CommRing R] [Ring D] [NoZeroDivisors D] [Algebra R D]

/-- **Elements of pairwise different weights are linearly independent**: a finite vanishing
combination of nonzero elements `y a`, with `g i * y a = c a i • (y a * g i)` for nonzero `g i`,
has zero coefficients when the weights `c a` of the indices are pairwise different. -/
theorem linearIndepOn_of_smul_commute (hR : Function.Injective (algebraMap R D)) (y : κ → D)
    (g : ι → D) (c : κ → ι → R) (hg : ∀ i, g i ≠ 0)
    (hc : ∀ a i, g i * y a = c a i • (y a * g i)) (s : Finset κ) (hy : ∀ a ∈ s, y a ≠ 0)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, c a = c b → a = b) (x : κ → R)
    (hx : ∑ a ∈ s, x a • y a = 0) : ∀ a ∈ s, x a = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert b s hb ih =>
    have hfaith : ∀ (r : R) (z : D), z ≠ 0 → r • z = 0 → r = 0 := fun r z hz h => by
      rw [Algebra.smul_def] at h
      exact hR (by rw [(mul_eq_zero.1 h).resolve_right hz, map_zero])
    have ih' := fun z hz => ih (fun a ha => hy a (Finset.mem_insert_of_mem ha))
      (fun a ha a' ha' => hsep a (Finset.mem_insert_of_mem ha) a' (Finset.mem_insert_of_mem ha'))
      z hz
    have key : ∀ i, ∀ a ∈ s, x a * (c a i - c b i) = 0 := fun i => by
      refine ih' (fun a => x a * (c a i - c b i)) ?_
      have h1 : (∑ a ∈ insert b s, (x a * c a i) • y a) * g i = 0 := by
        rw [Finset.sum_mul, ← mul_zero (g i), ← hx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm, hc, smul_mul_assoc, smul_smul]
      have h2 : ∑ a ∈ insert b s, (x a * c a i) • y a = 0 :=
        (mul_eq_zero.1 h1).resolve_right (hg i)
      have h3 : ∑ a ∈ insert b s, (x a * c b i) • y a = 0 := by
        rw [← smul_zero (c b i), ← hx, Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
      have h4 : ∑ a ∈ insert b s, (x a * (c a i - c b i)) • y a = 0 := by
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, h2, h3, sub_self]
      rwa [Finset.sum_insert hb, sub_self, mul_zero, zero_smul, zero_add] at h4
    have hs : ∀ a ∈ s, x a = 0 := fun a ha => by
      obtain ⟨i, hi⟩ : ∃ i, c a i ≠ c b i := by
        by_contra h
        push Not at h
        exact hb (hsep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_self b s)
          (funext h) ▸ ha)
      have h := key i a ha
      have hne : algebraMap R D (c a i - c b i) ≠ 0 := by
        rw [map_sub, sub_ne_zero]
        exact fun h => hi (hR h)
      refine hR ?_
      rw [map_zero]
      refine (mul_eq_zero.1 ?_).resolve_right hne
      rw [← map_mul, h, map_zero]
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · refine hfaith _ _ (hy a ha) ?_
      rwa [Finset.sum_insert hb,
        Finset.sum_eq_zero (fun a ha => by rw [hs a ha, zero_smul]), add_zero] at hx
    · exact hs a ha

/-- **Elements of different weights in each degree are linearly independent**: if projections
`π d` of the module separate the degrees of the elements `m a`, a linear map `θ` to a ring
without zero divisors sends each `m a` to a nonzero element of weight `c a`, and two indices of
one degree with one weight are equal, then `m` is linearly independent. -/
theorem linearIndependent_of_smul_commute_of_degree {A δ : Type*} [AddCommGroup A] [Module R A]
    [DecidableEq δ] (hR : Function.Injective (algebraMap R D)) (θ : A →ₗ[R] D) (m : κ → A)
    (g : ι → D) (c : κ → ι → R) (deg : κ → δ) (π : δ → A →ₗ[R] A)
    (hπ : ∀ d a, π d (m a) = if deg a = d then m a else 0) (hg : ∀ i, g i ≠ 0)
    (hθ : ∀ a, θ (m a) ≠ 0) (hc : ∀ a i, g i * θ (m a) = c a i • (θ (m a) * g i))
    (hsep : ∀ a b, deg a = deg b → c a = c b → a = b) : LinearIndependent R m := by
  classical
  refine linearIndependent_iff'.2 fun s x hx a ha => ?_
  have h : ∑ b ∈ s.filter (fun b => deg b = deg a), x b • θ (m b) = 0 := by
    have h1 := congrArg (θ ∘ₗ π (deg a)) hx
    simp only [map_sum, map_smul, LinearMap.comp_apply, hπ, map_zero] at h1
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans h1
    split_ifs <;> simp
  exact linearIndepOn_of_smul_commute hR (fun b => θ (m b)) g c hg hc _ (fun b _ => hθ b)
    (fun b hb b' hb' => hsep b b' ((Finset.mem_filter.1 hb).2.trans
      (Finset.mem_filter.1 hb').2.symm)) x h a (Finset.mem_filter.2 ⟨ha, rfl⟩)
