/-
Exponentials as factors under linear maps of graded completions.
-/
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Exponentials as factors under linear maps of graded completions

A linear map between graded completions that is given degree by degree and turns multiplication
on the right by an element `t` into multiplication on the right by an element `s` turns
multiplication by `exp t` into multiplication by `exp s` (`GradedCompletion.mapL_mul_exp`).
If such a map does not distinguish multiplication on the left by `t` from multiplication on the
left by `t'`, where `t` and `t'` commute, then it does not distinguish multiplication by `exp t`
from multiplication by `exp t'` (`GradedCompletion.mapL_exp_mul_congr`).  The exponential of an
element without a term of degree `0` is a unit (`GradedCompletion.expUnitB`).
-/

namespace GradedCompletion

open PowerSeries

variable {R A B : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {ℬ : ℕ → Submodule R B}
  [SetLike.GradedMonoid ℬ]

/-- For `x` without a term of degree `0`, the difference of `exp x` and the sum of the terms
`x ^ n / n!` with `n ≤ d` has no term of degree `≤ d`. -/
theorem exp_sub_sum_mem_degreeGE {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) (d : ℕ) :
    exp x - ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • x ^ n ∈
      degreeGE 𝒜 (d + 1) := by
  rw [mem_degreeGE]
  intro e he
  rw [map_sub, sub_eq_zero]
  show coeff e ((exp x : GradedCompletion 𝒜) : PowerSeries A) =
    coeff e ((∑ n ∈ Finset.range (d + 1), algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • x ^ n :
      GradedCompletion 𝒜) : PowerSeries A)
  rw [coeff_exp_of_le hx (Nat.lt_succ_iff.mp he)]
  congr 1
  simp

/-- For `x` without a term of degree `0`, the term of degree `d` of `exp x * y` is the sum over
`n ≤ d` of the terms of degree `d` of `x ^ n * y / n!`. -/
theorem component_exp_mul {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0)
    (y : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 d (exp x * y) = ∑ n ∈ Finset.range (d + 1),
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • component 𝒜 d (x ^ n * y) := by
  have h2 := mul_mem_degreeGE (exp_sub_sum_mem_degreeGE hx d)
    (show y ∈ degreeGE 𝒜 0 by rw [degreeGE_zero]; exact Submodule.mem_top)
  have h3 := mem_degreeGE.mp h2 d (by omega)
  rw [sub_mul, map_sub, sub_eq_zero] at h3
  rw [h3, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_mul_assoc, map_smul]

/-- For `x` without a term of degree `0`, the term of degree `d` of `y * exp x` is the sum over
`n ≤ d` of the terms of degree `d` of `y * x ^ n / n!`. -/
theorem component_mul_exp {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0)
    (y : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 d (y * exp x) = ∑ n ∈ Finset.range (d + 1),
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • component 𝒜 d (y * x ^ n) := by
  have h2 := mul_mem_degreeGE
    (show y ∈ degreeGE 𝒜 0 by rw [degreeGE_zero]; exact Submodule.mem_top)
    (exp_sub_sum_mem_degreeGE hx d)
  have h3 := mem_degreeGE.mp h2 d (by omega)
  rw [mul_sub, map_sub, sub_eq_zero] at h3
  rw [h3, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_smul_comm, map_smul]

/-- A linear map between graded completions that is given degree by degree and takes
multiplication by `t` on the right to multiplication by `s` on the right takes multiplication by
`exp t` to multiplication by `exp s`. -/
theorem mapL_mul_exp (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d)
    {t : GradedCompletion 𝒜} {s : GradedCompletion ℬ} (ht : component 𝒜 0 t = 0)
    (hs : component ℬ 0 s = 0) (h : ∀ y, mapL f hf (y * t) = mapL f hf y * s)
    (y : GradedCompletion 𝒜) : mapL f hf (y * exp t) = mapL f hf y * exp s := by
  have hpow : ∀ n : ℕ, ∀ y, mapL f hf (y * t ^ n) = mapL f hf y * s ^ n := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ, ← mul_assoc, h, ih, mul_assoc, ← pow_succ]
  refine GradedCompletion.ext fun d => ?_
  rw [component_mapL, component_mul_exp ht, component_mul_exp hs, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← component_mapL f hf, hpow]

/-- The exponential of an element without a term of degree `0`, as a unit: its inverse is the
exponential of the opposite element. -/
noncomputable def expUnitB (x : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 0) :
    (GradedCompletion 𝒜)ˣ where
  val := exp x
  inv := exp (-x)
  val_inv := exp_mul_exp_neg hx
  inv_val := by
    have h := exp_mul_exp_neg (x := -x) (by rw [map_neg, hx, neg_zero])
    rwa [neg_neg] at h

/-- A linear map between graded completions that is given degree by degree and does not
distinguish multiplication by `t` on the left from multiplication by `t'`, where `t` and `t'`
commute, does not distinguish multiplication by `exp t` from multiplication by `exp t'`. -/
theorem mapL_exp_mul_congr (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d)
    {t t' : GradedCompletion 𝒜} (ht : component 𝒜 0 t = 0) (ht' : component 𝒜 0 t' = 0)
    (hc : Commute t t') (h : ∀ y, mapL f hf (t * y) = mapL f hf (t' * y))
    (y : GradedCompletion 𝒜) : mapL f hf (exp t * y) = mapL f hf (exp t' * y) := by
  have hpow : ∀ n : ℕ, ∀ y, mapL f hf (t ^ n * y) = mapL f hf (t' ^ n * y) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', mul_assoc, h, ← mul_assoc, ← (hc.pow_left n).eq, mul_assoc, ih, ← mul_assoc,
        ← pow_succ]
  refine GradedCompletion.ext fun d => ?_
  rw [component_mapL, component_mapL, component_exp_mul ht, component_exp_mul ht', map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_smul, ← component_mapL f hf, ← component_mapL f hf, hpow]

end GradedCompletion
