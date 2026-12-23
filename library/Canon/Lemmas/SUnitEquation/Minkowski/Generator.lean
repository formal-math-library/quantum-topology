import Canon.Lemmas.SUnitEquation.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# An `S`-unit with prescribed absolute values at the places of `S`

For a finite set `S` of finite places of a number field `K`, the product of the prime ideals of
the places in `S`, raised to the class number `h` of `K`, is a principal ideal. A generator `β`
is an integer of `K` and an `S`-unit, of absolute value `N(𝔭_w) ^ (-h)` at every `w ∈ S`.
It rescales `S`-integral points to integral points in the pigeonhole proof of Minkowski's first
theorem for `S`-integral points.

* `SUnitEquation.exists_isSUnit_apply_eq`: the existence of `β`.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The multiplicity of the prime ideal of a finite place `v` in the `h`-th power of the product
of the prime ideals of the places in `S` is `h` if `v ∈ S` and `0` otherwise. -/
private theorem multiplicity_maximalIdeal_prod_pow (S : Finset (FinitePlace K)) (h : ℕ)
    (v : FinitePlace K) :
    multiplicity v.maximalIdeal.asIdeal ((∏ w ∈ S, w.maximalIdeal.asIdeal) ^ h) =
      if v ∈ S then h else 0 := by
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [emultiplicity_pow v.maximalIdeal.prime, Finset.emultiplicity_prod v.maximalIdeal.prime]
  have key : ∀ w ∈ S, emultiplicity v.maximalIdeal.asIdeal w.maximalIdeal.asIdeal =
      if w = v then 1 else 0 := by
    intro w _
    split_ifs with hwv
    · subst hwv
      exact (FiniteMultiplicity.of_prime_left w.maximalIdeal.prime
        w.maximalIdeal.ne_bot).emultiplicity_self
    · refine emultiplicity_eq_zero_of_irreducible_ne v.maximalIdeal.irreducible
        w.maximalIdeal.irreducible fun hvw => hwv ?_
      exact (FinitePlace.maximalIdeal_inj w v).mp
        (IsDedekindDomain.HeightOneSpectrum.ext hvw.symm)
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' S v]
  split_ifs <;> simp

/-- For a finite set `S` of finite places of a number field there is an integer `β` of the field
which is an `S`-unit and whose absolute value at every place `w ∈ S` is `N(𝔭_w) ^ (-h)`, for one
and the same exponent `h > 0` (the class number). -/
theorem exists_isSUnit_apply_eq (S : Finset (FinitePlace K)) :
    ∃ (β : 𝓞 K) (h : ℕ), 0 < h ∧ IsSUnit K S (β : K) ∧
      ∀ w ∈ S, w (β : K) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ h := by
  classical
  set J : Ideal (𝓞 K) := ∏ w ∈ S, w.maximalIdeal.asIdeal with hJ
  have hJ0 : J ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun w _ => w.maximalIdeal.ne_bot
  set h : ℕ := Fintype.card (ClassGroup (𝓞 K)) with hh
  have hJh0 : J ^ h ≠ ⊥ := pow_ne_zero h hJ0
  have hmem : J ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hJ0
  have hmemh : J ^ h ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hJh0
  have hprinc : (J ^ h).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hmemh]
    have : (⟨J ^ h, hmemh⟩ : nonZeroDivisors (Ideal (𝓞 K))) = ⟨J, hmem⟩ ^ h := rfl
    rw [this, map_pow, hh, pow_card_eq_one]
  obtain ⟨β, hβ⟩ := hprinc.principal
  rw [Ideal.submodule_span_eq] at hβ
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hJh0 (by rw [hβ]; simp)
  have hval : ∀ v : FinitePlace K,
      v (β : K) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (if v ∈ S then h else 0) = 1 := by
    intro v
    have := v.apply_mul_absNorm_pow_eq_one hβ0
    rwa [← hβ, multiplicity_maximalIdeal_prod_pow] at this
  refine ⟨β, h, Fintype.card_pos, ⟨by exact_mod_cast hβ0, fun w hw => ?_⟩, fun w hw => ?_⟩
  · simpa [hw] using hval w
  · have h1 := hval w
    rw [if_pos hw] at h1
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h1

end SUnitEquation
