import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Modules without torsion on a curve

Over a curve with a function `t`, a finite module is torsion-free if the torsion at each value of
`t` is divisible.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_divisible`: in a Noetherian module, divisible torsion
  vanishes.
* `SatakeTheory.MainEquivalence.isTorsionFree_of_sub_smul`: torsion on a curve is visible at the
  values of one function.
-/

open Module

namespace SatakeTheory.MainEquivalence

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- If the elements of a Noetherian module that a power of `t` kills are divisible by `t`, then
there are none but zero. -/
theorem eq_zero_of_divisible [IsNoetherian R N] {t : R}
    (h : ∀ (a : ℕ) (x : N), t ^ a • x = 0 → ∃ z : N, x = t • z) {x : N} (hx : t • x = 0) :
    x = 0 := by
  have h₁ : ∀ b : ℕ, ∃ z : N, x = t ^ b • z := fun b ↦ by
    induction b with
    | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
    | succ b ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, rfl⟩ := h (b + 1) z (by rw [pow_succ', mul_smul, ← hz, hx])
      exact ⟨w, by rw [hz, pow_succ, mul_smul]⟩
  obtain ⟨b, hb, hb'⟩ := ((algebraMap R (End R N) t).eventually_disjoint_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  refine Submodule.disjoint_def.mp hb x ?_ ?_
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb'
    rw [LinearMap.mem_ker, ← map_pow, algebraMap_end_apply, pow_succ, mul_smul, hx, smul_zero]
  · obtain ⟨z, hz⟩ := h₁ b
    exact ⟨z, by rw [← map_pow, algebraMap_end_apply, hz]⟩

variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra K R] [Algebra.FiniteType K R]

/-- A function takes a value at each closed point. -/
theorem exists_sub_algebraMap_mem (t : R) (m : Ideal R) [m.IsMaximal] :
    ∃ c : K, t - algebraMap K R c ∈ m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := R ⧸ m)).2
    (Ideal.Quotient.mk m t)
  exact ⟨c, Ideal.Quotient.eq.mp hc.symm⟩

/-- Let `R` be the ring of a curve over an algebraically closed field, with a function `t`.  A
module is torsion-free if multiplication by each difference `t - c` is injective. -/
theorem isTorsionFree_of_sub_smul [IsDomain R] [Ring.DimensionLEOne R] {t : R}
    (h : ∀ (c : K) (x : N), (t - algebraMap K R c) • x = 0 → x = 0) : IsTorsionFree R N := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  refine .of_smul_eq_zero fun r x hr ↦ or_iff_not_imp_right.mpr fun hx ↦ ?_
  obtain ⟨P, hP, hPx⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x hx
  obtain ⟨hp, y, rfl⟩ := isAssociatedPrime_iff.mp hP
  by_contra hr'
  have := hp.isMaximal (fun h₀ ↦ hr' (h₀.le (hPx (Submodule.mem_colon_singleton.mpr hr))))
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem (K := K) t ((⊥ : Submodule R N).colon {y})
  have hy := Submodule.mem_colon_singleton.mp hc
  exact hp.ne_top ((Submodule.colon_eq_top_iff_subset _).mpr (by simpa using h c y hy))

end SatakeTheory.MainEquivalence
