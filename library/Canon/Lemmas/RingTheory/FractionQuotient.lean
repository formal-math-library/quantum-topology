import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The fraction field of a domain modulo the domain

Let `R` be a domain with fraction field `K`, and `c ≠ 0` in `R`. The module `K / R` is divisible by
`c`, and its elements that `c ^ m` kills are the fractions with denominator `c ^ m`. They form the
module `R / c ^ m`.

## Main definitions

* `FractionQuotient R`: the module `K / R`.
* `FractionQuotient.ofPow hc m`: the fractions with denominator `c ^ m`.
-/

noncomputable section

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The quotient `K / R` of the fraction field of a domain by the domain. -/
abbrev FractionQuotient : Type _ :=
  FractionRing R ⧸ LinearMap.range (Algebra.linearMap R (FractionRing R))

namespace FractionQuotient

variable {R} {c : R} (hc : c ≠ 0)

include hc

theorem algebraMap_pow_ne_zero (m : ℕ) : algebraMap R (FractionRing R) c ^ m ≠ 0 :=
  pow_ne_zero m (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hc))

theorem smul_inv_pow_mem_iff {m : ℕ} {r : R} : r • (algebraMap R (FractionRing R) c ^ m)⁻¹ ∈
    LinearMap.range (Algebra.linearMap R (FractionRing R)) ↔ r ∈ Ideal.span {c} ^ m := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton', LinearMap.mem_range]
  refine exists_congr fun s ↦ ?_
  rw [Algebra.linearMap_apply, Algebra.smul_def,
    eq_mul_inv_iff_mul_eq₀ (algebraMap_pow_ne_zero hc m), ← map_pow, ← map_mul,
    (IsFractionRing.injective R (FractionRing R)).eq_iff]

/-- The multiplication by `1 / c ^ m`, from `R / c ^ m` to `K / R`. -/
def ofPow (m : ℕ) : (R ⧸ Ideal.span {c} ^ m) →ₗ[R] FractionQuotient R :=
  Submodule.mapQ _ _ (LinearMap.toSpanSingleton R _ (algebraMap R (FractionRing R) c ^ m)⁻¹)
    fun _ hr ↦ (smul_inv_pow_mem_iff hc).2 hr

theorem ofPow_injective (m : ℕ) : Function.Injective (ofPow hc m) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2 ((smul_inv_pow_mem_iff hc).1
    ((Submodule.Quotient.mk_eq_zero _).1 hx))

/-- The elements that `c ^ m` kills. -/
theorem exact_ofPow (m : ℕ) :
    Function.Exact (ofPow hc m) fun x : FractionQuotient R ↦ c ^ m • x := fun x ↦ by
  constructor
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro hx
    obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    refine ⟨Submodule.Quotient.mk r, congrArg Submodule.Quotient.mk ?_⟩
    replace hr : algebraMap R _ r = c ^ m • a := hr
    change r • (algebraMap R (FractionRing R) c ^ m)⁻¹ = a
    rw [Algebra.smul_def, hr, Algebra.smul_def, map_pow, mul_comm, inv_mul_cancel_left₀
      (algebraMap_pow_ne_zero hc m)]
  · rintro ⟨y, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    dsimp only
    rw [← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2, map_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) m)

theorem smul_ofPow (m : ℕ) (r : R) : c • ofPow hc (m + 1) (Submodule.Quotient.mk r) =
    ofPow hc m (Submodule.Quotient.mk r) := by
  refine congrArg Submodule.Quotient.mk ?_
  change c • r • (algebraMap R (FractionRing R) c ^ (m + 1))⁻¹ =
    r • (algebraMap R (FractionRing R) c ^ m)⁻¹
  have h := algebraMap_pow_ne_zero hc 1
  rw [pow_one] at h
  rw [smul_comm, Algebra.smul_def c, pow_succ', mul_inv, mul_inv_cancel_left₀ h]

theorem exists_smul_eq (x : FractionQuotient R) : ∃ y, c • y = x := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨Submodule.Quotient.mk ((algebraMap R _ c)⁻¹ * a), congrArg Submodule.Quotient.mk ?_⟩
  have h := algebraMap_pow_ne_zero hc 1
  rw [pow_one] at h
  change c • ((algebraMap R (FractionRing R) c)⁻¹ * a) = a
  rw [Algebra.smul_def, mul_inv_cancel_left₀ h]

end FractionQuotient
