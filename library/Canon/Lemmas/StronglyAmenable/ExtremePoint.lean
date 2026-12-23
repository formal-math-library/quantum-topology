import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme points among the tracial states of a star-algebra

A tracial state `τ` of a complex star-algebra is an extreme point of the convex set of tracial
states exactly when every positive trace that it dominates is a multiple of it. The algebra has no
norm, and no Cauchy–Schwarz inequality is needed: if `φ` is dominated by `τ` and `r = φ 1`, then `τ`
is the midpoint of the two tracial states `τ + (φ - r τ)` and `τ - (φ - r τ)`.

## Main results

* `ComparisonTheorems.StronglyAmenable.mem_extremePoints_iff_forall_dominated`: the equivalence.
-/

open scoped ComplexOrder

namespace ComparisonTheorems.StronglyAmenable

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A complex number lies between `0` and a complex number `z ≥ 0` exactly when it is a real number
between `0` and the real part of `z`. -/
theorem exists_mem_Icc_re_iff {w z : ℂ} (hz : 0 ≤ z) :
    (∃ r ∈ Set.Icc (0 : ℝ) z.re, w = r) ↔ 0 ≤ w ∧ w ≤ z := by
  constructor
  · rintro ⟨r, ⟨h0, h1⟩, rfl⟩
    exact ⟨Complex.zero_le_real.2 h0, Complex.le_def.2 ⟨h1, (Complex.nonneg_iff.1 hz).2⟩⟩
  · rintro ⟨h0, h1⟩
    exact ⟨w.re, ⟨(Complex.nonneg_iff.1 h0).1, (Complex.le_def.1 h1).1⟩,
      Complex.ext rfl (Complex.nonneg_iff.1 h0).2.symm⟩

/-- **Extreme points of the tracial states.** Let `τ` be a tracial state of a complex star-algebra
`A`: `τ 1 = 1`, `τ (x * y) = τ (y * x)` and `τ (star x * x) ≥ 0`. It is an extreme point of the
convex set of all such functionals exactly when every linear functional `φ` on `A` with
`φ (x * y) = φ (y * x)` whose value at each `star x * x` is a real number between `0` and
`τ (star x * x)` is a scalar multiple of `τ`. -/
theorem mem_extremePoints_iff_forall_dominated {τ : A →ₗ[ℂ] ℂ} (h1 : τ 1 = 1)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hpos : ∀ x, 0 ≤ τ (star x * x)) :
    τ ∈ Set.extremePoints ℝ {φ : A →ₗ[ℂ] ℂ |
        φ 1 = 1 ∧ (∀ x y, φ (x * y) = φ (y * x)) ∧ ∀ x, 0 ≤ φ (star x * x)} ↔
      ∀ φ : A →ₗ[ℂ] ℂ, (∀ x y, φ (x * y) = φ (y * x)) →
        (∀ x, ∃ r ∈ Set.Icc (0 : ℝ) (τ (star x * x)).re, φ (star x * x) = r) →
        ∃ c : ℂ, ∀ x, φ x = c * τ x := by
  constructor
  · intro h φ hφ hle
    have hle' := fun x => (exists_mem_Icc_re_iff (hpos x)).1 (hle x)
    obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := hle 1
    rw [star_one, one_mul] at hr hr1
    rw [h1, Complex.one_re] at hr1
    -- the two tracial states with midpoint `τ`
    have hadd : ∀ x, 0 ≤ (τ + (φ - (r : ℂ) • τ)) (star x * x) := fun x => by
      have h2 : (τ + (φ - (r : ℂ) • τ)) (star x * x) =
          ((1 - r : ℝ) : ℂ) * τ (star x * x) + φ (star x * x) := by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [h2]
      exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 (sub_nonneg.2 hr1)) (hpos x))
        (hle' x).1
    have hsub : ∀ x, 0 ≤ (τ - (φ - (r : ℂ) • τ)) (star x * x) := fun x => by
      have h2 : (τ - (φ - (r : ℂ) • τ)) (star x * x) =
          (τ (star x * x) - φ (star x * x)) + (r : ℂ) * τ (star x * x) := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [h2]
      exact add_nonneg (sub_nonneg.2 (hle' x).2)
        (mul_nonneg (Complex.zero_le_real.2 hr0) (hpos x))
    have hmid : (1 / 2 : ℝ) • (τ + (φ - (r : ℂ) • τ)) + (1 / 2 : ℝ) • (τ - (φ - (r : ℂ) • τ)) =
        τ := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ τ, smul_smul]
      norm_num
    have key := (mem_extremePoints_iff_left.1 h).2 (τ + (φ - (r : ℂ) • τ))
      ⟨by simp [h1, hr], fun x y => by simp [hτ x y, hφ x y], hadd⟩ (τ - (φ - (r : ℂ) • τ))
      ⟨by simp [h1, hr], fun x y => by simp [hτ x y, hφ x y], hsub⟩
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
    refine ⟨r, fun x => ?_⟩
    have h2 := LinearMap.congr_fun key x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    linear_combination h2
  · intro h
    refine mem_extremePoints_iff_left.2 ⟨⟨h1, hτ, hpos⟩, fun σ hσ ρ hρ hseg => ?_⟩
    obtain ⟨s, t, hs, ht, hst, hsum⟩ := hseg
    have hval : ∀ x, τ x = (s : ℂ) * σ x + (t : ℂ) * ρ x := fun x => by
      rw [← hsum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        Complex.real_smul, Complex.real_smul]
    have hs0 := Complex.zero_le_real.2 hs.le
    obtain ⟨c, hc⟩ := h ((s : ℂ) • σ)
      (fun x y => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hσ.2.1 x y])
      fun x => (exists_mem_Icc_re_iff (hpos x)).2 ⟨mul_nonneg hs0 (hσ.2.2 x), by
        rw [hval, LinearMap.smul_apply, smul_eq_mul]
        exact le_add_of_nonneg_right (mul_nonneg (Complex.zero_le_real.2 ht.le) (hρ.2.2 x))⟩
    have hc1 := hc 1
    rw [LinearMap.smul_apply, hσ.1, h1, smul_eq_mul, mul_one, mul_one] at hc1
    ext x
    have h2 := hc x
    rw [LinearMap.smul_apply, smul_eq_mul, ← hc1] at h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h2

end ComparisonTheorems.StronglyAmenable
