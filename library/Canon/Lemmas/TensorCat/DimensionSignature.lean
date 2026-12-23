import Canon.Lemmas.TensorCat.CyclotomicEmbedding
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The sign of a conjugate of the square root of the global dimension

For a field automorphism `σ` of `ℂ` and a totally positive number `x` the image `σ x` is a
positive real number, so `σ` maps the positive square root of `x` to a non-zero real number,
whose sign is the signature of `x` at `σ` of Ng, Rowell, Wang and Zhang.

* `TensorCat.exists_pos_ringEquiv_eq_of_isTotallyPositiveB`: the image is a positive real;
* `TensorCat.exists_ne_zero_ringEquiv_sqrt_eq`: the image of the square root is real;
* `TensorCat.sign_ringEquiv_sqrt_mul`: the signature is multiplicative;
* `TensorCat.sign_ringEquiv_sqrt_eq_of_mul_sq_eq`: it only depends on the class modulo squares
  of totally positive numbers;
* `TensorCat.sign_ringEquiv_sqrt_sq`: it is `1` at the square of a totally positive number.
-/

namespace TensorCat

variable {x y : ℂ}

/-- A field automorphism of `ℂ` maps a totally positive number to a positive real number. -/
theorem exists_pos_ringEquiv_eq_of_isTotallyPositiveB (hx : IsTotallyPositiveB x) (σ : ℂ ≃+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ σ x = (r : ℂ) :=
  exists_pos_map_of_isTotallyPositiveB hx ⊤ (Subfield.mem_top x)
    (σ.toRingHom.comp (⊤ : Subfield ℂ).subtype)

/-- A totally positive number is the positive real number that is its real part. -/
theorem re_pos_and_eq_of_isTotallyPositiveB (hx : IsTotallyPositiveB x) :
    0 < x.re ∧ x = (x.re : ℂ) := by
  obtain ⟨r, hr, h⟩ := exists_pos_ringEquiv_eq_of_isTotallyPositiveB hx (RingEquiv.refl ℂ)
  rw [RingEquiv.refl_apply] at h
  subst h
  simpa using hr

/-- A field automorphism maps the positive square root of a totally positive number to a
non-zero real number. -/
theorem exists_ne_zero_ringEquiv_sqrt_eq (hx : IsTotallyPositiveB x) (σ : ℂ ≃+* ℂ) :
    ∃ r : ℝ, r ≠ 0 ∧ σ (Real.sqrt x.re : ℂ) = (r : ℂ) := by
  obtain ⟨hxre, hxeq⟩ := re_pos_and_eq_of_isTotallyPositiveB hx
  obtain ⟨s, hs, hsσ⟩ := exists_pos_ringEquiv_eq_of_isTotallyPositiveB hx σ
  have h : σ (Real.sqrt x.re : ℂ) ^ 2 = ((Real.sqrt s : ℝ) : ℂ) ^ 2 := by
    rw [← map_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt hxre.le,
      Real.sq_sqrt hs.le, ← hxeq, hsσ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨Real.sqrt s, (Real.sqrt_pos.mpr hs).ne', h⟩
  · exact ⟨-Real.sqrt s, neg_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne', by rw [h, Complex.ofReal_neg]⟩

/-- The signature of totally positive numbers is multiplicative. -/
theorem sign_ringEquiv_sqrt_mul (hx : IsTotallyPositiveB x) (hy : IsTotallyPositiveB y)
    (σ : ℂ ≃+* ℂ) :
    SignType.sign (σ (Real.sqrt (x * y).re : ℂ)).re =
      SignType.sign (σ (Real.sqrt x.re : ℂ)).re * SignType.sign (σ (Real.sqrt y.re : ℂ)).re := by
  obtain ⟨hxre, hxeq⟩ := re_pos_and_eq_of_isTotallyPositiveB hx
  obtain ⟨hyre, hyeq⟩ := re_pos_and_eq_of_isTotallyPositiveB hy
  obtain ⟨r, -, hr⟩ := exists_ne_zero_ringEquiv_sqrt_eq hx σ
  obtain ⟨s, -, hs⟩ := exists_ne_zero_ringEquiv_sqrt_eq hy σ
  have hre : (x * y).re = x.re * y.re := by
    rw [hxeq, hyeq]; simp
  rw [hre, Real.sqrt_mul hxre.le, Complex.ofReal_mul, map_mul, hr, hs, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, sign_mul]

/-- Totally positive numbers which differ by squares of totally positive numbers have the same
signature. -/
theorem sign_ringEquiv_sqrt_eq_of_mul_sq_eq (hx : IsTotallyPositiveB x)
    (hy : IsTotallyPositiveB y) {a b : ℂ} (ha : IsTotallyPositiveB a)
    (hb : IsTotallyPositiveB b) (h : x * a ^ 2 = y * b ^ 2) (σ : ℂ ≃+* ℂ) :
    SignType.sign (σ (Real.sqrt x.re : ℂ)).re = SignType.sign (σ (Real.sqrt y.re : ℂ)).re := by
  obtain ⟨hxre, hxeq⟩ := re_pos_and_eq_of_isTotallyPositiveB hx
  obtain ⟨hyre, hyeq⟩ := re_pos_and_eq_of_isTotallyPositiveB hy
  obtain ⟨hare, haeq⟩ := re_pos_and_eq_of_isTotallyPositiveB ha
  obtain ⟨hbre, hbeq⟩ := re_pos_and_eq_of_isTotallyPositiveB hb
  obtain ⟨r, -, hr⟩ := exists_ne_zero_ringEquiv_sqrt_eq hx σ
  obtain ⟨s, -, hs⟩ := exists_ne_zero_ringEquiv_sqrt_eq hy σ
  obtain ⟨p, hp, hpσ⟩ := exists_pos_ringEquiv_eq_of_isTotallyPositiveB ha σ
  obtain ⟨q, hq, hqσ⟩ := exists_pos_ringEquiv_eq_of_isTotallyPositiveB hb σ
  have h2 : x.re * a.re ^ 2 = y.re * b.re ^ 2 := by
    have h' := h
    rw [hxeq, hyeq, haeq, hbeq] at h'
    exact_mod_cast h'
  have h3 : Real.sqrt x.re * a.re = Real.sqrt y.re * b.re := by
    have h' := congrArg Real.sqrt h2
    rwa [Real.sqrt_mul hxre.le, Real.sqrt_mul hyre.le, Real.sqrt_sq hare.le,
      Real.sqrt_sq hbre.le] at h'
  have h4 := congrArg σ (congrArg Complex.ofReal h3)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, map_mul, map_mul, hr, hs, ← haeq, ← hbeq, hpσ,
    hqσ, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at h4
  rw [hr, hs, Complex.ofReal_re, Complex.ofReal_re]
  have h5 := congrArg SignType.sign h4
  rwa [sign_mul, sign_mul, sign_pos hp, sign_pos hq, mul_one, mul_one] at h5

/-- The signature of the square of a totally positive number is `1`. -/
theorem sign_ringEquiv_sqrt_sq (hx : IsTotallyPositiveB x) (σ : ℂ ≃+* ℂ) :
    SignType.sign (σ (Real.sqrt (x ^ 2).re : ℂ)).re = 1 := by
  obtain ⟨hxre, hxeq⟩ := re_pos_and_eq_of_isTotallyPositiveB hx
  obtain ⟨p, hp, hpσ⟩ := exists_pos_ringEquiv_eq_of_isTotallyPositiveB hx σ
  have hre : (x ^ 2).re = x.re ^ 2 := by
    rw [hxeq]; simp [sq]
  rw [hre, Real.sqrt_sq hxre.le, ← hxeq, hpσ, Complex.ofReal_re, sign_pos hp]

end TensorCat
