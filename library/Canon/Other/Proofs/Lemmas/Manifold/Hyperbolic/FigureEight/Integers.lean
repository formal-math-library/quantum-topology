import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt

/-!
# The Eisenstein integers inside the complex numbers

The ring `ℤ[ω]`, `ω² + ω + 1 = 0`, its norm, its embedding in `ℂ` with `ω ↦ -1/2 + i √3/2`, the
finiteness of its balls, division with remainder, and the induced map on special linear groups.
-/

noncomputable section

open scoped MatrixGroups ComplexConjugate

namespace Canon

/-- The Eisenstein integers `p + q ω`, `ω² = -1 - ω`. -/
abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) (-1)

namespace EisensteinInt

/-- The complex number `-1/2 + i √3/2`. -/
def omegaComplex : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- `omegaComplex` is a root of `ω² + ω + 1`. -/
theorem omegaComplex_mul_self : omegaComplex * omegaComplex = -1 - omegaComplex := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omegaComplex] <;> linarith

/-- The inclusion of the Eisenstein integers in `ℂ`. -/
def toComplex : EisensteinInt →+* ℂ :=
  (QuadraticAlgebra.lift ⟨omegaComplex, by
    rw [omegaComplex_mul_self]; simp [sub_eq_add_neg]⟩).toRingHom

/-- `p + q ω` goes to `p + q omegaComplex`. -/
theorem toComplex_apply (x : EisensteinInt) :
    toComplex x = x.re + x.im * omegaComplex := by
  simp [toComplex]

/-- The real part of an Eisenstein integer. -/
theorem toComplex_re (x : EisensteinInt) : (toComplex x).re = x.re - x.im / 2 := by
  simp [toComplex_apply, omegaComplex]; ring

/-- The imaginary part of an Eisenstein integer. -/
theorem toComplex_im (x : EisensteinInt) : (toComplex x).im = x.im * (√3 / 2) := by
  simp [toComplex_apply, omegaComplex]

/-- The norm `p² - p q + q²`. -/
def norm (x : EisensteinInt) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

/-- The norm is the square of the absolute value. -/
theorem normSq_toComplex (x : EisensteinInt) : Complex.normSq (toComplex x) = norm x := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.normSq_apply, toComplex_re, toComplex_im, norm]
  push_cast
  linear_combination (x.im : ℝ) ^ 2 / 4 * h

/-- The norm is multiplicative. -/
theorem norm_mul (x y : EisensteinInt) : norm (x * y) = norm x * norm y := by
  simp [norm]; ring

/-- The norm is not negative. -/
theorem norm_nonneg (x : EisensteinInt) : 0 ≤ norm x := by
  unfold norm; nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

/-- Only zero has norm zero. -/
theorem norm_eq_zero {x : EisensteinInt} : norm x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, norm]⟩
  unfold norm at h
  have hi : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
  have hr : x.re = 0 := by rw [hi] at h; nlinarith
  exact QuadraticAlgebra.ext hr hi

/-- A non-zero Eisenstein integer has norm at least one. -/
theorem one_le_norm {x : EisensteinInt} (h : x ≠ 0) : 1 ≤ norm x :=
  (norm_nonneg x).lt_of_ne fun e => h (norm_eq_zero.1 e.symm)

/-- The inclusion in `ℂ` is injective. -/
theorem toComplex_injective : Function.Injective toComplex := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← norm_eq_zero]
  have := normSq_toComplex x
  rw [hx, map_zero] at this
  exact_mod_cast this.symm

/-- A ball contains only finitely many Eisenstein integers. -/
theorem finite_norm_le (B : ℝ) : {x : EisensteinInt | (norm x : ℝ) ≤ B}.Finite := by
  set C : ℤ := 2 * (⌈B⌉₊ : ℤ) + 1 with hC
  refine (((Set.finite_Icc (-C) C).prod (Set.finite_Icc (-C) C)).image
    fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : EisensteinInt)).subset fun x hx => ⟨(x.re, x.im), ?_, rfl⟩
  have h : norm x ≤ (⌈B⌉₊ : ℤ) := by
    exact_mod_cast (show (norm x : ℝ) ≤ (⌈B⌉₊ : ℕ) from le_trans hx (Nat.le_ceil B))
  have hn : (0 : ℤ) ≤ (⌈B⌉₊ : ℤ) := by positivity
  unfold norm at h
  simp only [Set.mem_prod, Set.mem_Icc, hC]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg (2 * x.im - x.re), sq_nonneg (x.re - 1),
      sq_nonneg (x.re + 1), sq_nonneg (x.im - 1), sq_nonneg (x.im + 1)]

/-- Division with remainder: some multiple of `c ≠ 0` differs from `a` by less than `c`. -/
theorem exists_norm_sub_mul_lt (a : EisensteinInt) {c : EisensteinInt} (hc : c ≠ 0) :
    ∃ e, norm (a - e * c) < norm c := by
  set z := toComplex a / toComplex c with hz
  set s : ℝ := 2 * z.im / √3 with hs
  set m : ℝ := z.re + s / 2 with hm
  set e : EisensteinInt := ⟨round m, round s⟩ with he
  refine ⟨e, ?_⟩
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc' : toComplex c ≠ 0 := fun h => hc (toComplex_injective (h.trans (map_zero _).symm))
  have hlt : Complex.normSq (z - toComplex e) < 1 := by
    have him : z.im = s * (√3 / 2) := by rw [hs]; field_simp
    have hre : z.re = m - s / 2 := by rw [hm]; ring
    have key : Complex.normSq (z - toComplex e) = (m - round m) ^ 2 -
        (m - round m) * (s - round s) + (s - round s) ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im, him,
        hre, he]
      linear_combination (s - round s) ^ 2 / 4 * h3
    rw [key]
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_sub_round m)
    obtain ⟨h4, h5⟩ := abs_le.1 (abs_sub_round s)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h5)]
  have key : toComplex (a - e * c) = (z - toComplex e) * toComplex c := by
    rw [map_sub, map_mul, sub_mul, hz, div_mul_cancel₀ _ hc']
  have hlt' : Complex.normSq (toComplex (a - e * c)) < Complex.normSq (toComplex c) := by
    rw [key, map_mul]
    exact mul_lt_of_lt_one_left (Complex.normSq_pos.2 hc') hlt
  rw [normSq_toComplex, normSq_toComplex] at hlt'
  exact_mod_cast hlt'

/-- The inclusion `SL(2, ℤ[ω]) → SL(2, ℂ)`. -/
def toSL : SL(2, EisensteinInt) →* SL(2, ℂ) := Matrix.SpecialLinearGroup.map toComplex

/-- The entries of the included matrix. -/
theorem toSL_apply (g : SL(2, EisensteinInt)) (i j : Fin 2) :
    toSL g i j = toComplex (g i j) := rfl

end EisensteinInt

end Canon
