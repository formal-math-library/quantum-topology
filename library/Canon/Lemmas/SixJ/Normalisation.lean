/-
The tetrahedral and trihedral coefficients and Racah's formula.
-/
import Canon.Lemmas.Checks.QuantumGroup.TetrahedralSymmetry
import Canon.TuraevViro.Coefficient
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The tetrahedral coefficients and Racah's formula

When the quantum factorials are real and positive, the tetrahedral coefficient is Racah's formula
times the square root of the absolute value of the trihedral coefficients of the four faces.

* `SixJ.Normalisation.tet_eq`
* `SixJ.Normalisation.racahFormula_eq_mul`: the normalisation of the recoupling coefficients.
-/

open QuantumGroup
open TuraevViro (Admissible theta tet)
open Checks.TetrahedralSymmetry (face raSum racahFormula_eq racahFormula_swap₂ racahFormula_swap₃)

namespace SixJ.Normalisation

variable (fact : ℕ → ℝ)

/-- The absolute value of a trihedral coefficient whose quantum factorials are `fact`. -/
noncomputable def absTheta (i j k : ℕ) : ℝ :=
  fact ((i + j - k) / 2) * fact ((j + k - i) / 2) * fact ((k + i - j) / 2) *
    fact ((i + j + k) / 2 + 1) / (fact i * fact j * fact k)

/-- The absolute value does not change when the colours are permuted cyclically. -/
theorem absTheta_rotate (i j k : ℕ) : absTheta fact j k i = absTheta fact i j k := by
  rw [absTheta, absTheta, show j + k + i = i + j + k by omega]
  ring

/-- The absolute value does not change when two colours are exchanged. -/
theorem absTheta_swap (i j k : ℕ) : absTheta fact j i k = absTheta fact i j k := by
  rw [absTheta, absTheta, add_comm j i, add_comm i k, add_comm k j]
  ring

/-- Half of a sum of three natural numbers, rounded down. -/
theorem floor_half_add_add (i j k : ℕ) : ⌊(i / 2 + j / 2 + k / 2 : ℚ)⌋₊ = (i + j + k) / 2 := by
  rw [show (i / 2 + j / 2 + k / 2 : ℚ) = ((i + j + k : ℕ) : ℚ) / (2 : ℕ) by push_cast; ring,
    Nat.floor_div_eq_div]

/-- Half of a sum of four natural numbers, rounded down. -/
theorem floor_half_add_add_add (i j k l : ℕ) :
    ⌊(i / 2 + j / 2 + k / 2 + l / 2 : ℚ)⌋₊ = (i + j + k + l) / 2 := by
  rw [show (i / 2 + j / 2 + k / 2 + l / 2 : ℚ) = ((i + j + k + l : ℕ) : ℚ) / (2 : ℕ) by
    push_cast; ring, Nat.floor_div_eq_div]

variable {fact} {r i j k l m n : ℕ} (hpos : ∀ j < r, 0 < fact j)
include hpos

/-- The absolute value is positive for an admissible triple. -/
theorem absTheta_pos (h : Admissible r i j k) : 0 < absTheta fact i j k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h7⟩ := h
  have := hpos ((i + j - k) / 2) (by omega)
  have := hpos ((j + k - i) / 2) (by omega)
  have := hpos ((k + i - j) / 2) (by omega)
  have := hpos ((i + j + k) / 2 + 1) (by omega)
  have := hpos i (by omega)
  have := hpos j (by omega)
  have := hpos k (by omega)
  rw [absTheta]
  positivity

/-- The factor of a face in Racah's formula, times the square root of the absolute value. -/
theorem face_mul_sqrt_absTheta (h : Admissible r i j k) :
    face fact (i / 2) (j / 2) (k / 2) * √(absTheta fact i j k) =
      fact ((i + j - k) / 2) * fact ((j + k - i) / 2) * fact ((k + i - j) / 2) /
        √(fact i * fact j * fact k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h7⟩ := h
  have e1 := hpos ((i + j - k) / 2) (by omega)
  have e2 := hpos ((j + k - i) / 2) (by omega)
  have e3 := hpos ((k + i - j) / 2) (by omega)
  have e4 := hpos ((i + j + k) / 2 + 1) (by omega)
  have e5 := hpos i (by omega)
  have e6 := hpos j (by omega)
  have e7 := hpos k (by omega)
  have f1 : ⌊(i / 2 + j / 2 - k / 2 : ℚ)⌋₊ = (i + j - k) / 2 := by
    rw [show (i / 2 + j / 2 - k / 2 : ℚ) = ((i + j - k : ℕ) : ℚ) / (2 : ℕ) by
      rw [Nat.cast_sub h4]; push_cast; ring, Nat.floor_div_eq_div]
  have f2 : ⌊(i / 2 - j / 2 + k / 2 : ℚ)⌋₊ = (k + i - j) / 2 := by
    rw [show (i / 2 - j / 2 + k / 2 : ℚ) = ((k + i - j : ℕ) : ℚ) / (2 : ℕ) by
      rw [Nat.cast_sub h6]; push_cast; ring, Nat.floor_div_eq_div]
  have f3 : ⌊(-(i / 2) + j / 2 + k / 2 : ℚ)⌋₊ = (j + k - i) / 2 := by
    rw [show (-(i / 2) + j / 2 + k / 2 : ℚ) = ((j + k - i : ℕ) : ℚ) / (2 : ℕ) by
      rw [Nat.cast_sub h5]; push_cast; ring, Nat.floor_div_eq_div]
  rw [face, f1, f2, f3, floor_half_add_add, absTheta, ← Real.sqrt_mul (by positivity)]
  rw [show fact ((i + j - k) / 2) * fact ((k + i - j) / 2) * fact ((j + k - i) / 2) /
      fact ((i + j + k) / 2 + 1) * (fact ((i + j - k) / 2) * fact ((j + k - i) / 2) *
        fact ((k + i - j) / 2) * fact ((i + j + k) / 2 + 1) / (fact i * fact j * fact k)) =
      (fact ((i + j - k) / 2) * fact ((j + k - i) / 2) * fact ((k + i - j) / 2)) ^ 2 /
        (fact i * fact j * fact k) by field_simp]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

/-- **The tetrahedral coefficient** is Racah's formula times the square root of the absolute value
of the trihedral coefficients of the four faces. -/
theorem tet_eq {A : ℂˣ} (hfact : ∀ j, QuantumGroup.qFactorial (A ^ 2) j = (fact j : ℂ))
    (h₁ : Admissible r i j k) (h₂ : Admissible r i m n) (h₃ : Admissible r l j n)
    (h₄ : Admissible r l m k) :
    tet A i j k l m n = (racahFormula fact ![(i : ℚ) / 2, j / 2, k / 2, l / 2, m / 2, n / 2] *
      √(absTheta fact i j k * absTheta fact i m n * absTheta fact l j n * absTheta fact l m k) :
        ℝ) := by
  have p := hpos
  rw [racahFormula_eq]
  simp only [Matrix.cons_val]
  rw [Real.sqrt_mul (by have := absTheta_pos p h₁; have := absTheta_pos p h₂;
                        have := absTheta_pos p h₃; positivity),
    Real.sqrt_mul (by have := absTheta_pos p h₁; have := absTheta_pos p h₂; positivity),
    Real.sqrt_mul (absTheta_pos p h₁).le]
  have e1 := face_mul_sqrt_absTheta p h₁
  have e2 := face_mul_sqrt_absTheta p h₂
  have e3 := face_mul_sqrt_absTheta p h₃
  have e4 := face_mul_sqrt_absTheta p h₄
  have e5 : tet A i j k l m n = ((∏ a : Fin 4, ∏ b : Fin 3,
      fact (![(i + j + l + m) / 2, (i + k + l + n) / 2, (j + k + m + n) / 2] b -
        ![(i + j + k) / 2, (i + m + n) / 2, (j + l + n) / 2, (k + l + m) / 2] a)) /
      (fact i * fact j * fact k * fact l * fact m * fact n) *
      raSum fact ((i + j + k) / 2) ((i + m + n) / 2) ((j + l + n) / 2) ((k + l + m) / 2)
        ((i + j + l + m) / 2) ((i + k + l + n) / 2) ((j + k + m + n) / 2) : ℝ) := by
    simp only [tet, hfact, raSum, min_assoc]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h₁
  obtain ⟨-, b2, b3, b4, b5, b6, b7, b8⟩ := h₂
  obtain ⟨c1, -, -, c4, c5, c6, c7, c8⟩ := h₃
  obtain ⟨-, -, -, d4, d5, d6, d7, d8⟩ := h₄
  rw [Nat.even_iff] at a7 b7 c7 d7
  have i0 := hpos i (by omega)
  have j0 := hpos j (by omega)
  have k0 := hpos k (by omega)
  have l0 := hpos l (by omega)
  have m0 := hpos m (by omega)
  have n0 := hpos n (by omega)
  have e6 : √(fact i * fact j * fact k) * √(fact i * fact m * fact n) *
      √(fact l * fact j * fact n) * √(fact l * fact m * fact k) =
      fact i * fact j * fact k * fact l * fact m * fact n := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (show 0 ≤ fact i * fact j * fact k * fact l *
        fact m * fact n by positivity)]
    congr 1
    ring
  rw [e5, Complex.ofReal_inj, floor_half_add_add, floor_half_add_add, floor_half_add_add,
    floor_half_add_add, floor_half_add_add_add, floor_half_add_add_add, floor_half_add_add_add,
    show (j + l + n) / 2 = (l + j + n) / 2 by omega,
    show (k + l + m) / 2 = (l + m + k) / 2 by omega]
  rw [show ∀ f₁ f₂ f₃ f₄ s t₁ t₂ t₃ t₄ : ℝ, f₁ * f₂ * f₃ * f₄ * s * (t₁ * t₂ * t₃ * t₄) =
    (f₁ * t₁) * (f₂ * t₂) * (f₃ * t₃) * (f₄ * t₄) * s from fun _ _ _ _ _ _ _ _ _ => by ring,
    e1, e2, e3, e4, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, e6]
  congr 2
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  rw [show (i + j + l + m) / 2 - (i + j + k) / 2 = (l + m - k) / 2 by omega,
    show (i + k + l + n) / 2 - (i + j + k) / 2 = (n + l - j) / 2 by omega,
    show (j + k + m + n) / 2 - (i + j + k) / 2 = (m + n - i) / 2 by omega,
    show (i + j + l + m) / 2 - (i + m + n) / 2 = (l + j - n) / 2 by omega,
    show (i + k + l + n) / 2 - (i + m + n) / 2 = (k + l - m) / 2 by omega,
    show (j + k + m + n) / 2 - (i + m + n) / 2 = (j + k - i) / 2 by omega,
    show (i + j + l + m) / 2 - (l + j + n) / 2 = (i + m - n) / 2 by omega,
    show (i + k + l + n) / 2 - (l + j + n) / 2 = (k + i - j) / 2 by omega,
    show (j + k + m + n) / 2 - (l + j + n) / 2 = (m + k - l) / 2 by omega,
    show (i + j + l + m) / 2 - (l + m + k) / 2 = (i + j - k) / 2 by omega,
    show (i + k + l + n) / 2 - (l + m + k) / 2 = (n + i - m) / 2 by omega,
    show (j + k + m + n) / 2 - (l + m + k) / 2 = (j + n - l) / 2 by omega]
  ring

variable {a b c d : ℕ} {A : ℂˣ} (hfact : ∀ j, QuantumGroup.qFactorial (A ^ 2) j = (fact j : ℂ))
include hfact

omit hpos in
/-- The trihedral coefficient is its absolute value up to the sign of the half sum. -/
theorem theta_eq : theta A i j k = (-1) ^ ((i + j + k) / 2) * (absTheta fact i j k : ℂ) := by
  simp only [theta, hfact, absTheta]
  push_cast
  ring

/-- **The coefficient of a recoupling** is Racah's formula in the normalisation with tetrahedral
symmetry. -/
theorem racahFormula_eq_mul (h₁ : Admissible r a b m) (h₂ : Admissible r m c d)
    (h₃ : Admissible r b c n) (h₄ : Admissible r a n d)
    (hm : QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) ≠ 0) :
    (racahFormula fact ![(a : ℚ) / 2, b / 2, m / 2, c / 2, d / 2, n / 2] : ℂ) =
      (-1) ^ ((a + b + c + d) / 2) / QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) *
        √‖theta A a b m * theta A m c d / (theta A b c n * theta A a n d)‖ *
        ((-1) ^ m * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) * tet A m c d n a b /
          (theta A a b m * theta A m c d)) := by
  have g₃ : Admissible r n c b := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h₃
    exact ⟨h3, h2, h1, by omega, by omega, by omega, by rwa [show n + c + b = b + c + n by omega],
      by omega⟩
  have g₄ : Admissible r n a d := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h₄
    exact ⟨h2, h1, h3, by omega, by omega, by omega, by rwa [show n + a + d = a + n + d by omega],
      by omega⟩
  have g₁ : Admissible r m a b := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h₁
    exact ⟨h3, h1, h2, by omega, by omega, by omega, by rwa [show m + a + b = a + b + m by omega],
      by omega⟩
  have x0 := absTheta_pos hpos h₁
  have y0 := absTheta_pos hpos h₂
  have z0 := absTheta_pos hpos h₃
  have w0 := absTheta_pos hpos h₄
  have e1 : absTheta fact m a b = absTheta fact a b m := (absTheta_rotate _ _ _ _).symm
  have e2 : absTheta fact n c b = absTheta fact b c n :=
    (absTheta_rotate _ _ _ _).symm.trans (absTheta_swap _ _ _ _)
  have e3 : absTheta fact n a d = absTheta fact a n d := absTheta_swap _ _ _ _
  have e4 : racahFormula fact ![(m : ℚ) / 2, c / 2, d / 2, n / 2, a / 2, b / 2] =
      racahFormula fact ![(a : ℚ) / 2, b / 2, m / 2, c / 2, d / 2, n / 2] := by
    rw [← racahFormula_swap₃, racahFormula_swap₂]
  rw [tet_eq hpos hfact h₂ g₁ g₃ g₄, e1, e2, e3, e4]
  simp only [theta_eq hfact]
  generalize racahFormula fact ![(a : ℚ) / 2, b / 2, m / 2, c / 2, d / 2, n / 2] = R
  generalize absTheta fact a b m = x at *
  generalize absTheta fact m c d = y at *
  generalize absTheta fact b c n = z at *
  generalize absTheta fact a n d = w at *
  have e5 : √(x * y / (z * w)) * √(y * x * z * w) = x * y := by
    rw [← Real.sqrt_mul (by positivity), show x * y / (z * w) * (y * x * z * w) = (x * y) ^ 2 by
      field_simp, Real.sqrt_sq (by positivity)]
  have e6 : ‖(-1) ^ ((a + b + m) / 2) * (x : ℂ) * ((-1) ^ ((m + c + d) / 2) * y) /
      ((-1) ^ ((b + c + n) / 2) * z * ((-1) ^ ((a + n + d) / 2) * w))‖ = x * y / (z * w) := by
    simp [abs_of_pos, *]
  have e7 : ((-1) ^ ((a + b + c + d) / 2) * (-1) ^ m : ℂ) =
      (-1) ^ ((a + b + m) / 2) * (-1) ^ ((m + c + d) / 2) := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := h₁
    obtain ⟨-, -, -, -, -, -, h8, -⟩ := h₂
    rw [Nat.even_iff] at h7 h8
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have e8 : (√(x * y / (z * w)) * √(y * x * z * w) : ℂ) = x * y := by exact_mod_cast e5
  have x1 : (x : ℂ) ≠ 0 := by exact_mod_cast x0.ne'
  have y1 : (y : ℂ) ≠ 0 := by exact_mod_cast y0.ne'
  have s1 : ∀ t : ℕ, ((-1) ^ t : ℂ) ≠ 0 := fun t => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [e6, Complex.ofReal_mul, div_mul_eq_mul_div, div_mul_div_comm, eq_div_iff (mul_ne_zero hm
    (mul_ne_zero (mul_ne_zero (s1 _) x1) (mul_ne_zero (s1 _) y1)))]
  linear_combination (-(R : ℂ) * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) * x * y) * e7 -
    ((-1) ^ ((a + b + c + d) / 2) * (-1) ^ m * R * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ)) * e8

end SixJ.Normalisation
