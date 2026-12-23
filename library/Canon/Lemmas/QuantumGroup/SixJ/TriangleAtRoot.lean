/-
The triangle coefficient of halved colours at the root of unity `e^{2πi/r}`.
-/
import Canon.RepresentationTheory.QuantumGroup.TriangleCoefficient
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The triangle coefficient at the root `e^{2πi/r}`

For natural numbers `a`, `b`, `c` the triangle coefficient `QuantumGroup.triangleCoefficient` of
`(a/2, b/2, c/2)` at `v = e^{2πi/r}` is the principal square root of a quotient of quantum
factorials; on admissible triples it is the factor of the Turaev–Viro `6j`-symbol written with the
factorials `{n}! = ζ_r^n [n]!`. It is symmetric, and some small values are computed.
-/

namespace QuantumGroup

open Finset

/-- The floor of half of a difference of natural numbers, `0` if it is negative, is the half of
the truncated difference, rounded down. -/
theorem floor_half_add_sub (a b c : ℕ) :
    ⌊(a : ℚ) / 2 + (b : ℚ) / 2 - (c : ℚ) / 2⌋₊ = (a + b - c) / 2 := by
  rcases le_total c (a + b) with h | h
  · rw [show (a : ℚ) / 2 + (b : ℚ) / 2 - (c : ℚ) / 2 = ((a + b - c : ℕ) : ℚ) / (2 : ℕ) by
      rw [Nat.cast_sub h]; push_cast; ring, Nat.floor_div_eq_div]
  · have h' : ((a : ℚ) + b) ≤ c := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.floor_of_nonpos (by linarith), Nat.zero_div]

/-- At `v = e^{2πi/r}` the triangle coefficient of the halved colours `(a/2, b/2, c/2)` is the
principal square root of `[(a+b-c)/2]! [(b+c-a)/2]! [(a+c-b)/2]! / [(a+b+c)/2 + 1]!`, for all
natural numbers `a`, `b`, `c`. -/
theorem triangleCoefficient_turaevViroRoot (r a b c : ℕ) :
    triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) =
      (balancedFactorial (turaevViroRoot r) ((a + b - c) / 2) *
        balancedFactorial (turaevViroRoot r) ((b + c - a) / 2) *
          balancedFactorial (turaevViroRoot r) ((a + c - b) / 2) /
            balancedFactorial (turaevViroRoot r) ((a + b + c) / 2 + 1)) ^ (1 / 2 : ℂ) := by
  have key : ∀ n : ℕ, ∏ i ∈ range n, ∑ k ∈ range (i + 1),
      (turaevViroRoot r : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) =
        balancedFactorial (turaevViroRoot r) n := by
    intro n
    refine prod_congr rfl fun i _ => ?_
    have hn : ((i : ℤ) + 1).natAbs = i + 1 := by omega
    simp only [balancedInt, Int.sign_eq_one_of_pos (show (0 : ℤ) < (i : ℤ) + 1 by omega), hn,
      Int.cast_one, one_mul, Units.val_zpow_eq_zpow_val]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    ring
  have hs : ⌊(a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2⌋₊ = (a + b + c) / 2 := by
    rw [show (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 = ((a + b + c : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  simp only [triangleCoefficient, key, floor_half_add_sub, hs]
  congr 2
  ring

/-- For `r ≥ 3` and a triple `(a, b, c)` with the triangle inequalities and an even sum the factor
`ζ_r^{1/2} ({x}! {y}! {w}! / {s + 1}!)^{1/2}`, with `{n}! = ζ_r^n [n]!`, is the triangle coefficient
of the halved colours: the powers of `ζ_r = 2 sin (2π/r)` cancel. -/
theorem zeta_cpow_half_mul_eq_triangleCoefficient (r a b c : ℕ) (hr : 3 ≤ r) (hc : c ≤ a + b)
    (ha : a ≤ b + c) (hb : b ≤ a + c) (he : Even (a + b + c)) :
    (turaevViroZeta r : ℂ) ^ (1 / 2 : ℂ) *
      ((turaevViroZeta r : ℂ) ^ ((a + b - c) / 2) *
          balancedFactorial (turaevViroRoot r) ((a + b - c) / 2) *
        ((turaevViroZeta r : ℂ) ^ ((b + c - a) / 2) *
          balancedFactorial (turaevViroRoot r) ((b + c - a) / 2)) *
        ((turaevViroZeta r : ℂ) ^ ((a + c - b) / 2) *
          balancedFactorial (turaevViroRoot r) ((a + c - b) / 2)) /
        ((turaevViroZeta r : ℂ) ^ ((a + b + c) / 2 + 1) *
          balancedFactorial (turaevViroRoot r) ((a + b + c) / 2 + 1))) ^ (1 / 2 : ℂ) =
      triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) := by
  rw [triangleCoefficient_turaevViroRoot]
  have hζ := turaevViroZeta_pos_of_three_le r hr
  have hζ' : (turaevViroZeta r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hζ.ne'
  obtain ⟨k, hk⟩ := he
  have hu : (a + b + c) / 2 + 1 = (a + b - c) / 2 + (b + c - a) / 2 + (a + c - b) / 2 + 1 := by
    omega
  rw [hu]
  generalize (a + b - c) / 2 = x
  generalize (b + c - a) / 2 = y
  generalize (a + c - b) / 2 = w
  set ζ : ℂ := (turaevViroZeta r : ℂ) with hζdef
  set F := balancedFactorial (turaevViroRoot r)
  have hP : ζ ^ x * ζ ^ y * ζ ^ w ≠ 0 := by simp [hζ']
  rw [show ζ ^ x * F x * (ζ ^ y * F y) * (ζ ^ w * F w) = (ζ ^ x * ζ ^ y * ζ ^ w) *
      (F x * F y * F w) by ring,
    show ζ ^ (x + y + w + 1) * F (x + y + w + 1) = (ζ ^ x * ζ ^ y * ζ ^ w * ζ) *
      F (x + y + w + 1) by ring,
    mul_div_mul_comm, div_mul_cancel_left₀ hP, hζdef, ← Complex.ofReal_inv,
    ofReal_mul_cpow_of_pos (inv_pos.2 hζ), ← mul_assoc,
    ← Complex.mul_cpow_ofReal_nonneg hζ.le (inv_nonneg.2 hζ.le), ← Complex.ofReal_mul,
    mul_inv_cancel₀ hζ.ne', Complex.ofReal_one, Complex.one_cpow, one_mul]

/-- The triangle normalisation does not depend on the order of the first two colours. -/
theorem triangleCoefficient_turaevViroRoot_comm (r a b c : ℕ) :
    triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) =
      triangleCoefficient (turaevViroRoot r) ((b : ℚ) / 2) ((a : ℚ) / 2) ((c : ℚ) / 2) := by
  rw [triangleCoefficient_turaevViroRoot, triangleCoefficient_turaevViroRoot]
  rw [show b + a - c = a + b - c by omega, show b + a + c = a + b + c by omega]
  congr 2
  ring

/-- The triangle normalisation is invariant under cyclic permutation of the colours. -/
theorem triangleCoefficient_turaevViroRoot_rotate (r a b c : ℕ) :
    triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) =
      triangleCoefficient (turaevViroRoot r) ((b : ℚ) / 2) ((c : ℚ) / 2) ((a : ℚ) / 2) := by
  rw [triangleCoefficient_turaevViroRoot, triangleCoefficient_turaevViroRoot]
  rw [show c + a - b = a + c - b by omega, show b + a - c = a + b - c by omega,
    show b + c + a = a + b + c by omega]
  congr 2
  ring

/-- The triangle coefficient of `(0, 0, 0)` is `1`. -/
theorem triangleCoefficient_turaevViroRoot_zero (r : ℕ) : (triangleCoefficient (turaevViroRoot r)
    (((0 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)) = 1 := by
  rw [triangleCoefficient_turaevViroRoot r 0 0 0, show (0 + 0 - 0) / 2 = 0 from rfl, show
      (0 + 0 + 0) / 2 + 1 = 1 from rfl,
    balancedFactorial_zero, balancedFactorial_one]
  norm_num

/-- For odd `r ≥ 5` the square of the triangle normalisation of `(2, 2, 0)` is `1/[3]`. -/
theorem triangleCoefficient_turaevViroRoot_two_two_zero_sq {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r) :
    (triangleCoefficient (turaevViroRoot r) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
        (((0 : ℕ) : ℚ) / 2)) ^ 2 = (balancedInt (turaevViroRoot r) 3)⁻¹ := by
  have h2 : balancedInt (turaevViroRoot r) 2 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero hodd (n := 2) (by norm_num) (by omega)
  rw [triangleCoefficient_turaevViroRoot r 2 2 0, cpow_half_sq, show (2 + 2 - 0) / 2 = 2 from rfl,
    show (2 + 0 - 2) / 2 = 0 from rfl, show (2 + 2 + 0) / 2 + 1 = 3 from rfl,
    balancedFactorial_zero, balancedFactorial_two, balancedFactorial_three]
  field_simp

/-- The square of the triangle coefficient of `(1, 1, 1)` is `1/[4]!`. -/
theorem triangleCoefficient_turaevViroRoot_two_two_two_sq (r : ℕ) :
    (triangleCoefficient (turaevViroRoot r) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
        (((2 : ℕ) : ℚ) / 2)) ^ 2 =
      (balancedInt (turaevViroRoot r) 2 * balancedInt (turaevViroRoot r) 3 *
        balancedInt (turaevViroRoot r) 4)⁻¹ := by
  rw [triangleCoefficient_turaevViroRoot r 2 2 2, cpow_half_sq, show (2 + 2 - 2) / 2 = 1 from rfl,
    show (2 + 2 + 2) / 2 + 1 = 4 from rfl, balancedFactorial_one, balancedFactorial_four]
  norm_num

end QuantumGroup
