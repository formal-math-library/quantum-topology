import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.Coding
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Exact numbers in `ℤ[√φ][√-q]`

For the golden ratio `φ` and a natural number `q`, elements of `ℤ[s][u]` with `s ^ 2 = φ` and
`u ^ 2 = -q` are stored by their eight coordinates, with operations on coordinates that the
kernel evaluates. They have values in the complex numbers, a conjugation and a test of
positivity on the elements of `ℤ[φ]`.

## Main definitions

* `FarTopology.Subfactor.GoldenRoot`: the elements of `ℤ[√φ]`.
* `FarTopology.Subfactor.GoldenCell q`: the elements of `ℤ[√φ][√-q]`, with their coding
  `FarTopology.Subfactor.GoldenCell.coding`.

## Main results

* `FarTopology.Subfactor.GoldenCell.isValuation_value`
* `FarTopology.Subfactor.GoldenCell.value_pos_of_isPos`
-/

open SmallIndexSubfactors
open scoped ComplexConjugate ComplexOrder

namespace FarTopology.Subfactor

/-- An element `c₀ + c₁ s + c₂ s² + c₃ s³` of `ℤ[s]`, `s⁴ = s² + 1`. -/
structure GoldenRoot where
  /-- The coefficient of `1`. -/
  c₀ : ℤ
  /-- The coefficient of `s`. -/
  c₁ : ℤ
  /-- The coefficient of `s ^ 2`. -/
  c₂ : ℤ
  /-- The coefficient of `s ^ 3`. -/
  c₃ : ℤ
deriving DecidableEq

namespace GoldenRoot

instance : Zero GoldenRoot :=
  ⟨⟨0, 0, 0, 0⟩⟩

instance : One GoldenRoot :=
  ⟨⟨1, 0, 0, 0⟩⟩

instance : Add GoldenRoot :=
  ⟨fun x y => ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩⟩

instance : Neg GoldenRoot :=
  ⟨fun x => ⟨-x.c₀, -x.c₁, -x.c₂, -x.c₃⟩⟩

instance : Mul GoldenRoot :=
  ⟨fun x y =>
    let p₄ := x.c₁ * y.c₃ + x.c₂ * y.c₂ + x.c₃ * y.c₁
    let p₅ := x.c₂ * y.c₃ + x.c₃ * y.c₂
    let p₆ := x.c₃ * y.c₃
    ⟨x.c₀ * y.c₀ + p₄ + p₆,
      x.c₀ * y.c₁ + x.c₁ * y.c₀ + p₅,
      x.c₀ * y.c₂ + x.c₁ * y.c₁ + x.c₂ * y.c₀ + p₄ + 2 * p₆,
      x.c₀ * y.c₃ + x.c₁ * y.c₂ + x.c₂ * y.c₁ + x.c₃ * y.c₀ + p₅⟩⟩

/-- The square root of the golden ratio. -/
noncomputable def root : ℝ :=
  Real.sqrt ((1 + Real.sqrt 5) / 2)

/-- The square root of the golden ratio squares to the golden ratio. -/
theorem root_sq : root ^ 2 = (1 + Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by positivity)

/-- The fourth power of the root is its square plus one. -/
theorem root_pow_four : root ^ 4 = root ^ 2 + 1 := by
  have h : root ^ 4 = (root ^ 2) ^ 2 := by ring
  rw [h, root_sq]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- The real value. -/
noncomputable def value (x : GoldenRoot) : ℝ :=
  x.c₀ + x.c₁ * root + x.c₂ * root ^ 2 + x.c₃ * root ^ 3

/-- The value of zero. -/
theorem value_zero : value 0 = 0 := by
  simp [value, show (0 : GoldenRoot) = ⟨0, 0, 0, 0⟩ from rfl]

/-- The value of one. -/
theorem value_one : value 1 = 1 := by
  simp [value, show (1 : GoldenRoot) = ⟨1, 0, 0, 0⟩ from rfl]

/-- The value of a sum is the sum of the values. -/
theorem value_add (x y : GoldenRoot) : value (x + y) = value x + value y := by
  change value ⟨_, _, _, _⟩ = _
  simp only [value]
  push_cast
  ring

/-- The value of a negative. -/
theorem value_neg (x : GoldenRoot) : value (-x) = -value x := by
  change value ⟨_, _, _, _⟩ = _
  simp only [value]
  push_cast
  ring

/-- The value of a product is the product of the values. -/
theorem value_mul (x y : GoldenRoot) : value (x * y) = value x * value y := by
  change value ⟨_, _, _, _⟩ = _
  simp only [value]
  push_cast
  linear_combination -((x.c₁ * y.c₃ + x.c₂ * y.c₂ + x.c₃ * y.c₁ : ℝ) +
    (x.c₂ * y.c₃ + x.c₃ * y.c₂) * root + (x.c₃ * y.c₃) * (root ^ 2 + 1)) * root_pow_four

/-- A test that finds the positive elements of `ℤ[φ]`. -/
def isPos (x : GoldenRoot) : Bool :=
  decide (x.c₁ = 0) && decide (x.c₃ = 0) &&
    decide ((0 ≤ 2 * x.c₀ + x.c₂ ∧ 5 * x.c₂ ^ 2 < (2 * x.c₀ + x.c₂) ^ 2) ∨
      (0 ≤ x.c₂ ∧ (2 * x.c₀ + x.c₂) ^ 2 < 5 * x.c₂ ^ 2))

/-- The elements that pass the test are positive. -/
theorem value_pos_of_isPos {x : GoldenRoot} (h : isPos x = true) : 0 < value x := by
  simp only [isPos, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₃⟩, h⟩ := h
  have hv : 2 * value x = (2 * x.c₀ + x.c₂ : ℝ) + x.c₂ * Real.sqrt 5 := by
    simp only [value, h₁, h₃, Int.cast_zero, root_sq]
    ring
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg (5 : ℝ)
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : (0 : ℝ) ≤ 2 * x.c₀ + x.c₂ := by exact_mod_cast ha
    have hb' : (5 : ℝ) * (x.c₂ : ℝ) ^ 2 < (2 * x.c₀ + x.c₂ : ℝ) ^ 2 := by exact_mod_cast hb
    nlinarith [mul_pow (x.c₂ : ℝ) (Real.sqrt 5) 2]
  · have ha' : (0 : ℝ) ≤ x.c₂ := by exact_mod_cast ha
    have hb' : (2 * x.c₀ + x.c₂ : ℝ) ^ 2 < 5 * (x.c₂ : ℝ) ^ 2 := by exact_mod_cast hb
    nlinarith [mul_nonneg ha' h0, mul_pow (x.c₂ : ℝ) (Real.sqrt 5) 2]

end GoldenRoot

/-- An element of `ℤ[√φ][u]` with `u ^ 2 = -q`. -/
structure GoldenCell (q : ℕ) where
  /-- The real coordinate. -/
  re : GoldenRoot
  /-- The coordinate at `u`. -/
  im : GoldenRoot
deriving DecidableEq

namespace GoldenCell

variable {q : ℕ}

/-- The element with the eight coordinates of two lists of four. -/
abbrev mk' (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℤ) : GoldenCell q :=
  ⟨⟨a₀, a₁, a₂, a₃⟩, ⟨b₀, b₁, b₂, b₃⟩⟩

/-- An element of `ℤ[φ]` among the cells. -/
abbrev golden (a b : ℤ) : GoldenCell q :=
  ⟨⟨a, 0, b, 0⟩, 0⟩

instance : Zero (GoldenCell q) :=
  ⟨⟨0, 0⟩⟩

instance : One (GoldenCell q) :=
  ⟨⟨1, 0⟩⟩

instance : Add (GoldenCell q) :=
  ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩

instance : Neg (GoldenCell q) :=
  ⟨fun x => ⟨-x.re, -x.im⟩⟩

instance : Mul (GoldenCell q) :=
  ⟨fun x y =>
    ⟨x.re * y.re + ⟨-(q : ℤ), 0, 0, 0⟩ * (x.im * y.im), x.re * y.im + x.im * y.re⟩⟩

/-- The conjugation `u ↦ -u`. -/
def conjugate (x : GoldenCell q) : GoldenCell q :=
  ⟨x.re, -x.im⟩

/-- The complex value. -/
noncomputable def value (x : GoldenCell q) : ℂ :=
  (x.re.value : ℂ) + (x.im.value : ℂ) * (Complex.I * (Real.sqrt q : ℝ))

/-- The values form a valuation. -/
theorem isValuation_value : SparseRow.IsValuation (value (q := q)) where
  map_zero := by
    change value ⟨0, 0⟩ = 0
    simp [value, GoldenRoot.value_zero]
  map_add x y := by
    change value ⟨_, _⟩ = _
    simp only [value, GoldenRoot.value_add]
    push_cast
    ring
  map_mul x y := by
    change value ⟨_, _⟩ = _
    have hq : (GoldenRoot.value ⟨-(q : ℤ), 0, 0, 0⟩) = -(q : ℝ) := by
      simp [GoldenRoot.value]
    have hs : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      norm_num
    simp only [value, GoldenRoot.value_add, GoldenRoot.value_mul, hq]
    push_cast
    linear_combination
      -((x.im.value : ℂ) * (y.im.value : ℂ)) * ((Complex.I ^ 2) * hs + (q : ℂ) * Complex.I_sq)

/-- The value of one. -/
theorem value_one : value (1 : GoldenCell q) = 1 := by
  change value ⟨1, 0⟩ = 1
  simp [value, GoldenRoot.value_one, GoldenRoot.value_zero]

/-- The value of a negative. -/
theorem value_neg (x : GoldenCell q) : value (-x) = -value x := by
  change value ⟨_, _⟩ = _
  simp only [value, GoldenRoot.value_neg]
  push_cast
  ring

/-- The conjugation is complex conjugation on the values. -/
theorem conj_value (x : GoldenCell q) : conj (value x) = value x.conjugate := by
  simp [value, conjugate, GoldenRoot.value_neg, Complex.conj_ofReal]

/-- The zero test. -/
def isZero (x : GoldenCell q) : Bool :=
  decide (x = 0)

/-- The elements that pass the zero test vanish. -/
theorem value_eq_zero_of_isZero {x : GoldenCell q} (h : isZero x = true) : value x = 0 := by
  rw [of_decide_eq_true h, isValuation_value.map_zero]

/-- A test that finds the positive elements of `ℤ[φ]`. -/
def isPos (x : GoldenCell q) : Bool :=
  decide (x.im = 0) && x.re.isPos

/-- The elements that pass the test are positive. -/
theorem value_pos_of_isPos {x : GoldenCell q} (h : isPos x = true) : 0 < value x := by
  simp only [isPos, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [value, h.1, GoldenRoot.value_zero, Complex.ofReal_zero, zero_mul, add_zero]
  exact_mod_cast GoldenRoot.value_pos_of_isPos h.2

/-- The coding of the cells. -/
noncomputable def coding (q : ℕ) : Coding (GoldenCell q) where
  val := value
  isValuation := isValuation_value
  map_one := value_one
  map_neg := value_neg
  add_neg x := by
    obtain ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ := x
    change (⟨⟨a + -a, b + -b, c + -c, d + -d⟩, ⟨a' + -a', b' + -b', c' + -c', d' + -d'⟩⟩ :
      GoldenCell q) = ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
    simp
  cj := conjugate
  conj_val := conj_value
  isZero := isZero
  isZero_sound _ := value_eq_zero_of_isZero
  isPos := isPos
  isPos_sound _ := value_pos_of_isPos

end GoldenCell

end FarTopology.Subfactor
