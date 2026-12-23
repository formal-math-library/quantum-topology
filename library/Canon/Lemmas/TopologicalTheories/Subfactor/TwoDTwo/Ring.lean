/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# The ring of the square root of the golden ratio

The cells of the connections at index `3 + √5` of the 2D2 graphs lie, in a scaled gauge, in
`ℤ[s]` with `s = √φ`, so `s ^ 4 = s ^ 2 + 1`. This file gives this ring as quadruples of integers,
so that its equations are decided by evaluation, with its embedding in the real numbers.

## Main definitions

* `FarTopology.Subfactor.TwoDTwo.CellRing`: the ring `ℤ[s]`.
* `FarTopology.Subfactor.TwoDTwo.root`: the number `√φ`.
* `FarTopology.Subfactor.TwoDTwo.value`: the embedding of `ℤ[s]`.
-/

namespace FarTopology.Subfactor.TwoDTwo

/-- The ring `ℤ[s]`, `s ^ 4 = s ^ 2 + 1`, with the coordinates of `1`, `s`, `s ^ 2`, `s ^ 3`. -/
@[ext]
structure CellRing where
  /-- The coordinate of `1`. -/
  coeff₀ : ℤ
  /-- The coordinate of `s`. -/
  coeff₁ : ℤ
  /-- The coordinate of `s ^ 2`. -/
  coeff₂ : ℤ
  /-- The coordinate of `s ^ 3`. -/
  coeff₃ : ℤ
  deriving DecidableEq

namespace CellRing

instance : Zero CellRing := ⟨⟨0, 0, 0, 0⟩⟩

instance : One CellRing := ⟨⟨1, 0, 0, 0⟩⟩

instance : Add CellRing :=
  ⟨fun | ⟨a, b, c, d⟩, ⟨p, q, r, t⟩ => ⟨a + p, b + q, c + r, d + t⟩⟩

instance : Neg CellRing := ⟨fun x => ⟨-x.coeff₀, -x.coeff₁, -x.coeff₂, -x.coeff₃⟩⟩

/-- The coefficient of `s ^ 4` in a product. -/
def prodFour (x y : CellRing) : ℤ :=
  x.coeff₁ * y.coeff₃ + x.coeff₂ * y.coeff₂ + x.coeff₃ * y.coeff₁

/-- The coefficient of `s ^ 5` in a product. -/
def prodFive (x y : CellRing) : ℤ :=
  x.coeff₂ * y.coeff₃ + x.coeff₃ * y.coeff₂

instance : Mul CellRing :=
  ⟨fun
    | ⟨a, b, c, d⟩, ⟨p, q, r, t⟩ =>
      ⟨a * p + (b * t + c * r + d * q) + d * t, a * q + b * p + (c * t + d * r),
        a * r + b * q + c * p + (b * t + c * r + d * q) + 2 * (d * t),
        a * t + b * r + c * q + d * p + (c * t + d * r)⟩⟩

/-- The coordinates of `0`. -/
theorem zero_def : (0 : CellRing) = ⟨0, 0, 0, 0⟩ := rfl

/-- The coordinates of `1`. -/
theorem one_def : (1 : CellRing) = ⟨1, 0, 0, 0⟩ := rfl

/-- The coordinates of a sum. -/
theorem add_def (x y : CellRing) : x + y =
    ⟨x.coeff₀ + y.coeff₀, x.coeff₁ + y.coeff₁, x.coeff₂ + y.coeff₂, x.coeff₃ + y.coeff₃⟩ :=
  rfl

/-- The coordinates of a negative. -/
theorem neg_def (x : CellRing) : -x = ⟨-x.coeff₀, -x.coeff₁, -x.coeff₂, -x.coeff₃⟩ := rfl

/-- The coordinates of a product, reduced by `s ^ 4 = s ^ 2 + 1`. -/
theorem mul_def (x y : CellRing) : x * y =
    ⟨x.coeff₀ * y.coeff₀ + prodFour x y + x.coeff₃ * y.coeff₃,
      x.coeff₀ * y.coeff₁ + x.coeff₁ * y.coeff₀ + prodFive x y,
      x.coeff₀ * y.coeff₂ + x.coeff₁ * y.coeff₁ + x.coeff₂ * y.coeff₀ + prodFour x y +
        2 * (x.coeff₃ * y.coeff₃),
      x.coeff₀ * y.coeff₃ + x.coeff₁ * y.coeff₂ + x.coeff₂ * y.coeff₁ + x.coeff₃ * y.coeff₀ +
        prodFive x y⟩ :=
  rfl

instance : CommRing CellRing :=
  CommRing.ofMinimalAxioms
    (fun _ _ _ => by ext <;> simp only [add_def] <;> ring)
    (fun _ => by ext <;> simp only [add_def, zero_def] <;> ring)
    (fun _ => by ext <;> simp only [add_def, neg_def, zero_def] <;> ring)
    (fun _ _ _ => by ext <;> simp only [mul_def, prodFour, prodFive] <;> ring)
    (fun _ _ => by ext <;> simp only [mul_def, prodFour, prodFive] <;> ring)
    (fun _ => by ext <;> simp only [mul_def, one_def, prodFour, prodFive] <;> ring)
    (fun _ _ _ => by ext <;> simp only [mul_def, add_def, prodFour, prodFive] <;> ring)

end CellRing

/-- The number `√φ`. -/
noncomputable def root : ℝ :=
  Real.sqrt Real.goldenRatio

/-- The square of `√φ`. -/
theorem root_sq : root ^ 2 = Real.goldenRatio :=
  Real.sq_sqrt Real.goldenRatio_pos.le

/-- The number `√φ` is positive. -/
theorem root_pos : 0 < root :=
  Real.sqrt_pos.2 Real.goldenRatio_pos

/-- The equation of `√φ`. -/
theorem root_quartic : root ^ 4 = root ^ 2 + 1 := by
  rw [show root ^ 4 = (root ^ 2) ^ 2 by ring, root_sq, Real.goldenRatio_sq]

/-- The embedding of `ℤ[s]` in the real numbers. -/
noncomputable def value : CellRing →+* ℝ where
  toFun x := x.coeff₀ + x.coeff₁ * root + x.coeff₂ * root ^ 2 + x.coeff₃ * root ^ 3
  map_zero' := by simp [CellRing.zero_def]
  map_one' := by simp [CellRing.one_def]
  map_add' x y := by
    simp only [CellRing.add_def]
    push_cast
    ring
  map_mul' x y := by
    simp only [CellRing.mul_def, CellRing.prodFour, CellRing.prodFive]
    push_cast
    linear_combination (-((x.coeff₁ : ℝ) * y.coeff₃ + (x.coeff₂ : ℝ) * y.coeff₂ +
      (x.coeff₃ : ℝ) * y.coeff₁) - root * ((x.coeff₂ : ℝ) * y.coeff₃ +
      (x.coeff₃ : ℝ) * y.coeff₂) - (root ^ 2 + 1) * ((x.coeff₃ : ℝ) * y.coeff₃)) * root_quartic

/-- The real number of a quadruple. -/
theorem value_apply (x : CellRing) :
    value x = x.coeff₀ + x.coeff₁ * root + x.coeff₂ * root ^ 2 + x.coeff₃ * root ^ 3 :=
  rfl

/-- The value of `s ^ 2` is the golden ratio. -/
theorem value_golden : value ⟨0, 0, 1, 0⟩ = Real.goldenRatio := by
  simp [value_apply, root_sq]

/-- A sufficient condition, decidable on the coordinates, for positivity in `ℤ[s]`. -/
def IsPos (x : CellRing) : Prop :=
  0 ≤ x.coeff₀ ∧ 0 ≤ x.coeff₁ ∧ 0 ≤ x.coeff₂ ∧ 0 ≤ x.coeff₃ ∧
    0 < x.coeff₀ + x.coeff₁ + x.coeff₂ + x.coeff₃

/-- The condition `IsPos` is decidable. -/
instance : DecidablePred IsPos := fun x => by
  unfold IsPos
  infer_instance

/-- An element with `IsPos` has positive real value. -/
theorem value_pos {x : CellRing} (h : IsPos x) : 0 < value x := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := h
  have h0' : (0 : ℝ) ≤ x.coeff₀ := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ x.coeff₁ := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ x.coeff₂ := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ x.coeff₃ := by exact_mod_cast h3
  have hs' : (1 : ℝ) ≤ x.coeff₀ + x.coeff₁ + x.coeff₂ + x.coeff₃ := by
    exact_mod_cast hs
  have hr : 1 ≤ root ^ 2 := root_sq ▸ Real.one_lt_goldenRatio.le
  have hr1 : 1 ≤ root := by nlinarith [root_pos]
  have hr3 : 1 ≤ root ^ 3 := one_le_pow₀ hr1
  rw [value_apply]
  nlinarith [mul_le_mul_of_nonneg_left hr1 h1', mul_le_mul_of_nonneg_left hr h2',
    mul_le_mul_of_nonneg_left hr3 h3']

end FarTopology.Subfactor.TwoDTwo
