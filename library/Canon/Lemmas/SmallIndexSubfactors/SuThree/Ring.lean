/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Ring
import Canon.Lemmas.SmallIndexSubfactors.SpinOne.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The ring of the cells of the `su(3)₄` connection

With `c = 2 cos (π / 7)`, the cells of the connection lie in a suitable gauge in `ℤ[c][w][ζ]`,
where `w² = c (c² - 1)` and `ζ = exp (π i / 7)`, so `ζ² = c ζ - 1`. This file builds the ring over
`ℤ[c]` (`SmallIndexSubfactors.SpinOne.CellRing`) as an iterated quadratic algebra and gives the
monomials in `w` and `ζ`, of which all cells and all entries of the flat field are examples.

## Main definitions

* `SmallIndexSubfactors.SuThree.CellRing`: the ring `ℤ[c][w][ζ]`.
* `SmallIndexSubfactors.SuThree.toComplex`: its embedding.
* `SmallIndexSubfactors.SuThree.Monomial`: the monomials, with their values.
* `SmallIndexSubfactors.SuThree.cellConj`: the conjugation on coordinates.
-/

open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

namespace SuThree

open SpinOne (root root_bounds root_cubic value value_apply value_pos IsPos)

/-- The number `c`, the root of its cubic between `9 / 5` and `901 / 500`, is `2 cos (π / 7)`. -/
theorem root_eq_two_cos : root = 2 * Real.cos (Real.pi / 7) := by
  set x := Real.cos (Real.pi / 7) with hx
  have h4 : Real.cos (4 * (Real.pi / 7)) = -Real.cos (3 * (Real.pi / 7)) := by
    rw [← Real.cos_pi_sub]
    ring_nf
  rw [show (4 : ℝ) * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul,
    Real.cos_two_mul, Real.cos_three_mul, ← hx] at h4
  have h1 : 1 < 2 * x := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 7) (y := Real.pi / 3)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three, ← hx] at h
    linarith
  have hmul : (x + 1) * (8 * x ^ 3 - 4 * x ^ 2 - 4 * x + 1) = 0 := by linear_combination h4
  have h0 := (mul_eq_zero.1 hmul).resolve_left (by linarith : 0 < x + 1).ne'
  have hdiff : (root - 2 * x) *
      (root ^ 2 + root * (2 * x) + (2 * x) ^ 2 - root - 2 * x - 2) = 0 := by
    linear_combination root_cubic - h0
  obtain ⟨hl, -⟩ := root_bounds
  have hpos : 0 < root ^ 2 + root * (2 * x) + (2 * x) ^ 2 - root - 2 * x - 2 := by nlinarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hpos.ne')

/-- The ring `ℤ[c][w]`, `w² = c (c² - 1)`. -/
abbrev HalfRing : Type :=
  QuadraticAlgebra SpinOne.CellRing ⟨-1, 1, 1⟩ 0

/-- The ring `ℤ[c][w][ζ]`, `ζ² = c ζ - 1`. -/
abbrev CellRing : Type :=
  QuadraticAlgebra HalfRing (-1) ⟨⟨0, 1, 0⟩, 0⟩

/-- An element of `ℤ[c]` in the ring of the cells. -/
def ofReal (x : SpinOne.CellRing) : CellRing :=
  ⟨⟨x, 0⟩, 0⟩

/-- The conjugation `ζ ↦ c - ζ` on coordinates. -/
def cellConj (z : CellRing) : CellRing :=
  ⟨z.re + ⟨⟨0, 1, 0⟩, 0⟩ * z.im, -z.im⟩

/-- The embedding of `ℤ[c]` is multiplicative. -/
theorem ofReal_mul (x y : SpinOne.CellRing) : ofReal (x * y) = ofReal x * ofReal y := by
  ext <;> simp [ofReal]

/-- A monomial `coeff w ^ p ζ ^ exp` of the ring of the cells, with `p` one when `root` holds. -/
structure Monomial : Type where
  /-- The coefficient in `ℤ[c]`. -/
  coeff : SpinOne.CellRing
  /-- Whether `w` occurs. -/
  root : Bool
  /-- The exponent of `ζ`. -/
  exp : Fin 14

/-- The numbers `[n] = sin (nπ/7) / sin (π/7)`, so that `ζ ^ n = [n] ζ - [n - 1]`. -/
def quantumTable (n : Fin 14) : SpinOne.CellRing :=
  ![⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩,
    ⟨-1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨1, 0, -1⟩, ⟨1, 0, -1⟩, ⟨0, -1, 0⟩, ⟨-1, 0, 0⟩] n

/-- An element of `ℤ[c]` times `w` or one. -/
def ofRoot (root : Bool) (r : SpinOne.CellRing) : HalfRing :=
  if root then ⟨0, r⟩ else ⟨r, 0⟩

namespace Monomial

/-- The value of a monomial. -/
def val (m : Monomial) : CellRing :=
  if m.coeff = 0 then 0 else
    ⟨ofRoot m.root (m.coeff * -quantumTable (m.exp - 1)),
      ofRoot m.root (m.coeff * quantumTable m.exp)⟩

/-- The product of two monomials. -/
def mul (m m' : Monomial) : Monomial :=
  if m.coeff = 0 then m else if m'.coeff = 0 then m' else
    ⟨m.coeff * m'.coeff * (if m.root && m'.root then ⟨-1, 1, 1⟩ else 1), m.root ^^ m'.root,
      m.exp + m'.exp⟩

/-- The monomial times an element of `ℤ[c]`. -/
def scale (r : SpinOne.CellRing) (m : Monomial) : Monomial :=
  ⟨r * m.coeff, m.root, m.exp⟩

/-- The value of a monomial is its coefficient times the value of the unit monomial. -/
theorem val_eq (m : Monomial) : m.val = ofReal m.coeff * val ⟨1, m.root, m.exp⟩ := by
  obtain ⟨r, p, n⟩ := m
  rcases eq_or_ne r 0 with rfl | hr
  · simp [val, ofReal, show (⟨⟨0, 0⟩, 0⟩ : CellRing) = 0 from rfl]
  rw [val, val, if_neg hr, if_neg (by decide : (1 : SpinOne.CellRing) ≠ 0)]
  cases p <;> ext <;>
    simp [ofReal, ofRoot, SpinOne.CellRing.mul_def, SpinOne.CellRing.add_def, SpinOne.CellRing.neg_def,
      SpinOne.CellRing.zero_def, SpinOne.CellRing.one_def]

/-- The value is multiplicative. -/
theorem val_mul (m m' : Monomial) : (m.mul m').val = m.val * m'.val := by
  have h : ∀ (p p' : Bool) (n n' : Fin 14),
      val ⟨if p && p' then ⟨-1, 1, 1⟩ else 1, p ^^ p', n + n'⟩ =
        val ⟨1, p, n⟩ * val ⟨1, p', n'⟩ := by
    decide +kernel
  by_cases hm : m.coeff = 0
  · rw [mul, if_pos hm, val_eq m, hm, show ofReal 0 = 0 from rfl, zero_mul, zero_mul]
  by_cases hm' : m'.coeff = 0
  · rw [mul, if_neg hm, if_pos hm', val_eq m', hm', show ofReal 0 = 0 from rfl, zero_mul, mul_zero]
  rw [mul, if_neg hm, if_neg hm', val_eq m, val_eq m', mul_mul_mul_comm, ← h, val_eq]
  conv_rhs => rw [val_eq]
  simp only [ofReal_mul, mul_assoc]

/-- The value of a scaled monomial. -/
theorem val_scale (r : SpinOne.CellRing) (m : Monomial) : (m.scale r).val = ofReal r * m.val := by
  rw [val_eq (m.scale r), val_eq m, ← mul_assoc, ← ofReal_mul]
  rfl

end Monomial

/-- The embedding of `ℤ[c][w]` in the real numbers, `w = √(c (c² - 1))`. -/
noncomputable def halfHom : HalfRing →+* ℝ :=
  quadraticAlgebraHom value (Real.sqrt (value ⟨-1, 1, 1⟩)) (by
    rw [Real.mul_self_sqrt (value_pos (by decide)).le, map_zero, zero_mul, add_zero])

/-- The embedding of the ring of the cells in the complex numbers, `ζ = exp (π i / 7)`. -/
noncomputable def toComplex : CellRing →+* ℂ :=
  quadraticAlgebraHom (Complex.ofRealHom.comp halfHom)
    ((Real.cos (Real.pi / 7) : ℂ) + Real.sin (Real.pi / 7) * Complex.I) (by
      have h : (Real.sin (Real.pi / 7) : ℂ) ^ 2 + (Real.cos (Real.pi / 7) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi / 7)
      have hI := Complex.I_mul_I
      simp only [RingHom.comp_apply, halfHom, quadraticAlgebraHom_apply, map_neg, map_one,
        value_apply, SpinOne.CellRing.zero_def, Complex.ofRealHom_eq_coe, root_eq_two_cos]
      generalize Real.sin (Real.pi / 7) = s, Real.cos (Real.pi / 7) = t at h ⊢
      push_cast
      linear_combination (s : ℂ) ^ 2 * hI - h)

/-- The complex value of an element of `ℤ[c]` is its real value. -/
theorem toComplex_ofReal (x : SpinOne.CellRing) : toComplex (ofReal x) = (value x : ℂ) := by
  simp [toComplex, halfHom, ofReal, quadraticAlgebraHom_apply]

/-- An element of `ℤ[c]` with `IsPos` has positive complex value. -/
theorem toComplex_pos {x : SpinOne.CellRing} (h : IsPos x) : 0 < toComplex (ofReal x) := by
  rw [toComplex_ofReal]
  exact_mod_cast value_pos h

/-- The conjugation on coordinates is carried to complex conjugation. -/
theorem conj_toComplex (z : CellRing) : conj (toComplex z) = toComplex (cellConj z) := by
  have hc : halfHom ⟨⟨0, 1, 0⟩, 0⟩ = root := by
    simp [halfHom, quadraticAlgebraHom_apply, value_apply, SpinOne.CellRing.zero_def]
  simp only [toComplex, cellConj, quadraticAlgebraHom_apply, RingHom.comp_apply,
    Complex.ofRealHom_eq_coe, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, hc]
  simp only [root_eq_two_cos]
  push_cast
  ring

end SuThree

end SmallIndexSubfactors
