/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The ring of the heptagon number

The number `c = 2 cos (π / 7)` is the root of `x ^ 3 - x ^ 2 - 2 x + 1` between `9 / 5` and
`901 / 500`. This file gives the ring `ℤ[c]` as triples of integers, so that its equations are
decided by evaluation, together with its embedding in the real numbers and a decidable sufficient
condition for positivity.

## Main definitions

* `SmallIndexSubfactors.SpinOne.CellRing`: the ring `ℤ[c]`.
* `SmallIndexSubfactors.SpinOne.root`: the number `c`.
* `SmallIndexSubfactors.SpinOne.value`: the embedding of `ℤ[c]`.
-/

namespace SmallIndexSubfactors

namespace SpinOne

/-- The ring `ℤ[c]`, `c ^ 3 = c ^ 2 + 2 c - 1`, with the coordinates of `1`, `c` and `c ^ 2`. -/
@[ext]
structure CellRing where
  /-- The coordinate of `1`. -/
  coeff₀ : ℤ
  /-- The coordinate of `c`. -/
  coeff₁ : ℤ
  /-- The coordinate of `c ^ 2`. -/
  coeff₂ : ℤ
  deriving DecidableEq

namespace CellRing

instance : Zero CellRing := ⟨⟨0, 0, 0⟩⟩

instance : One CellRing := ⟨⟨1, 0, 0⟩⟩

instance : Add CellRing :=
  ⟨fun x y => ⟨x.coeff₀ + y.coeff₀, x.coeff₁ + y.coeff₁, x.coeff₂ + y.coeff₂⟩⟩

instance : Neg CellRing := ⟨fun x => ⟨-x.coeff₀, -x.coeff₁, -x.coeff₂⟩⟩

instance : Mul CellRing :=
  ⟨fun x y =>
    ⟨x.coeff₀ * y.coeff₀ - (x.coeff₁ * y.coeff₂ + x.coeff₂ * y.coeff₁) - x.coeff₂ * y.coeff₂,
      x.coeff₀ * y.coeff₁ + x.coeff₁ * y.coeff₀ +
        2 * (x.coeff₁ * y.coeff₂ + x.coeff₂ * y.coeff₁) + x.coeff₂ * y.coeff₂,
      x.coeff₀ * y.coeff₂ + x.coeff₁ * y.coeff₁ + x.coeff₂ * y.coeff₀ +
        (x.coeff₁ * y.coeff₂ + x.coeff₂ * y.coeff₁) + 3 * (x.coeff₂ * y.coeff₂)⟩⟩

theorem zero_def : (0 : CellRing) = ⟨0, 0, 0⟩ := rfl

theorem one_def : (1 : CellRing) = ⟨1, 0, 0⟩ := rfl

theorem add_def (x y : CellRing) :
    x + y = ⟨x.coeff₀ + y.coeff₀, x.coeff₁ + y.coeff₁, x.coeff₂ + y.coeff₂⟩ :=
  rfl

theorem neg_def (x : CellRing) : -x = ⟨-x.coeff₀, -x.coeff₁, -x.coeff₂⟩ := rfl

theorem mul_def (x y : CellRing) : x * y =
    ⟨x.coeff₀ * y.coeff₀ - (x.coeff₁ * y.coeff₂ + x.coeff₂ * y.coeff₁) - x.coeff₂ * y.coeff₂,
      x.coeff₀ * y.coeff₁ + x.coeff₁ * y.coeff₀ +
        2 * (x.coeff₁ * y.coeff₂ + x.coeff₂ * y.coeff₁) + x.coeff₂ * y.coeff₂,
      x.coeff₀ * y.coeff₂ + x.coeff₁ * y.coeff₁ + x.coeff₂ * y.coeff₀ +
        (x.coeff₁ * y.coeff₂ + x.coeff₂ * y.coeff₁) + 3 * (x.coeff₂ * y.coeff₂)⟩ :=
  rfl

instance : CommRing CellRing :=
  CommRing.ofMinimalAxioms
    (fun _ _ _ => by ext <;> simp only [add_def] <;> ring)
    (fun _ => by ext <;> simp only [add_def, zero_def] <;> ring)
    (fun _ => by ext <;> simp only [add_def, neg_def, zero_def] <;> ring)
    (fun _ _ _ => by ext <;> simp only [mul_def] <;> ring)
    (fun _ _ => by ext <;> simp only [mul_def] <;> ring)
    (fun _ => by ext <;> simp only [mul_def, one_def] <;> ring)
    (fun _ _ _ => by ext <;> simp only [mul_def, add_def] <;> ring)

/-- The element `c`. -/
def gen : CellRing := ⟨0, 1, 0⟩

end CellRing

/-- The polynomial of `c` has a root between `9 / 5` and `901 / 500`. -/
theorem exists_root :
    ∃ x : ℝ, (9 / 5 ≤ x ∧ x ≤ 901 / 500) ∧ x ^ 3 - x ^ 2 - 2 * x + 1 = 0 := by
  have h := intermediate_value_Icc (α := ℝ) (δ := ℝ) (a := 9 / 5) (b := 901 / 500) (by norm_num)
    (f := fun x => x ^ 3 - x ^ 2 - 2 * x + 1) (Continuous.continuousOn (by fun_prop))
  obtain ⟨x, hx, hx0⟩ := h (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨x, hx, hx0⟩

/-- The number `c = 2 cos (π / 7)`, as the root of its polynomial between the two bounds. -/
noncomputable def root : ℝ :=
  exists_root.choose

/-- The bounds of `c`. -/
theorem root_bounds : 9 / 5 ≤ root ∧ root ≤ 901 / 500 :=
  exists_root.choose_spec.1

/-- The equation of `c`. -/
theorem root_cubic : root ^ 3 - root ^ 2 - 2 * root + 1 = 0 :=
  exists_root.choose_spec.2

/-- The embedding of `ℤ[c]` in the real numbers. -/
noncomputable def value : CellRing →+* ℝ where
  toFun x := x.coeff₀ + x.coeff₁ * root + x.coeff₂ * root ^ 2
  map_zero' := by simp [CellRing.zero_def]
  map_one' := by simp [CellRing.one_def]
  map_add' x y := by
    simp only [CellRing.add_def]
    push_cast
    ring
  map_mul' x y := by
    simp only [CellRing.mul_def]
    push_cast
    linear_combination (-((x.coeff₁ : ℝ) * y.coeff₂ + (x.coeff₂ : ℝ) * y.coeff₁) -
      (root + 1) * ((x.coeff₂ : ℝ) * y.coeff₂)) * root_cubic

/-- The real number of a triple. -/
theorem value_apply (x : CellRing) :
    value x = x.coeff₀ + x.coeff₁ * root + x.coeff₂ * root ^ 2 :=
  rfl

/-- The value of `c`. -/
theorem value_gen : value CellRing.gen = root := by
  simp [value_apply, CellRing.gen]

/-- A sufficient condition, decidable on the coordinates, for positivity in `ℤ[c]`. -/
def IsPos (x : CellRing) : Prop :=
  0 < 250000 * x.coeff₀ + x.coeff₁ * (if 0 ≤ x.coeff₁ then 450000 else 450500) +
    x.coeff₂ * (if 0 ≤ x.coeff₂ then 810000 else 811801)

/-- The condition `IsPos` is decidable. -/
instance : DecidablePred IsPos := fun x => by
  unfold IsPos
  infer_instance

/-- An element with `IsPos` has positive real value. -/
theorem value_pos {x : CellRing} (h : IsPos x) : 0 < value x := by
  obtain ⟨hl, hu⟩ := root_bounds
  have h' : (0 : ℝ) < 250000 * x.coeff₀ +
      x.coeff₁ * (if 0 ≤ x.coeff₁ then 450000 else 450500) +
      x.coeff₂ * (if 0 ≤ x.coeff₂ then 810000 else 811801) := by
    have := (Int.cast_lt (R := ℝ)).2 h
    push_cast [apply_ite (Int.cast : ℤ → ℝ)] at this
    exact this
  have h1 : (x.coeff₁ : ℝ) * (if 0 ≤ x.coeff₁ then 450000 else 450500) ≤
      250000 * (x.coeff₁ * root) := by
    split_ifs with hs
    · have : (0 : ℝ) ≤ x.coeff₁ := by exact_mod_cast hs
      nlinarith
    · have : (x.coeff₁ : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hs).le
      nlinarith
  have hsq : (810000 : ℝ) ≤ 250000 * root ^ 2 ∧ 250000 * root ^ 2 ≤ 811801 :=
    ⟨by nlinarith, by nlinarith⟩
  have h2 : (x.coeff₂ : ℝ) * (if 0 ≤ x.coeff₂ then 810000 else 811801) ≤
      250000 * (x.coeff₂ * root ^ 2) := by
    split_ifs with hs
    · have : (0 : ℝ) ≤ x.coeff₂ := by exact_mod_cast hs
      nlinarith
    · have : (x.coeff₂ : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hs).le
      nlinarith
  rw [value_apply]
  linarith

end SpinOne

end SmallIndexSubfactors
