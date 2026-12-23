/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseRow
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Graphs
import Mathlib.Analysis.Complex.Order

/-!
# The ring of the cells of the extended Haagerup connection

The elements of `ℤ[l][s]`, with `l³ = 8 l² - 17 l + 5` and `s² = 2 - l`, as six integer
coordinates, with their values in the complex numbers. The evaluation of identities between them
needs the operations only, so no ring structure is put on the coordinates.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.IndexInt`, `CellInt`: the coordinates.
* `SmallIndexSubfactors.ExtendedHaagerup.cellValue`, `cellConj`: value and conjugation.
* `SmallIndexSubfactors.ExtendedHaagerup.IndexInt.IsPos`: a decidable condition for positivity.
-/

open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The element `c₀ + c₁ l + c₂ l²`. -/
structure IndexInt where
  /-- The constant coordinate. -/
  c₀ : ℤ
  /-- The coordinate of `l`. -/
  c₁ : ℤ
  /-- The coordinate of `l²`. -/
  c₂ : ℤ

namespace IndexInt

/-- Equal coordinates. -/
def sameCoords (x y : IndexInt) : Bool :=
  decide (x.c₀ = y.c₀) && decide (x.c₁ = y.c₁) && decide (x.c₂ = y.c₂)

/-- Equality is decided on the coordinates. The kernel evaluates this much faster than a derived
instance. -/
instance : DecidableEq IndexInt := fun x y =>
  decidable_of_iff (x.sameCoords y = true) (by cases x; cases y; simp [sameCoords, and_assoc])

/-- Zero. -/
instance : Zero IndexInt :=
  ⟨⟨0, 0, 0⟩⟩

/-- The sum. -/
instance : Add IndexInt :=
  ⟨fun x y => ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂⟩⟩

/-- The product, reduced by `l³ = 8 l² - 17 l + 5`. -/
instance : Mul IndexInt :=
  ⟨fun x y =>
    let p₃ := x.c₁ * y.c₂ + x.c₂ * y.c₁
    let p₄ := x.c₂ * y.c₂
    ⟨x.c₀ * y.c₀ + 5 * p₃ + 40 * p₄, x.c₀ * y.c₁ + x.c₁ * y.c₀ - 17 * p₃ - 131 * p₄,
      x.c₀ * y.c₂ + x.c₁ * y.c₁ + x.c₂ * y.c₀ + 8 * p₃ + 47 * p₄⟩⟩

/-- The real value. -/
noncomputable def value (x : IndexInt) : ℝ :=
  polyValue (x.c₀, x.c₁, x.c₂)

/-- The real value in coordinates. -/
theorem value_eq (x : IndexInt) :
    x.value = x.c₀ + x.c₁ * indexValue + x.c₂ * indexValue ^ 2 :=
  rfl

/-- Sums go to sums. -/
theorem value_add (x y : IndexInt) : (x + y).value = x.value + y.value := by
  change ((x.c₀ + y.c₀ : ℤ) : ℝ) + (x.c₁ + y.c₁ : ℤ) * indexValue +
    (x.c₂ + y.c₂ : ℤ) * indexValue ^ 2 = _
  rw [value_eq, value_eq]
  push_cast
  ring

/-- Products go to products. -/
theorem value_mul (x y : IndexInt) : (x * y).value = x.value * y.value := by
  have h := indexValue_root
  change value ⟨_, _, _⟩ = _
  simp only [value_eq]
  push_cast
  linear_combination (-((x.c₁ : ℝ) * y.c₂ + x.c₂ * y.c₁) -
    (x.c₂ * y.c₂ : ℝ) * (indexValue + 8)) * h

/-- The coordinates have the criterion for a positive value. -/
def IsPos (x : IndexInt) : Prop :=
  IsPosValue (x.c₀, x.c₁, x.c₂)

/-- The condition is decidable. -/
instance : DecidablePred IsPos := fun x => by
  unfold IsPos
  infer_instance

/-- **Soundness of the sign test.** -/
theorem value_pos {x : IndexInt} (h : x.IsPos) : 0 < x.value :=
  polyValue_pos h

end IndexInt

/-- The element `re + im s`. -/
structure CellInt where
  /-- The real coordinate. -/
  re : IndexInt
  /-- The coordinate of `s`. -/
  im : IndexInt

/-- Equality is decided on the coordinates. -/
instance : DecidableEq CellInt := fun x y =>
  decidable_of_iff ((x.re.sameCoords y.re && x.im.sameCoords y.im) = true) (by
    obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ := x
    obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ := y
    simp [IndexInt.sameCoords, and_assoc])

/-- Zero. -/
instance : Zero CellInt :=
  ⟨⟨0, 0⟩⟩

/-- The sum. -/
instance : Add CellInt :=
  ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩

/-- The product, reduced by `s² = 2 - l`. -/
instance : Mul CellInt :=
  ⟨fun x y => ⟨x.re * y.re + ⟨2, -1, 0⟩ * (x.im * y.im), x.re * y.im + x.im * y.re⟩⟩

/-- An element of `ℤ[l]` among the cells. -/
def ofIndexInt (x : IndexInt) : CellInt :=
  ⟨x, 0⟩

/-- The conjugation `s ↦ -s`. -/
def cellConj (x : CellInt) : CellInt :=
  ⟨x.re, ⟨-x.im.c₀, -x.im.c₁, -x.im.c₂⟩⟩

/-- The complex value. -/
noncomputable def cellValue (x : CellInt) : ℂ :=
  (x.re.value : ℂ) + (x.im.value : ℂ) * imagUnit

/-- Zero has the value zero. -/
theorem indexInt_value_zero : (0 : IndexInt).value = 0 := by
  change ((0 : ℤ) : ℝ) + (0 : ℤ) * indexValue + (0 : ℤ) * indexValue ^ 2 = 0
  simp

/-- **The value respects the operations.** -/
theorem isValuation_cellValue : SparseRow.IsValuation cellValue where
  map_zero := by
    change ((0 : IndexInt).value : ℂ) + ((0 : IndexInt).value : ℂ) * imagUnit = 0
    simp [indexInt_value_zero]
  map_add x y := by
    change (((x.re + y.re).value : ℝ) : ℂ) + ((x.im + y.im).value : ℂ) * imagUnit = _
    rw [cellValue, cellValue, IndexInt.value_add, IndexInt.value_add]
    push_cast
    ring
  map_mul x y := by
    change (((x.re * y.re + ⟨2, -1, 0⟩ * (x.im * y.im)).value : ℝ) : ℂ) +
      ((x.re * y.im + x.im * y.re).value : ℂ) * imagUnit = _
    rw [cellValue, cellValue]
    simp only [IndexInt.value_add, IndexInt.value_mul]
    rw [show (⟨2, -1, 0⟩ : IndexInt).value = 2 - indexValue by
      rw [IndexInt.value_eq]; push_cast; ring]
    have h := imagUnit_mul_self
    push_cast at h ⊢
    linear_combination -((x.im.value : ℂ) * (y.im.value : ℂ)) * h

/-- The value of an element of `ℤ[l]`. -/
theorem cellValue_ofIndexInt (x : IndexInt) : cellValue (ofIndexInt x) = (x.value : ℂ) := by
  simp [cellValue, ofIndexInt, indexInt_value_zero]

/-- A positive element of `ℤ[l]` has a positive value. -/
theorem cellValue_pos {x : IndexInt} (h : x.IsPos) : 0 < cellValue (ofIndexInt x) := by
  rw [cellValue_ofIndexInt]
  exact Complex.zero_lt_real.2 (IndexInt.value_pos h)

/-- The conjugation on coordinates is complex conjugation. -/
theorem conj_cellValue (x : CellInt) : conj (cellValue x) = cellValue (cellConj x) := by
  simp only [cellValue, cellConj, imagUnit, IndexInt.value_eq, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end ExtendedHaagerup

end SmallIndexSubfactors
