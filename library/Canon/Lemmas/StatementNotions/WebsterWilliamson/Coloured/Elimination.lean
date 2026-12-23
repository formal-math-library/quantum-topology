import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Elimination in a square matrix

If a diagonal entry of a matrix is invertible, the other entries of its row and of its column can be
eliminated by row and column operations. The result is the sum of this entry and of its Schur
complement.

## Main definitions

* `WebsterWilliamson.eliminate`: the matrix after the elimination.

## Main results

* `WebsterWilliamson.isUnit_eliminate_iff`: the matrix is invertible before the elimination if it is
  invertible after it.
* `WebsterWilliamson.eliminate_mul_mul`: the elimination commutes with operations on the other rows
  and columns.
-/

open Matrix
open scoped Ring

noncomputable section

namespace WebsterWilliamson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A] (g : Matrix ι ι A)
  (q : ι)

/-- The matrix after the elimination of the rest of a row and of a column with a common entry. -/
def eliminate : Matrix ι ι A :=
  g - g * single q q (g q q)⁻¹ʳ * g + single q q (g q q)

theorem mul_single_mul_apply (h : Matrix ι ι A) (a : A) (i j : ι) :
    (g * single q q a * h) i j = g i q * a * h q j := by
  rw [mul_apply, Finset.sum_eq_single q, mul_single_apply_same]
  · intro b _ hb
    rw [mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ q)).elim

theorem eliminate_apply (i j : ι) : eliminate g q i j =
    g i j - g i q * (g q q)⁻¹ʳ * g q j + single q q (g q q) i j := by
  rw [eliminate, Matrix.add_apply, Matrix.sub_apply, mul_single_mul_apply]

theorem mul_single_of_eq_zero (h : ∀ i ≠ q, g i q = 0) (a : A) :
    g * single q q a = single q q (g q q * a) := by
  ext i j
  obtain rfl | hj := eq_or_ne j q
  · rw [mul_single_apply_same]
    obtain rfl | hi := eq_or_ne i j
    · rw [single_apply_same]
    · rw [h i hi, zero_mul, single_apply_of_row_ne hi.symm]
  · rw [mul_single_apply_of_ne _ _ _ _ _ hj, single_apply_of_col_ne _ _ hj.symm]

theorem single_mul_of_eq_zero (h : ∀ i ≠ q, g q i = 0) (a : A) :
    single q q a * g = single q q (a * g q q) := by
  ext i j
  obtain rfl | hi := eq_or_ne i q
  · rw [single_mul_apply_same]
    obtain rfl | hj := eq_or_ne j i
    · rw [single_apply_same]
    · rw [h j hj, mul_zero, single_apply_of_col_ne _ _ hj.symm]
  · rw [single_mul_apply_of_ne _ _ _ _ _ hi, single_apply_of_row_ne hi.symm]

theorem mul_mul_apply_of_eq_zero {t w : Matrix ι ι A} (ht : ∀ i ≠ q, t q i = 0)
    (hw : ∀ i ≠ q, w i q = 0) : (t * g * w) q q = t q q * g q q * w q q := by
  have h := congr($(single_mul_mul_single q q q q (1 : A) (t * g * w) 1) q q)
  rw [single_apply_same, one_mul, mul_one] at h
  rw [← h]
  have : single q q 1 * (t * g * w) * single q q 1 = single q q 1 * t * g * (w * single q q 1) := by
    simp only [mul_assoc]
  rw [this, single_mul_of_eq_zero t q ht, mul_single_of_eq_zero w q hw, single_mul_mul_single,
    single_apply_same, one_mul, mul_one]

variable {g q} (hg : IsUnit (g q q))

include hg

/-- A matrix is invertible if it is after the elimination. -/
theorem isUnit_eliminate_iff : IsUnit (eliminate g q) ↔ IsUnit g := by
  let e : Matrix ι ι A := single q q 1
  let c : Matrix ι ι A := single q q (g q q)⁻¹ʳ
  have h₁ : c * g * e = e := (single_mul_mul_single ..).trans (by
    rw [mul_one, Ring.inverse_mul_cancel _ hg])
  have h₂ : e * g * c = e := (single_mul_mul_single ..).trans (by
    rw [one_mul, Ring.mul_inverse_cancel _ hg])
  have h₃ : c * g * c = c := (single_mul_mul_single ..).trans (by
    rw [Ring.inverse_mul_cancel _ hg, one_mul])
  have h₄ : e * g * e = single q q (g q q) := (single_mul_mul_single ..).trans (by
    rw [one_mul, mul_one])
  have h₅ : e * e = e := (single_mul_single_same ..).trans (by rw [mul_one])
  have h₆ : c * e = c := (single_mul_single_same ..).trans (by rw [mul_one])
  have h₇ : e * c = c := (single_mul_single_same ..).trans (by rw [one_mul])
  have hl : IsUnit (1 - (g * c - e)) := IsNilpotent.isUnit_one_sub ⟨2, by
    have : (g * c - e) ^ 2 = g * (c * g * c) - g * (c * e) - e * g * c + e * e := by noncomm_ring
    rw [this, h₂, h₃, h₅, h₆]
    abel⟩
  have hr : IsUnit (1 - (c * g - e)) := IsNilpotent.isUnit_one_sub ⟨2, by
    have : (c * g - e) ^ 2 = (c * g * c) * g - c * g * e - (e * c) * g + e * e := by noncomm_ring
    rw [this, h₁, h₃, h₅, h₇]
    abel⟩
  have h : eliminate g q = (1 - (g * c - e)) * g * (1 - (c * g - e)) := by
    have : (1 - (g * c - e)) * g * (1 - (c * g - e)) = g - g * c * g + e * g * e -
      (e * g * c - e) * g - g * (c * g * e - e) + g * (c * g * c - c) * g := by noncomm_ring
    rw [this, h₁, h₂, h₃, h₄, eliminate]
    simp [c]
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  rw [h, ← hl, ← hr, Units.isUnit_mul_units, Units.isUnit_units_mul]

/-- The elimination commutes with row and column operations that do not use the eliminated row and
column. -/
theorem eliminate_mul_mul {t w : Matrix ι ι A} (ht : ∀ i ≠ q, t i q = 0 ∧ t q i = 0)
    (hw : ∀ i ≠ q, w i q = 0 ∧ w q i = 0) (ht' : IsUnit (t q q)) (hw' : IsUnit (w q q)) :
    eliminate (t * g * w) q = t * eliminate g q * w := by
  have h := mul_mul_apply_of_eq_zero g q (fun i hi ↦ (ht i hi).2) fun i hi ↦ (hw i hi).1
  have h₁ : w * single q q ((t * g * w) q q)⁻¹ʳ * t = single q q (g q q)⁻¹ʳ := by
    rw [mul_single_of_eq_zero w q fun i hi ↦ (hw i hi).1,
      single_mul_of_eq_zero t q fun i hi ↦ (ht i hi).2, h, Ring.inverse_mul (.inr hw'),
      Ring.inverse_mul (.inr hg), ← mul_assoc, Ring.mul_inverse_cancel _ hw', one_mul, mul_assoc,
      Ring.inverse_mul_cancel _ ht', mul_one]
  have h₂ : t * single q q (g q q) * w = single q q ((t * g * w) q q) := by
    rw [mul_single_of_eq_zero t q fun i hi ↦ (ht i hi).1,
      single_mul_of_eq_zero w q fun i hi ↦ (hw i hi).2, h]
  rw [eliminate, eliminate, ← h₂, ← h₁]
  noncomm_ring

theorem map_eliminate {B : Type*} [CommRing B] (f : A →+* B) :
    (eliminate g q).map f = eliminate (g.map f) q := by
  obtain ⟨u, hu⟩ := hg
  ext i j
  rw [map_apply, eliminate_apply, eliminate_apply, map_add, map_sub, map_mul, map_mul, map_apply,
    map_apply, map_apply, map_apply, ← hu, Ring.inverse_unit,
    show f (u : A) = (Units.map f.toMonoidHom u : B) from rfl, Ring.inverse_unit, ← map_inv,
    ← map_apply (f := f) (M := single q q _), map_single]
  rfl

theorem eliminate_apply_same : eliminate g q q q = g q q := by
  rw [eliminate_apply, Ring.mul_inverse_cancel _ hg, one_mul, sub_self, zero_add, single_apply_same]

omit hg [Fintype ι]

variable (g q)

/-- The matrix from which a given one arises by the elimination of given entries. The entries are
multiples of the common entry. -/
def insertEntries (t s : ι → A) : Matrix ι ι A :=
  g + vecMulVec t (g q q • s) - single q q (g q q)

theorem insertEntries_apply (t s : ι → A) (i j : ι) : insertEntries g q t s i j =
    g i j + t i * (g q q * s j) - single q q (g q q) i j := by
  rw [insertEntries, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply]
  rfl

theorem map_insertEntries (t s : ι → A) {B : Type*} [CommRing B] (f : A →+* B) :
    (insertEntries g q t s).map f = insertEntries (g.map f) q (f ∘ t) (f ∘ s) := by
  ext i j
  rw [map_apply, insertEntries_apply, insertEntries_apply, map_sub, map_add, map_mul, map_mul,
    ← map_apply (f := f) (M := single q q _), map_single]
  rfl

section

variable {g q} {t s : ι → A} (h : ∀ i ≠ q, g i q = 0 ∧ g q i = 0) (ht : t q = 1) (hs : s q = 1)
include h

theorem insertEntries_apply_col (hs : s q = 1) (i : ι) :
    insertEntries g q t s i q = t i * g q q := by
  rw [insertEntries_apply, hs, mul_one]
  obtain rfl | hi := eq_or_ne i q
  · rw [single_apply_same]
    ring
  · rw [(h i hi).1, single_apply_of_row_ne hi.symm]
    ring

theorem insertEntries_apply_row (ht : t q = 1) (j : ι) :
    insertEntries g q t s q j = g q q * s j := by
  rw [insertEntries_apply, ht, one_mul]
  obtain rfl | hj := eq_or_ne j q
  · rw [single_apply_same]
    ring
  · rw [(h j hj).2, single_apply_of_col_ne _ _ hj.symm]
    ring

include ht hs

theorem insertEntries_apply_same : insertEntries g q t s q q = g q q := by
  rw [insertEntries_apply_row h ht, hs, mul_one]

variable [Fintype ι]

theorem eliminate_insertEntries (hg : IsUnit (g q q)) :
    eliminate (insertEntries g q t s) q = g := by
  ext i j
  have h' : g q q * (g q q)⁻¹ʳ * (g q q * s j) = g q q * s j := by
    rw [Ring.mul_inverse_cancel _ hg, one_mul]
  rw [eliminate_apply, insertEntries_apply_same h ht hs, insertEntries_apply_row h ht,
    insertEntries_apply_col h hs, insertEntries_apply]
  linear_combination - t i * h'

end

theorem insertEntries_eliminate [Fintype ι] (hg : IsUnit (g q q)) : insertEntries (eliminate g q) q
    (fun i ↦ g i q * (g q q)⁻¹ʳ) (fun j ↦ (g q q)⁻¹ʳ * g q j) = g := by
  ext i j
  have h : (g q q)⁻¹ʳ * g q q = 1 := Ring.inverse_mul_cancel _ hg
  rw [insertEntries_apply, eliminate_apply_same hg, eliminate_apply]
  linear_combination g i q * (g q q)⁻¹ʳ * g q j * h

end WebsterWilliamson
