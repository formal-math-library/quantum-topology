/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseResidue
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Ring
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Evaluation of identities between cells on residues

Modulo `n = X³ - 8 X² + 17 X - 5` for `X = 2 ^ 2048` the cubic has the root `X`, so `l ↦ X` gives
residues of the elements of `ℤ[l][s]`. An element with small coordinates is zero when its residue
is. The equations of fields and of unitarity are therefore checked with pairs of natural numbers,
together with a bound that follows from bounds for the tables.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.Residue`, `toResidue`: the residues.
* `SmallIndexSubfactors.ExtendedHaagerup.Evaluated`: residue rows and a bound for a table.
* `SmallIndexSubfactors.ExtendedHaagerup.fieldResidueCheck`, `residueUnitaryCheck`: the tests.

## Main results

* `SmallIndexSubfactors.ExtendedHaagerup.Evaluated.comp`: evaluated tables of products.
* `SmallIndexSubfactors.ExtendedHaagerup.entry_fieldRow_eq_zero`, `unitary_of_residueCheck`:
  soundness.
-/

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

open SparseRow

/-- The root `2 ^ 2048`. -/
def residueRoot : ℕ :=
  (2 ^ 256) ^ 8

/-- The modulus. -/
def residueModulus : ℕ :=
  residueRoot ^ 3 + 17 * residueRoot - (8 * residueRoot ^ 2 + 5)

/-- The residue of `2 - l`. -/
def residueSquare : ℕ :=
  residueModulus + 2 - residueRoot

/-- A pair of natural numbers, for `re + im s` modulo `residueModulus`. -/
structure Residue where
  /-- The residue of the real coordinate. -/
  re : ℕ
  /-- The residue of the coordinate of `s`. -/
  im : ℕ

/-- Zero. -/
instance : Zero Residue :=
  ⟨⟨0, 0⟩⟩

/-- The sum. -/
instance : Add Residue :=
  ⟨fun x y => ⟨Nat.add x.re y.re, Nat.add x.im y.im⟩⟩

/-- The product. -/
instance : Mul Residue :=
  ⟨fun x y => ⟨Nat.add (Nat.mul x.re y.re) (Nat.mul (Nat.mul x.im y.im) residueSquare),
    Nat.add (Nat.mul x.re y.im) (Nat.mul x.im y.re)⟩⟩

/-- The test for zero. -/
def Residue.isZero (x : Residue) : Bool :=
  Nat.beq (Nat.mod x.re residueModulus) 0 && Nat.beq (Nat.mod x.im residueModulus) 0

/-- The conjugate residue. -/
def residueConj (x : Residue) : Residue :=
  ⟨x.re, residueModulus - x.im % residueModulus⟩

/-- The residue of a coordinate. -/
def indexResidue (x : IndexInt) : ℕ :=
  ((x.c₀ + x.c₁ * (residueRoot : ℤ) + x.c₂ * (residueRoot : ℤ) ^ 2) %
    (residueModulus : ℤ)).toNat

/-- The residue of an element. -/
def toResidue (x : CellInt) : Residue :=
  ⟨indexResidue x.re, indexResidue x.im⟩

/-- The ring of residues, `(ℤ / n)[s]`. -/
abbrev ResidueRing : Type :=
  QuadraticAlgebra (ZMod residueModulus) (2 - (residueRoot : ZMod residueModulus)) 0

/-- The value of a residue. -/
def residueValue (x : Residue) : ResidueRing :=
  ⟨x.re, x.im⟩

/-- The value of a coordinate at the root. -/
def rootValue (x : IndexInt) : ZMod residueModulus :=
  x.c₀ + x.c₁ * (residueRoot : ZMod residueModulus) +
    x.c₂ * (residueRoot : ZMod residueModulus) ^ 2

/-- The value of an element in the ring of residues. -/
def cellResidueValue (x : CellInt) : ResidueRing :=
  ⟨rootValue x.re, rootValue x.im⟩

/-- The root is a root of the cubic. -/
theorem residueRoot_root : (residueRoot : ZMod residueModulus) ^ 3 -
    8 * (residueRoot : ZMod residueModulus) ^ 2 + 17 * (residueRoot : ZMod residueModulus) - 5 =
    0 := by
  have h : 8 * residueRoot ^ 2 + 5 ≤ residueRoot ^ 3 + 17 * residueRoot := by decide +kernel
  have h' := ZMod.natCast_self residueModulus
  conv at h' => arg 1; arg 1; rw [residueModulus]
  rw [Nat.cast_sub h] at h'
  push_cast at h'
  linear_combination h'

/-- The residue of `2 - l` is right. -/
theorem residueSquare_cast :
    (residueSquare : ZMod residueModulus) = 2 - (residueRoot : ZMod residueModulus) := by
  rw [residueSquare, Nat.cast_sub (by decide +kernel), Nat.cast_add, ZMod.natCast_self]
  push_cast
  ring

/-- The residue of a coordinate has its value. -/
theorem indexResidue_cast (x : IndexInt) :
    (indexResidue x : ZMod residueModulus) = rootValue x := by
  have h : (residueModulus : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (by decide +kernel)
  rw [indexResidue, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h),
    ZMod.intCast_mod, rootValue]
  push_cast
  ring

/-- The residue of an element has its value. -/
theorem residueValue_toResidue (x : CellInt) :
    residueValue (toResidue x) = cellResidueValue x :=
  QuadraticAlgebra.ext (indexResidue_cast _) (indexResidue_cast _)

/-- Values at the root add. -/
theorem rootValue_add (x y : IndexInt) : rootValue (x + y) = rootValue x + rootValue y := by
  change ((x.c₀ + y.c₀ : ℤ) : ZMod residueModulus) + (x.c₁ + y.c₁ : ℤ) * _ +
    (x.c₂ + y.c₂ : ℤ) * _ = _
  simp only [rootValue]
  push_cast
  ring

/-- Values at the root multiply. -/
theorem rootValue_mul (x y : IndexInt) : rootValue (x * y) = rootValue x * rootValue y := by
  have h := residueRoot_root
  change rootValue ⟨_, _, _⟩ = _
  simp only [rootValue]
  push_cast
  linear_combination (-((x.c₁ : ZMod residueModulus) * y.c₂ + x.c₂ * y.c₁) -
    (x.c₂ : ZMod residueModulus) * y.c₂ * ((residueRoot : ZMod residueModulus) + 8)) * h

/-- The value of zero at the root. -/
theorem rootValue_zero : rootValue 0 = 0 := by
  change ((0 : ℤ) : ZMod residueModulus) + (0 : ℤ) * _ + (0 : ℤ) * _ = 0
  simp

/-- **The value modulo `n` respects the operations.** -/
theorem isValuation_cellResidueValue : IsValuation cellResidueValue where
  map_zero := QuadraticAlgebra.ext rootValue_zero rootValue_zero
  map_add x y := QuadraticAlgebra.ext (rootValue_add _ _) (rootValue_add _ _)
  map_mul x y := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change rootValue (x.re * y.re + ⟨2, -1, 0⟩ * (x.im * y.im)) = _
      simp only [rootValue_add, rootValue_mul, cellResidueValue, QuadraticAlgebra.re_mul]
      simp only [rootValue]
      push_cast
      ring
    · change rootValue (x.re * y.im + x.im * y.re) = _
      simp only [rootValue_add, rootValue_mul, cellResidueValue, QuadraticAlgebra.im_mul]
      ring

/-- **The value of residues respects the operations.** -/
theorem isValuation_residueValue : IsValuation residueValue where
  map_zero := QuadraticAlgebra.ext Nat.cast_zero Nat.cast_zero
  map_add x y := QuadraticAlgebra.ext (Nat.cast_add _ _) (Nat.cast_add _ _)
  map_mul x y := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change ((x.re * y.re + x.im * y.im * residueSquare : ℕ) : ZMod residueModulus) = _
      simp only [residueValue, QuadraticAlgebra.re_mul]
      push_cast [residueSquare_cast]
      ring
    · change ((x.re * y.im + x.im * y.re : ℕ) : ZMod residueModulus) = _
      simp only [residueValue, QuadraticAlgebra.im_mul]
      push_cast
      ring

/-- A residue that passes the test has the value zero. -/
theorem residueValue_eq_zero {x : Residue} (h : x.isZero = true) : residueValue x = 0 := by
  simp only [Residue.isZero, Bool.and_eq_true, Nat.beq_eq] at h
  refine QuadraticAlgebra.ext ?_ ?_
  · exact (ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero h.1)
  · exact (ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero h.2)

/-- The conjugation of the ring of residues. -/
def ringConj (x : ResidueRing) : ResidueRing :=
  ⟨x.re, -x.im⟩

/-- The conjugate residue has the conjugate value. -/
theorem residueValue_residueConj (x : Residue) :
    residueValue (residueConj x) = ringConj (residueValue x) := by
  refine QuadraticAlgebra.ext rfl ?_
  change ((residueModulus - x.im % residueModulus : ℕ) : ZMod residueModulus) =
    -(x.im : ZMod residueModulus)
  rw [Nat.cast_sub (Nat.mod_lt _ (Nat.pos_of_ne_zero (by decide +kernel))).le, ZMod.natCast_self,
    ZMod.natCast_mod, zero_sub]

/-- Conjugation in coordinates has the conjugate value. -/
theorem cellResidueValue_cellConj (x : CellInt) :
    cellResidueValue (cellConj x) = ringConj (cellResidueValue x) := by
  refine QuadraticAlgebra.ext rfl ?_
  change rootValue ⟨_, _, _⟩ = -rootValue x.im
  simp only [rootValue]
  push_cast
  ring

/-- The largest absolute coordinate of an element of `ℤ[l]`. -/
def indexHeight (x : IndexInt) : ℕ :=
  max x.c₀.natAbs (max x.c₁.natAbs x.c₂.natAbs)

/-- The largest absolute coordinate. -/
def cellHeight (x : CellInt) : ℕ :=
  max (indexHeight x.re) (indexHeight x.im)

/-- The bound on coordinates below which vanishing residues mean zero. -/
def heightLimit : ℕ :=
  (2 ^ 255) ^ 8

/-- The height in `ℤ[l]` is subadditive. -/
theorem indexHeight_add (x y : IndexInt) :
    indexHeight (x + y) ≤ indexHeight x + indexHeight y := by
  refine max_le ((Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    (max_le ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_))
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_))) <;>
    first
    | exact (le_max_left _ _).trans (le_max_right _ _)
    | exact (le_max_right _ _).trans (le_max_right _ _)

/-- The coordinates of a product in `ℤ[l]` are at most `200` times the product of the heights. -/
theorem indexHeight_mul (x y : IndexInt) :
    indexHeight (x * y) ≤ 200 * (indexHeight x * indexHeight y) := by
  have b : ∀ u v : ℤ, u.natAbs ≤ indexHeight x → v.natAbs ≤ indexHeight y →
      |u * v| ≤ ((indexHeight x * indexHeight y : ℕ) : ℤ) := by
    intro u v hu hv
    rw [Int.abs_eq_natAbs, Int.natAbs_mul]
    exact_mod_cast Nat.mul_le_mul hu hv
  have hx₀ : x.c₀.natAbs ≤ indexHeight x := le_max_left _ _
  have hx₁ : x.c₁.natAbs ≤ indexHeight x := (le_max_left _ _).trans (le_max_right _ _)
  have hx₂ : x.c₂.natAbs ≤ indexHeight x := (le_max_right _ _).trans (le_max_right _ _)
  have hy₀ : y.c₀.natAbs ≤ indexHeight y := le_max_left _ _
  have hy₁ : y.c₁.natAbs ≤ indexHeight y := (le_max_left _ _).trans (le_max_right _ _)
  have hy₂ : y.c₂.natAbs ≤ indexHeight y := (le_max_right _ _).trans (le_max_right _ _)
  have t₀ := abs_le.1 (b _ _ hx₀ hy₀)
  have t₁ := abs_le.1 (b _ _ hx₀ hy₁)
  have t₂ := abs_le.1 (b _ _ hx₀ hy₂)
  have t₃ := abs_le.1 (b _ _ hx₁ hy₀)
  have t₄ := abs_le.1 (b _ _ hx₁ hy₁)
  have t₅ := abs_le.1 (b _ _ hx₁ hy₂)
  have t₆ := abs_le.1 (b _ _ hx₂ hy₀)
  have t₇ := abs_le.1 (b _ _ hx₂ hy₁)
  have t₈ := abs_le.1 (b _ _ hx₂ hy₂)
  change indexHeight ⟨_, _, _⟩ ≤ _
  generalize hH : indexHeight x * indexHeight y = H at *
  simp only [indexHeight, max_le_iff]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The coordinates of a product are at most `9000` times the product of the heights. -/
theorem isHeight_cellHeight : IsHeight cellHeight 9000 where
  map_zero := rfl
  map_add x y := by
    change max (indexHeight (x.re + y.re)) (indexHeight (x.im + y.im)) ≤ _
    have h₁ := indexHeight_add x.re y.re
    have h₂ := indexHeight_add x.im y.im
    simp only [cellHeight]
    omega
  map_mul x y := by
    change max (indexHeight (x.re * y.re + ⟨2, -1, 0⟩ * (x.im * y.im)))
      (indexHeight (x.re * y.im + x.im * y.re)) ≤ _
    have b : ∀ u v, indexHeight u ≤ cellHeight x → indexHeight v ≤ cellHeight y →
        indexHeight (u * v) ≤ 200 * (cellHeight x * cellHeight y) := fun u v hu hv =>
      (indexHeight_mul u v).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hv))
    have h₁ := b _ _ (le_max_left _ _ : indexHeight x.re ≤ cellHeight x)
      (le_max_left _ _ : indexHeight y.re ≤ cellHeight y)
    have h₂ := b _ _ (le_max_right _ _ : indexHeight x.im ≤ cellHeight x)
      (le_max_right _ _ : indexHeight y.im ≤ cellHeight y)
    have h₃ := b _ _ (le_max_left _ _ : indexHeight x.re ≤ cellHeight x)
      (le_max_right _ _ : indexHeight y.im ≤ cellHeight y)
    have h₄ := b _ _ (le_max_right _ _ : indexHeight x.im ≤ cellHeight x)
      (le_max_left _ _ : indexHeight y.re ≤ cellHeight y)
    -- the coordinates of `(2 - l) z` are at most twenty times those of `z`
    have h₅ : ∀ z : IndexInt, indexHeight (⟨2, -1, 0⟩ * z) ≤ 20 * indexHeight z := fun z => by
      change indexHeight ⟨_, _, _⟩ ≤ _
      simp only [indexHeight, max_le_iff]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    have := indexHeight_add (x.re * y.re) (⟨2, -1, 0⟩ * (x.im * y.im))
    have := indexHeight_add (x.re * y.im) (x.im * y.re)
    have := h₅ (x.im * y.im)
    omega

/-- Small coordinates with residue zero are zero. -/
theorem indexInt_eq_zero {x : IndexInt} (h : rootValue x = 0) (h₀ : x.c₀.natAbs < heightLimit)
    (h₁ : x.c₁.natAbs < heightLimit) (h₂ : x.c₂.natAbs < heightLimit) : x = 0 := by
  have hdvd : (residueModulus : ℤ) ∣
      x.c₀ + x.c₁ * (residueRoot : ℤ) + x.c₂ * (residueRoot : ℤ) ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h, rootValue]
    push_cast
    ring
  have hlim : heightLimit * (1 + residueRoot + residueRoot ^ 2) < residueModulus := by
    decide +kernel
  have hroot : heightLimit ≤ residueRoot := by decide +kernel
  have b₀ : |x.c₀| ≤ (heightLimit : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h₀.le
  have b₁ : |x.c₁| ≤ (heightLimit : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h₁.le
  have b₂ : |x.c₂| ≤ (heightLimit : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h₂.le
  have hlim' : (heightLimit : ℤ) * (1 + residueRoot + (residueRoot : ℤ) ^ 2) < residueModulus := by
    exact_mod_cast hlim
  have hX : (0 : ℤ) < residueRoot := by
    exact_mod_cast (Nat.pos_of_ne_zero (by decide +kernel : residueRoot ≠ 0))
  have hz : x.c₀ + x.c₁ * (residueRoot : ℤ) + x.c₂ * (residueRoot : ℤ) ^ 2 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hdvd (lt_of_le_of_lt ?_ hlim')
    calc _ ≤ |x.c₀ + x.c₁ * (residueRoot : ℤ)| + |x.c₂ * (residueRoot : ℤ) ^ 2| := abs_add_le _ _
      _ ≤ |x.c₀| + |x.c₁ * (residueRoot : ℤ)| + |x.c₂ * (residueRoot : ℤ) ^ 2| :=
        Int.add_le_add_right (abs_add_le _ _) _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos hX, abs_of_pos (pow_pos hX 2)]
        nlinarith [mul_le_mul_of_nonneg_right b₁ hX.le,
          mul_le_mul_of_nonneg_right b₂ (pow_pos hX 2).le]
  have hsmall : ∀ c : ℤ, c.natAbs < heightLimit → |c| < (residueRoot : ℤ) := fun c hc => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hc.trans_le hroot
  have e₀ : x.c₀ = 0 := Int.eq_zero_of_abs_lt_dvd
    ⟨-(x.c₁ + x.c₂ * residueRoot), by linear_combination hz⟩ (hsmall _ h₀)
  have e₁ : x.c₁ = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := (residueRoot : ℤ)) ⟨-x.c₂, ?_⟩ (hsmall _ h₁)
    refine mul_left_cancel₀ hX.ne' ?_
    linear_combination hz - e₀
  have e₂ : x.c₂ = 0 := by
    refine (mul_eq_zero.1 (?_ : x.c₂ * (residueRoot : ℤ) ^ 2 = 0)).resolve_right
      (pow_pos hX 2).ne'
    linear_combination hz - e₀ - (residueRoot : ℤ) * e₁
  cases x
  subst e₀ e₁ e₂
  rfl

/-- Small elements with residue zero are zero. -/
theorem cellValue_eq_zero {x : CellInt} (h : cellResidueValue x = 0)
    (hx : cellHeight x < heightLimit) : cellValue x = 0 := by
  simp only [cellHeight, indexHeight, max_lt_iff] at hx
  obtain ⟨⟨a₀, a₁, a₂⟩, ⟨b₀, b₁, b₂⟩⟩ := hx
  have hr := indexInt_eq_zero (x := x.re) (congrArg QuadraticAlgebra.re h) a₀ a₁ a₂
  have hi := indexInt_eq_zero (x := x.im) (congrArg QuadraticAlgebra.im h) b₀ b₁ b₂
  simp [cellValue, hr, hi, indexInt_value_zero]

/-- Residue rows `U` with the values of the table `T`, whose entries have height at most `B`. -/
structure Evaluated (T : ℕ → List (ℕ × CellInt)) (U : ℕ → List (ℕ × Residue)) (B : ℕ) : Prop where
  /-- The residues have the values of the table. -/
  agree : mapTable residueValue U = mapTable cellResidueValue T
  /-- The bound. -/
  bounded : ∀ i, Bounded cellHeight B (T i)

/-- The residues of a table have the values of the table. -/
theorem mapTable_toResidue (T : ℕ → List (ℕ × CellInt)) :
    mapTable residueValue (mapTable toResidue T) = mapTable cellResidueValue T := by
  funext i
  simp [mapTable, mapRow, residueValue_toResidue]

/-- The residues of a bounded table. -/
theorem evaluated_table {T : ℕ → List (ℕ × CellInt)} {B : ℕ}
    (h : ∀ i, Bounded cellHeight B (T i)) : Evaluated T (mapTable toResidue T) B :=
  ⟨mapTable_toResidue T, h⟩

/-- Evaluated scaled rows. -/
theorem Evaluated.scale {S : ℕ → List (ℕ × CellInt)} {U : ℕ → List (ℕ × Residue)} {B H : ℕ}
    (h : Evaluated S U B) {D : ℕ → CellInt} (hD : ∀ i, cellHeight (D i) ≤ H) :
    Evaluated (scaleRow S D) (scaleRow U fun i => toResidue (D i)) (9000 * (B * H)) := by
  refine ⟨?_, bounded_scaleRow isHeight_cellHeight h.bounded hD⟩
  rw [mapTable_scaleRow isValuation_residueValue.map_mul,
    mapTable_scaleRow isValuation_cellResidueValue.map_mul, h.agree]
  simp only [residueValue_toResidue]

/-- Evaluated transposed rows. -/
theorem Evaluated.dual {S : ℕ → List (ℕ × CellInt)} {U : ℕ → List (ℕ × Residue)} {B H : ℕ}
    (h : Evaluated S U B) {D : ℕ → CellInt} (hD : ∀ i, cellHeight (D i) ≤ H) :
    Evaluated (dualRow cellConj S D) (dualRow residueConj U fun i => toResidue (D i))
      (9000 * (B * H)) := by
  refine ⟨?_, bounded_dualRow isHeight_cellHeight (fun x => ?_) h.bounded hD⟩
  · rw [mapTable_dualRow isValuation_residueValue.map_mul residueValue_residueConj,
      mapTable_dualRow isValuation_cellResidueValue.map_mul cellResidueValue_cellConj, h.agree]
    simp only [residueValue_toResidue]
  · simp [cellHeight, indexHeight, cellConj]

/-- Evaluated rows of products. -/
theorem Evaluated.comp {T T' : ℕ → List (ℕ × CellInt)} {U U' : ℕ → List (ℕ × Residue)} {B B' : ℕ}
    (h : Evaluated T U B) (h' : Evaluated T' U' B') (m : ℕ) (ends ends' : ℕ → ℕ × ℕ) :
    Evaluated (compRow m ends ends' T T') (compRow m ends ends' U U') (9000 * (B * B')) := by
  refine ⟨?_, bounded_compRow isHeight_cellHeight h.bounded h'.bounded⟩
  rw [mapTable_compRow isValuation_residueValue.map_mul,
    mapTable_compRow isValuation_cellResidueValue.map_mul, h.agree, h'.agree]

/-- A residue row passes: few entries and all sums zero. -/
noncomputable def residueRowCheck (B : ℕ) (l : List (ℕ × Residue)) : Bool :=
  Nat.blt (l.length * B) heightLimit && allZero Residue.isZero l

/-- The field equations on residues. -/
noncomputable def fieldResidueCheck (U U' c : ℕ → List (ℕ × Residue)) (κ' negκ : Residue) (B : ℕ)
    (edges : List ℕ) : Bool :=
  allEval (fun f => residueRowCheck B (fieldRow U U' c κ' negκ f)) edges

/-- Rows with the same values have the same lengths. -/
theorem length_eq_of_mapRow_eq {l : List (ℕ × CellInt)} {l' : List (ℕ × Residue)}
    (h : mapRow residueValue l' = mapRow cellResidueValue l) : l.length = l'.length := by
  simpa [mapRow] using (congrArg List.length h).symm

/-- A row that passes on residues vanishes. -/
theorem entry_eq_zero_of_residueRowCheck {l : List (ℕ × CellInt)} {l' : List (ℕ × Residue)}
    {B : ℕ} (hB : Bounded cellHeight B l) (hlen : l.length = l'.length)
    (h : residueRowCheck B l' = true) {q : ℕ}
    (heq : entry cellResidueValue l q = entry residueValue l' q) : entry cellValue l q = 0 := by
  simp only [residueRowCheck, Bool.and_eq_true, Nat.blt_eq] at h
  refine entry_eq_zero_of_height isValuation_cellValue isValuation_cellResidueValue
    isHeight_cellHeight (fun _ => cellValue_eq_zero) hB (hlen ▸ h.1) q ?_
  rw [heq]
  exact entry_eq_zero_of_allZero isValuation_residueValue (fun _ => residueValue_eq_zero) h.2 q

/-- **Soundness for the field equations.** -/
theorem entry_fieldRow_eq_zero {T T' c : ℕ → List (ℕ × CellInt)} {U U' : ℕ → List (ℕ × Residue)}
    {B B' Bc H : ℕ} (hT : Evaluated T U B) (hT' : Evaluated T' U' B')
    (hc : ∀ i, Bounded cellHeight Bc (c i)) {κ' negκ : CellInt} (hκ : cellHeight κ' ≤ H)
    (hκ' : cellHeight negκ ≤ H) {edges : List ℕ}
    (h : fieldResidueCheck U U' (mapTable toResidue c) (toResidue κ') (toResidue negκ)
      (9000 * (9000 * (H * (Bc * max B B')))) edges = true)
    (f : ℕ) (hf : f ∈ edges) (q : ℕ) :
    entry cellValue (fieldRow T T' c κ' negκ f) q = 0 := by
  refine entry_eq_zero_of_residueRowCheck
    (bounded_fieldRow isHeight_cellHeight hT.bounded hT'.bounded hc hκ hκ' f)
    (length_eq_of_mapRow_eq ?_) (List.all_eq_true.1 ((allEval_eq _ _).symm.trans h) f hf)
    (entry_fieldRow_congr isValuation_cellResidueValue.map_mul isValuation_residueValue.map_mul
      residueValue_toResidue hT.agree hT'.agree κ' negκ f q)
  rw [mapRow_fieldRow isValuation_residueValue.map_mul,
    mapRow_fieldRow isValuation_cellResidueValue.map_mul, hT.agree, hT'.agree,
    residueValue_toResidue, residueValue_toResidue, (evaluated_table hc).agree]

/-- The bound for the coordinates in the tables of scaled data. -/
def cellLimit : ℕ :=
  2 ^ 128

/-- The bound for the weights of the unitarity conditions. -/
def weightLimit : ℕ :=
  9000 * (cellLimit * cellLimit)

/-- The weight of an edge: a scale times the gauge weight of one end. -/
def edgeWeight (Δ wt : ℕ → IndexInt) (u : ℕ → ℕ) (i : ℕ) : CellInt :=
  ofIndexInt (Δ i) * ofIndexInt (wt (u i))

/-- Its residue. -/
def weightResidue (Δ wt : ℕ → IndexInt) (u : ℕ → ℕ) (i : ℕ) : Residue :=
  toResidue (ofIndexInt (Δ i)) * toResidue (ofIndexInt (wt (u i)))

/-- The residue has the value of the weight. -/
theorem residueValue_weightResidue (Δ wt : ℕ → IndexInt) (u : ℕ → ℕ) (i : ℕ) :
    residueValue (weightResidue Δ wt u i) = cellResidueValue (edgeWeight Δ wt u i) := by
  rw [weightResidue, edgeWeight, isValuation_residueValue.map_mul,
    isValuation_cellResidueValue.map_mul, residueValue_toResidue, residueValue_toResidue]

/-- One of the two unitarity conditions on the first `n` edges: bounds for the tables, and the
rows on residues. -/
noncomputable def residueUnitaryCheck (n N : ℕ) (u v : ℕ → ℕ) (nb : ℕ → List ℕ)
    (S : ℕ → List (ℕ × CellInt)) (Δ wK wL : ℕ → IndexInt) (negk : CellInt) : Bool :=
  endCheck n N v nb && (Nat.ble (cellHeight negk) weightLimit &&
    allEval (fun i =>
      allEval (fun p => Nat.ble (cellHeight p.2) cellLimit) (S i) &&
        (Nat.ble (indexHeight (Δ i)) cellLimit && (Nat.ble (indexHeight (wK (u i))) cellLimit &&
          (Nat.ble (indexHeight (wL (v i))) cellLimit &&
            residueRowCheck
              (9000 * (9000 * (weightLimit * (9000 * (cellLimit * weightLimit))) * cellLimit) +
                weightLimit)
              (unitaryRow N u v nb (mapTable toResidue S) (weightResidue Δ wK u)
                (weightResidue Δ wL v) (toResidue negk) i)))))
      (List.range n))

/-- The height of a weight. -/
theorem cellHeight_edgeWeight_le {Δ wt : ℕ → IndexInt} {u : ℕ → ℕ} {i : ℕ}
    (hΔ : indexHeight (Δ i) ≤ cellLimit) (hw : indexHeight (wt (u i)) ≤ cellLimit) :
    cellHeight (edgeWeight Δ wt u i) ≤ weightLimit := by
  refine (isHeight_cellHeight.map_mul _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)) <;>
    exact max_le (by assumption) (Nat.zero_le _)

/-- **Soundness of the unitarity test on residues.** -/
theorem unitary_of_residueCheck {E : Type} [Fintype E] [DecidableEq E] {key : E → ℕ}
    (hkey : Function.Injective key) {n : ℕ} (hn : ∀ j, j < n ↔ ∃ e, key e = j) {N : ℕ}
    {u v : ℕ → ℕ} {nb : ℕ → List ℕ} {S : ℕ → List (ℕ × CellInt)} {Δ wK wL : ℕ → IndexInt}
    {k negk : CellInt} (hk : k * k + negk = 0) (hS : ∀ i < n, ∀ p ∈ S i, p.1 < n)
    (h : residueUnitaryCheck n N u v nb S Δ wK wL negk = true) (e₁ e₂ : E) {d : ℕ} (hd : d < N)
    (he : u (key e₁) = u (key e₂)) (hd₁ : d ∈ nb (v (key e₁))) :
    (∑ e', if v (key e') = d then entry cellValue (S (key e₁)) (key e') *
        entry cellValue (S (key e')) (key e₂) * cellValue (edgeWeight Δ wK u (key e')) else 0) *
        cellValue (edgeWeight Δ wL v (key e₁)) =
      if e₁ = e₂ then cellValue k * cellValue k else 0 := by
  simp only [residueUnitaryCheck, allEval_eq, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq,
    List.mem_range] at h
  obtain ⟨hend, hneg, hrows⟩ := h
  refine unitary_of_rows isValuation_cellValue hkey hn hk hS hend (fun i hi q => ?_) e₁ e₂ hd he
    hd₁
  have hmap : mapRow residueValue (unitaryRow N u v nb (mapTable toResidue S)
      (weightResidue Δ wK u) (weightResidue Δ wL v) (toResidue negk) i) =
      mapRow cellResidueValue (unitaryRow N u v nb S (edgeWeight Δ wK u) (edgeWeight Δ wL v)
        negk i) := by
    rw [mapRow_unitaryRow isValuation_residueValue.map_mul,
      mapRow_unitaryRow isValuation_cellResidueValue.map_mul]
    simp [mapTable_toResidue, residueValue_toResidue, residueValue_weightResidue]
  refine entry_eq_zero_of_residueRowCheck
    (bounded_unitaryRow isHeight_cellHeight hS (fun j hj p hp => (hrows j hj).1 p hp)
      (fun j hj => cellHeight_edgeWeight_le (hrows j hj).2.1 (hrows j hj).2.2.1)
      (fun j hj => cellHeight_edgeWeight_le (hrows j hj).2.1 (hrows j hj).2.2.2.1) hneg hi)
    (length_eq_of_mapRow_eq hmap) (hrows i hi).2.2.2.2 ?_
  have h1 := entry_mapRow cellResidueValue id
    (unitaryRow N u v nb S (edgeWeight Δ wK u) (edgeWeight Δ wL v) negk i) q
  have h2 := entry_mapRow residueValue id (unitaryRow N u v nb (mapTable toResidue S)
    (weightResidue Δ wK u) (weightResidue Δ wL v) (toResidue negk) i) q
  rw [hmap] at h2
  exact h1.symm.trans h2

end ExtendedHaagerup

end SmallIndexSubfactors
