import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GoldenCell
import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseResidue
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Residues of exact golden cells

Modulo `M = S⁴ - S² - 1` for `S = 2 ^ 192` the quartic has the root `S`, so `s ↦ S` gives residues
of the elements of `ℤ[√φ][√-q]`: pairs of natural numbers, which the kernel multiplies with single
operations on natural numbers. An element with small coordinates is zero when its residue is, so
a linear identity between bounded rows may be evaluated on residues.

## Main definitions

* `FarTopology.Subfactor.GoldenResidue q`: the residues, with `ofCell` and `value`.
* `FarTopology.Subfactor.GoldenCell.height`: the largest absolute coordinate.
* `FarTopology.Subfactor.GoldenResidue.rowsBoundCheck`: the test that bounds a table of rows.

## Main results

* `FarTopology.Subfactor.GoldenResidue.isValuation_cellValue`, `isValuation_value`
* `FarTopology.Subfactor.GoldenCell.isHeight_height`
* `FarTopology.Subfactor.GoldenResidue.value_eq_zero_of_small`
-/

open SmallIndexSubfactors
open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor

namespace GoldenRoot

/-- The largest absolute coordinate. -/
def height (x : GoldenRoot) : ℕ :=
  max (max x.c₀.natAbs x.c₁.natAbs) (max x.c₂.natAbs x.c₃.natAbs)

/-- A height bound on the four coordinates. -/
theorem height_le_iff {x : GoldenRoot} {B : ℕ} : height x ≤ B ↔
    x.c₀.natAbs ≤ B ∧ x.c₁.natAbs ≤ B ∧ x.c₂.natAbs ≤ B ∧ x.c₃.natAbs ≤ B := by
  simp only [height, max_le_iff, and_assoc]

/-- The height is subadditive. -/
theorem height_add (x y : GoldenRoot) : height (x + y) ≤ height x + height y := by
  obtain ⟨h0, h1, h2, h3⟩ := height_le_iff.1 (le_refl (height x))
  obtain ⟨k0, k1, k2, k3⟩ := height_le_iff.1 (le_refl (height y))
  exact height_le_iff.2 ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add h0 k0),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 k1),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add h2 k2),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add h3 k3)⟩

/-- Each coordinate of a product has at most eight products of coordinates. -/
theorem height_mul (x y : GoldenRoot) : height (x * y) ≤ 8 * (height x * height y) := by
  obtain ⟨h0, h1, h2, h3⟩ := height_le_iff.1 (le_refl (height x))
  obtain ⟨k0, k1, k2, k3⟩ := height_le_iff.1 (le_refl (height y))
  have hp : ∀ {a b : ℤ}, a.natAbs ≤ height x → b.natAbs ≤ height y →
      -((height x * height y : ℕ) : ℤ) ≤ a * b ∧ a * b ≤ ((height x * height y : ℕ) : ℤ) :=
    fun {a b} ha hb => by
      rw [← abs_le, ← Int.natCast_natAbs, Int.natAbs_mul, Int.ofNat_le]
      exact Nat.mul_le_mul ha hb
  have hle : ∀ {z : ℤ} {n : ℕ}, -(n : ℤ) ≤ z → z ≤ n → z.natAbs ≤ n := fun {z n} h₁ h₂ => by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact abs_le.2 ⟨h₁, h₂⟩
  change height ⟨_, _, _, _⟩ ≤ _
  generalize height x * height y = P at hp
  rw [height_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t := And.intro (hp h0 k0) (And.intro (hp h1 k3) (And.intro (hp h2 k2) (And.intro
      (hp h3 k1) (hp h3 k3))))
    generalize x.c₀ * y.c₀ = a₁, x.c₁ * y.c₃ = a₂, x.c₂ * y.c₂ = a₃, x.c₃ * y.c₁ = a₄,
      x.c₃ * y.c₃ = a₅ at t ⊢
    exact hle (by push_cast; omega) (by push_cast; omega)
  · have t := And.intro (hp h0 k1) (And.intro (hp h1 k0) (And.intro (hp h2 k3) (hp h3 k2)))
    generalize x.c₀ * y.c₁ = a₁, x.c₁ * y.c₀ = a₂, x.c₂ * y.c₃ = a₃, x.c₃ * y.c₂ = a₄ at t ⊢
    exact hle (by push_cast; omega) (by push_cast; omega)
  · have t := And.intro (hp h0 k2) (And.intro (hp h1 k1) (And.intro (hp h2 k0) (And.intro
      (hp h1 k3) (And.intro (hp h2 k2) (And.intro (hp h3 k1) (hp h3 k3))))))
    generalize x.c₀ * y.c₂ = a₁, x.c₁ * y.c₁ = a₂, x.c₂ * y.c₀ = a₃, x.c₁ * y.c₃ = a₄,
      x.c₂ * y.c₂ = a₅, x.c₃ * y.c₁ = a₆, x.c₃ * y.c₃ = a₇ at t ⊢
    exact hle (by push_cast; omega) (by push_cast; omega)
  · have t := And.intro (hp h0 k3) (And.intro (hp h1 k2) (And.intro (hp h2 k1) (And.intro
      (hp h3 k0) (And.intro (hp h2 k3) (hp h3 k2)))))
    generalize x.c₀ * y.c₃ = a₁, x.c₁ * y.c₂ = a₂, x.c₂ * y.c₁ = a₃, x.c₃ * y.c₀ = a₄,
      x.c₂ * y.c₃ = a₅, x.c₃ * y.c₂ = a₆ at t ⊢
    exact hle (by push_cast; omega) (by push_cast; omega)

end GoldenRoot

namespace GoldenCell

variable {q : ℕ}

/-- The largest absolute coordinate. -/
def height (x : GoldenCell q) : ℕ :=
  max x.re.height x.im.height

/-- The factor by which heights of products grow. -/
def heightFactor (q : ℕ) : ℕ :=
  16 + 64 * q

/-- **The height is a height.** -/
theorem isHeight_height : SparseRow.IsHeight (height (q := q)) (heightFactor q) where
  map_zero := rfl
  map_add x y := by
    change max (x.re + y.re).height (x.im + y.im).height ≤ _
    have h1 := GoldenRoot.height_add x.re y.re
    have h2 := GoldenRoot.height_add x.im y.im
    simp only [height]
    omega
  map_mul x y := by
    have hb : ∀ a b : GoldenRoot, a.height ≤ height x → b.height ≤ height y →
        (a * b).height ≤ 8 * (height x * height y) := fun a b ha hb =>
      (GoldenRoot.height_mul a b).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb))
    have h1 := hb x.re y.re (le_max_left _ _) (le_max_left _ _)
    have h2 := hb x.im y.im (le_max_right _ _) (le_max_right _ _)
    have h3 := hb x.re y.im (le_max_left _ _) (le_max_right _ _)
    have h4 := hb x.im y.re (le_max_right _ _) (le_max_left _ _)
    have hq : (⟨-(q : ℤ), 0, 0, 0⟩ : GoldenRoot).height = q := by simp [GoldenRoot.height]
    have h5 := GoldenRoot.height_mul ⟨-(q : ℤ), 0, 0, 0⟩ (x.im * y.im)
    rw [hq] at h5
    have h6 := h5.trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left q h2))
    change max (x.re * y.re + ⟨-(q : ℤ), 0, 0, 0⟩ * (x.im * y.im)).height
      (x.re * y.im + x.im * y.re).height ≤ _
    have h7 := GoldenRoot.height_add (x.re * y.re) (⟨-(q : ℤ), 0, 0, 0⟩ * (x.im * y.im))
    have h8 := GoldenRoot.height_add (x.re * y.im) (x.im * y.re)
    rw [show heightFactor q * (height x * height y) =
      16 * (height x * height y) + 8 * (q * (8 * (height x * height y))) by
        rw [heightFactor]; ring]
    omega

end GoldenCell

/-- A pair of natural numbers, for `re + im u` modulo the modulus. -/
structure GoldenResidue (q : ℕ) where
  /-- The residue of the real coordinate. -/
  re : ℕ
  /-- The residue of the coordinate of `u`. -/
  im : ℕ

namespace GoldenResidue

variable {q : ℕ}

/-- The root `2 ^ 192`. -/
def root : ℕ :=
  2 ^ 192

/-- The modulus. -/
def modulus : ℕ :=
  root ^ 4 - (root ^ 2 + 1)

/-- The residue of `-q`. -/
def negSquare (q : ℕ) : ℕ :=
  modulus * q - q

instance : Zero (GoldenResidue q) :=
  ⟨⟨0, 0⟩⟩

instance : Add (GoldenResidue q) :=
  ⟨fun x y => ⟨Nat.add x.re y.re, Nat.add x.im y.im⟩⟩

instance : Mul (GoldenResidue q) :=
  ⟨fun x y => ⟨Nat.add (Nat.mul x.re y.re) (Nat.mul (Nat.mul x.im y.im) (negSquare q)),
    Nat.add (Nat.mul x.re y.im) (Nat.mul x.im y.re)⟩⟩

/-- The test for zero. -/
def isZero (x : GoldenResidue q) : Bool :=
  Nat.beq (Nat.mod x.re modulus) 0 && Nat.beq (Nat.mod x.im modulus) 0

/-- The residue of an element of `ℤ[s]`. -/
def ofRoot (x : GoldenRoot) : ℕ :=
  ((x.c₀ + x.c₁ * (root : ℤ) + x.c₂ * (root : ℤ) ^ 2 + x.c₃ * (root : ℤ) ^ 3) %
    (modulus : ℤ)).toNat

/-- The residue of a cell. -/
def ofCell (x : GoldenCell q) : GoldenResidue q :=
  ⟨ofRoot x.re, ofRoot x.im⟩

/-- The ring of residues, `(ℤ / M)[u]`. -/
abbrev Ring (q : ℕ) : Type :=
  QuadraticAlgebra (ZMod modulus) (-(q : ZMod modulus)) 0

/-- The value of a residue. -/
def value (x : GoldenResidue q) : Ring q :=
  ⟨x.re, x.im⟩

/-- The value of an element of `ℤ[s]` at the root. -/
def rootValue (x : GoldenRoot) : ZMod modulus :=
  x.c₀ + x.c₁ * (root : ZMod modulus) + x.c₂ * (root : ZMod modulus) ^ 2 +
    x.c₃ * (root : ZMod modulus) ^ 3

/-- The value of a cell in the ring of residues. -/
def cellValue (x : GoldenCell q) : Ring q :=
  ⟨rootValue x.re, rootValue x.im⟩

/-- The modulus is not zero. -/
theorem modulus_ne_zero : modulus ≠ 0 := by
  decide +kernel

/-- The root is a root of the quartic. -/
theorem root_pow_four : (root : ZMod modulus) ^ 4 = (root : ZMod modulus) ^ 2 + 1 := by
  have h' := ZMod.natCast_self modulus
  conv at h' => arg 1; arg 1; rw [modulus]
  rw [Nat.cast_sub (by decide +kernel)] at h'
  push_cast at h'
  linear_combination h'

/-- The residue of a cell has its value. -/
theorem value_ofCell (x : GoldenCell q) : value (ofCell x) = cellValue x := by
  have key : ∀ y : GoldenRoot, (ofRoot y : ZMod modulus) = rootValue y := fun y => by
    rw [ofRoot, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 modulus_ne_zero)),
      ZMod.intCast_mod, rootValue]
    push_cast
    ring
  exact QuadraticAlgebra.ext (key _) (key _)

/-- Values at the root add. -/
theorem rootValue_add (x y : GoldenRoot) : rootValue (x + y) = rootValue x + rootValue y := by
  change rootValue ⟨_, _, _, _⟩ = _
  simp only [rootValue]
  push_cast
  ring

/-- Values at the root multiply. -/
theorem rootValue_mul (x y : GoldenRoot) : rootValue (x * y) = rootValue x * rootValue y := by
  change rootValue ⟨_, _, _, _⟩ = _
  simp only [rootValue]
  push_cast
  linear_combination -((x.c₁ * y.c₃ + x.c₂ * y.c₂ + x.c₃ * y.c₁ : ZMod modulus) +
    (x.c₂ * y.c₃ + x.c₃ * y.c₂) * (root : ZMod modulus) +
    (x.c₃ * y.c₃) * ((root : ZMod modulus) ^ 2 + 1)) * root_pow_four

/-- **The value modulo `M` respects the operations.** -/
theorem isValuation_cellValue : SparseRow.IsValuation (cellValue (q := q)) where
  map_zero := QuadraticAlgebra.ext (by simp [cellValue, rootValue,
    show (0 : GoldenCell q).re = ⟨0, 0, 0, 0⟩ from rfl]) (by simp [cellValue, rootValue,
    show (0 : GoldenCell q).im = ⟨0, 0, 0, 0⟩ from rfl])
  map_add x y := QuadraticAlgebra.ext (rootValue_add _ _) (rootValue_add _ _)
  map_mul x y := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change rootValue (x.re * y.re + ⟨-(q : ℤ), 0, 0, 0⟩ * (x.im * y.im)) = _
      simp only [rootValue_add, rootValue_mul, cellValue, QuadraticAlgebra.re_mul]
      simp only [rootValue]
      push_cast
      ring
    · change rootValue (x.re * y.im + x.im * y.re) = _
      simp only [rootValue_add, rootValue_mul, cellValue, QuadraticAlgebra.im_mul]
      ring

/-- **The value of residues respects the operations.** -/
theorem isValuation_value : SparseRow.IsValuation (value (q := q)) where
  map_zero := QuadraticAlgebra.ext Nat.cast_zero Nat.cast_zero
  map_add x y := QuadraticAlgebra.ext (Nat.cast_add _ _) (Nat.cast_add _ _)
  map_mul x y := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change ((x.re * y.re + x.im * y.im * negSquare q : ℕ) : ZMod modulus) = _
      rw [negSquare, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero modulus_ne_zero)),
        Nat.cast_mul, ZMod.natCast_self]
      simp only [value, QuadraticAlgebra.re_mul]
      ring
    · change ((x.re * y.im + x.im * y.re : ℕ) : ZMod modulus) = _
      simp only [value, QuadraticAlgebra.im_mul]
      push_cast
      ring

/-- A residue that passes the test has the value zero. -/
theorem value_eq_zero {x : GoldenResidue q} (h : x.isZero = true) : value x = 0 := by
  simp only [isZero, Bool.and_eq_true, Nat.beq_eq] at h
  exact QuadraticAlgebra.ext ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero h.1))
    ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero h.2))

/-- The heights below this bound are small. -/
def heightLimit : ℕ :=
  2 ^ 190

/-- A small element of `ℤ[s]` with vanishing value at the root vanishes. -/
theorem eq_zero_of_rootValue_eq_zero {x : GoldenRoot} (h : rootValue x = 0)
    (hx : x.height < heightLimit) : x = 0 := by
  have hd : ((modulus : ℕ) : ℤ) ∣
      x.c₀ + x.c₁ * (root : ℤ) + x.c₂ * (root : ℤ) ^ 2 + x.c₃ * (root : ℤ) ^ 3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  obtain ⟨a, b, c, d⟩ := x
  simp only [GoldenRoot.height, heightLimit, max_lt_iff] at hx
  obtain ⟨⟨ha, hb⟩, hc, hd'⟩ := hx
  simp only at hd
  have hM : ((modulus : ℕ) : ℤ) = (root : ℤ) ^ 4 - ((root : ℤ) ^ 2 + 1) := by decide +kernel
  have hS : ((root : ℕ) : ℤ) = 4 * 2 ^ 190 := by decide +kernel
  rw [hM] at hd
  generalize hT : (root : ℤ) = S at hd hS
  have ha' : |a| < 2 ^ 190 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast ha
  have hb' : |b| < 2 ^ 190 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hb
  have hc' : |c| < 2 ^ 190 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hc
  have hd'' : |d| < 2 ^ 190 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hd'
  generalize (2 : ℤ) ^ 190 = L at ha' hb' hc' hd'' hS
  rw [abs_lt] at ha' hb' hc' hd''
  have hL : 1 ≤ L := by omega
  subst hS
  have hsum : a + b * (4 * L) + c * (4 * L) ^ 2 + d * (4 * L) ^ 3 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (L : ℤ), pow_pos (show 0 < L by omega) 3,
      pow_pos (show 0 < L by omega) 4, mul_le_mul_of_nonneg_left hb'.2.le (show 0 ≤ L by omega)]
  have key : ∀ u v : ℤ, -L < u → u < L → u + 4 * L * v = 0 → u = 0 ∧ v = 0 := by
    intro u v h1 h2 h3
    have hv : v = 0 := by nlinarith
    subst hv
    omega
  obtain ⟨rfl, h1⟩ := key a (b + 4 * L * (c + 4 * L * d)) ha'.1 ha'.2 (by linear_combination hsum)
  obtain ⟨rfl, h2⟩ := key b (c + 4 * L * d) hb'.1 hb'.2 h1
  obtain ⟨rfl, rfl⟩ := key c d hc'.1 hc'.2 h2
  rfl

/-- **A small cell with vanishing residue has the value zero.** -/
theorem value_eq_zero_of_small {x : GoldenCell q} (h : cellValue x = 0)
    (hx : x.height < heightLimit) : GoldenCell.value x = 0 := by
  simp only [GoldenCell.height, max_lt_iff] at hx
  have h1 := eq_zero_of_rootValue_eq_zero (congrArg QuadraticAlgebra.re h) hx.1
  have h2 := eq_zero_of_rootValue_eq_zero (congrArg QuadraticAlgebra.im h) hx.2
  simp [GoldenCell.value, h1, h2, GoldenRoot.value_zero]

/-- The test that all rows of a table have coordinates at most `B`. -/
noncomputable def rowsBoundCheck (B : ℕ) (T : Table (List (ℕ × GoldenCell q))) : Bool :=
  Table.rec (motive := fun _ => Bool)
    (fun r => SparseRow.allEval (fun p => Nat.ble p.2.height B) r)
    (fun _ _ _ l r => l && r) T

/-- The rows of a table that passes are bounded. -/
theorem bounded_of_rowsBoundCheck {B : ℕ} {T : Table (List (ℕ × GoldenCell q))}
    (h : rowsBoundCheck B T = true) (i : ℕ) : SparseRow.Bounded GoldenCell.height B (T.get i) := by
  induction T with
  | leaf r =>
    intro p hp
    change SparseRow.allEval (fun p => Nat.ble p.2.height B) r = true at h
    rw [SparseRow.allEval_eq, List.all_eq_true] at h
    exact Nat.le_of_ble_eq_true (h p hp)
  | branch k l r ihl ihr =>
    change (rowsBoundCheck B l && rowsBoundCheck B r) = true at h
    rw [Bool.and_eq_true] at h
    change SparseRow.Bounded _ _ (bif Nat.ble k i then r.get i else l.get i)
    cases Nat.ble k i
    · exact ihl h.1
    · exact ihr h.2

end GoldenResidue

end FarTopology.Subfactor
