import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Order.Interval.Finset.Defs

/-!
# Squares of the complex plane

For the pigeonhole argument of Minkowski's first theorem the disc of radius `R` of the complex
plane is cut into squares of side `ρ / 2`: the cell of `z` is the pair of the integral parts of
`2 re z / ρ` and `2 im z / ρ`.

* `SUnitEquation.exists_cells`: two points of one cell are at distance at most `ρ`; the disc of
  radius `R ≥ ρ` meets at most `(9 R / ρ) ^ 2` cells, and its real points at most `9 R / ρ`.
* `SUnitEquation.im_embedding_eq_zero`: the embedding of a real place takes real values.
-/

open NumberField

namespace SUnitEquation

/-- The cell of a complex number for squares of side `ρ / 2`: the integral parts of
`2 re z / ρ` and of `2 im z / ρ`. -/
noncomputable def cell (ρ : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊2 * z.re / ρ⌋, ⌊2 * z.im / ρ⌋)

/-- Two real numbers whose doubles divided by `ρ > 0` have the same integral part differ by at
most `ρ / 2`. -/
theorem abs_sub_le_of_floor_eq {ρ x y : ℝ} (hρ : 0 < ρ) (h : ⌊2 * x / ρ⌋ = ⌊2 * y / ρ⌋) :
    |x - y| ≤ ρ / 2 := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have h2 : 2 * x / ρ - 2 * y / ρ = (x - y) * (2 / ρ) := by ring
  rw [h2, abs_mul, abs_of_pos (div_pos two_pos hρ), ← lt_div_iff₀ (div_pos two_pos hρ)] at h1
  have h3 : (1 : ℝ) / (2 / ρ) = ρ / 2 := by field_simp
  rw [h3] at h1
  exact h1.le

/-- Two complex numbers of one cell are at distance at most `ρ`. -/
theorem norm_sub_le_of_cell_eq {ρ : ℝ} (hρ : 0 < ρ) {z z' : ℂ} (h : cell ρ z = cell ρ z') :
    ‖z - z'‖ ≤ ρ := by
  have hre := abs_sub_le_of_floor_eq hρ (congrArg Prod.fst h)
  have him := abs_sub_le_of_floor_eq hρ (congrArg Prod.snd h)
  calc ‖z - z'‖ ≤ |(z - z').re| + |(z - z').im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re - z'.re| + |z.im - z'.im| := by rw [Complex.sub_re, Complex.sub_im]
    _ ≤ ρ / 2 + ρ / 2 := add_le_add hre him
    _ = ρ := add_halves ρ

/-- For `|x| ≤ R` and `ρ > 0` the integral part of `2 x / ρ` lies between `-(N + 1)` and `N`,
where `N` is the integral part of `2 R / ρ`. -/
theorem floor_mem_Icc {R ρ x : ℝ} (hρ : 0 < ρ) (hx : |x| ≤ R) :
    ⌊2 * x / ρ⌋ ∈ Finset.Icc (-(⌊2 * R / ρ⌋₊ : ℤ) - 1) (⌊2 * R / ρ⌋₊ : ℤ) := by
  have hR : 0 ≤ 2 * R / ρ := div_nonneg (mul_nonneg zero_le_two ((abs_nonneg x).trans hx)) hρ.le
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hup : 2 * x / ρ ≤ 2 * R / ρ := by gcongr
  have hlo : -(2 * R / ρ) ≤ 2 * x / ρ := by
    rw [← neg_div, ← mul_neg]
    gcongr
  have hN : 2 * R / ρ < (⌊2 * R / ρ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith
  · have h3 : ⌊2 * x / ρ⌋ ≤ ⌊2 * R / ρ⌋ := Int.floor_le_floor hup
    have h4 : ⌊2 * R / ρ⌋ = (⌊2 * R / ρ⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hR).symm
    omega

/-- The number of the integers between `-(N + 1)` and `N`, for `N` the integral part of
`2 R / ρ` with `0 < ρ ≤ R`, is at most `6 R / ρ`. -/
theorem card_Icc_le {R ρ : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    ((Finset.Icc (-(⌊2 * R / ρ⌋₊ : ℤ) - 1) (⌊2 * R / ρ⌋₊ : ℤ)).card : ℝ) ≤ 6 * R / ρ := by
  have h1 : (1 : ℝ) ≤ R / ρ := (one_le_div hρ).2 hR
  have h0 : 0 ≤ 2 * R / ρ := div_nonneg (mul_nonneg zero_le_two (hρ.le.trans hR)) hρ.le
  have hN : (⌊2 * R / ρ⌋₊ : ℝ) ≤ 2 * R / ρ := Nat.floor_le h0
  have hc : (Finset.Icc (-(⌊2 * R / ρ⌋₊ : ℤ) - 1) (⌊2 * R / ρ⌋₊ : ℤ)).card
      = 2 * ⌊2 * R / ρ⌋₊ + 2 := by
    rw [Int.card_Icc]
    omega
  rw [hc]
  push_cast
  have h2 : 2 * R / ρ = 2 * (R / ρ) := by ring
  have h3 : 6 * R / ρ = 6 * (R / ρ) := by ring
  rw [h3]
  linarith

/-- **Cells of the complex plane.** For `0 < ρ ≤ R` there is a map `c` of the complex numbers
to pairs of integers such that two numbers with the same value are at distance at most `ρ`, the
numbers of norm at most `R` have at most `(9 R / ρ) ^ 2` values, and the real numbers of
absolute value at most `R` have at most `9 R / ρ` values. -/
theorem exists_cells {R ρ : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    ∃ (c : ℂ → ℤ × ℤ) (T T' : Finset (ℤ × ℤ)),
      (∀ z z' : ℂ, c z = c z' → ‖z - z'‖ ≤ ρ) ∧
      (∀ z : ℂ, ‖z‖ ≤ R → c z ∈ T) ∧ (∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → c z ∈ T') ∧
      (T.card : ℝ) ≤ (9 * R / ρ) ^ 2 ∧ (T'.card : ℝ) ≤ 9 * R / ρ := by
  have hq : 0 ≤ R / ρ := div_nonneg (hρ.le.trans hR) hρ.le
  have h69 : 6 * R / ρ ≤ 9 * R / ρ := by
    have h1 : 6 * R / ρ = 6 * (R / ρ) := by ring
    have h2 : 9 * R / ρ = 9 * (R / ρ) := by ring
    rw [h1, h2]
    linarith
  have hcard := card_Icc_le hρ hR
  refine ⟨cell ρ, Finset.Icc (-(⌊2 * R / ρ⌋₊ : ℤ) - 1) (⌊2 * R / ρ⌋₊ : ℤ) ×ˢ
      Finset.Icc (-(⌊2 * R / ρ⌋₊ : ℤ) - 1) (⌊2 * R / ρ⌋₊ : ℤ),
    Finset.Icc (-(⌊2 * R / ρ⌋₊ : ℤ) - 1) (⌊2 * R / ρ⌋₊ : ℤ) ×ˢ {0},
    fun z z' h => norm_sub_le_of_cell_eq hρ h, fun z hz => ?_, fun z hz him => ?_, ?_, ?_⟩
  · exact Finset.mem_product.2 ⟨floor_mem_Icc hρ ((Complex.abs_re_le_norm z).trans hz),
      floor_mem_Icc hρ ((Complex.abs_im_le_norm z).trans hz)⟩
  · refine Finset.mem_product.2 ⟨floor_mem_Icc hρ ((Complex.abs_re_le_norm z).trans hz), ?_⟩
    simp [cell, him]
  · rw [Finset.card_product, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard.trans h69) 2
  · rw [Finset.card_product, Finset.card_singleton, mul_one]
    exact hcard.trans h69

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- The embedding of a real place takes real values: the imaginary parts of its values are
zero. -/
theorem im_embedding_eq_zero {w : InfinitePlace K} (hw : w.IsReal) (x : K) :
    (w.embedding x).im = 0 := by
  have h : ComplexEmbedding.IsReal w.embedding := InfinitePlace.isReal_iff.1 hw
  rw [← Complex.conj_eq_iff_im, ← ComplexEmbedding.conjugate_coe_eq,
    ComplexEmbedding.isReal_iff.1 h]

end SUnitEquation
