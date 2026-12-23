/-
A homogeneous homeomorphism of the disc with the triangle.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Round coordinates on triangles

The weights of three corners with sum `ρ` are parametrised by the plane, radially from the
barycentre: they are all non-negative exactly on the disc of radius `ρ`, and one of them vanishes
exactly on its circle.  Conjugation exchanges the last two corners.

## Main definitions and results

* `LowDimensionalTopology.TriangleDisc.weight`, `sum_weight`, `weight_nonneg_iff`, `exists_weight_eq`.
* `LowDimensionalTopology.TriangleDisc.weight_conj`.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology.TriangleDisc

/-- The coordinates of a vector along the three corners of an equilateral triangle. -/
def height (z : ℂ) : Fin 3 → ℝ :=
  ![z.re, (-z.re + Real.sqrt 3 * z.im) / 2, (-z.re - Real.sqrt 3 * z.im) / 2]

/-- The norm whose unit ball is the triangle. -/
def size (z : ℂ) : ℝ := max (-2 * height z 0) (max (-2 * height z 1) (-2 * height z 2))

theorem continuous_height (j : Fin 3) : Continuous fun z => height z j := by
  fin_cases j <;> simp [height] <;> fun_prop

theorem continuous_size : Continuous size :=
  (continuous_const.mul (continuous_height 0)).max
    ((continuous_const.mul (continuous_height 1)).max (continuous_const.mul (continuous_height 2)))

theorem height_smul (c : ℝ) (z : ℂ) (j : Fin 3) : height (c • z) j = c * height z j := by
  fin_cases j <;> simp [height] <;> ring

theorem size_smul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : size (c • z) = c * size z := by
  simp only [size, height_smul, mul_max_of_nonneg _ _ hc, mul_left_comm (-2 : ℝ)]

/-- The size is at least the norm. -/
theorem norm_le_size (z : ℂ) : ‖z‖ ≤ size z := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h0 : -2 * z.re ≤ size z := le_max_of_le_left (le_of_eq (by simp [height]))
  have h1 : z.re + Real.sqrt 3 * |z.im| ≤ size z := by
    rcases abs_cases z.im with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_max_of_le_right (le_max_of_le_right (le_of_eq (by simp [height]; ring)))
    · exact le_max_of_le_right (le_max_of_le_left (le_of_eq (by simp [height]; ring)))
  have hb := abs_nonneg z.im
  have hsb := mul_nonneg hs hb
  have hm : 0 ≤ size z := by
    rcases le_or_gt 0 z.re with hr | hr <;> linarith
  rw [Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  rw [Complex.normSq_apply, ← abs_mul_abs_self z.im]
  rcases le_or_gt (Real.sqrt 3 * -z.re) |z.im| with hc | hc
  · rcases le_or_gt 0 z.re with hr | hr
    · nlinarith [mul_nonneg hr hsb, mul_le_mul h1 h1 (by linarith) hm]
    · have hpos : 0 ≤ z.re + Real.sqrt 3 * |z.im| := by nlinarith
      nlinarith [mul_le_mul h1 h1 hpos hm, mul_nonneg hb (sub_nonneg.2 hc)]
  · have hr : z.re < 0 := by nlinarith
    nlinarith [mul_le_mul h0 h0 (by linarith) hm, mul_le_mul hc.le hc.le hb (by nlinarith)]

theorem size_pos {z : ℂ} (hz : z ≠ 0) : 0 < size z :=
  (norm_pos_iff.2 hz).trans_le (norm_le_size z)

/-- The radial map carrying discs to triangles of the same size. -/
def toTriangle (z : ℂ) : ℂ := (‖z‖ / size z) • z

theorem continuous_toTriangle : Continuous toTriangle := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine ContinuousAt.congr (f := toTriangle) ?_ (Filter.EventuallyEq.refl _ _)
    show Filter.Tendsto toTriangle (nhds 0) (nhds (toTriangle 0))
    rw [show toTriangle 0 = 0 by simp [toTriangle]]
    refine squeeze_zero_norm (fun w => ?_) (tendsto_norm_zero)
    rw [toTriangle, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (norm_le_size w)))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (norm_le_size w) ((norm_nonneg _).trans (norm_le_size w)))
  · exact (continuous_norm.continuousAt.div continuous_size.continuousAt
      (size_pos hz).ne').smul continuousAt_id

theorem size_toTriangle (z : ℂ) : size (toTriangle z) = ‖z‖ := by
  rw [toTriangle, size_smul (div_nonneg (norm_nonneg _) ((norm_nonneg _).trans (norm_le_size z)))]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact div_mul_cancel₀ _ (size_pos hz).ne'

theorem toTriangle_injective : Function.Injective toTriangle := fun z w h => by
  have hn : ‖z‖ = ‖w‖ := by rw [← size_toTriangle z, ← size_toTriangle w, h]
  rcases eq_or_ne z 0 with rfl | hz
  · exact (norm_eq_zero.1 (by simpa using hn.symm)).symm
  have hw : w ≠ 0 := norm_pos_iff.1 (hn ▸ norm_pos_iff.2 hz)
  have hzn := norm_pos_iff.2 hz
  have h2 : (size z)⁻¹ • z = (size w)⁻¹ • w := by
    refine smul_right_injective ℂ hzn.ne' ?_
    show ‖z‖ • (size z)⁻¹ • z = ‖z‖ • (size w)⁻¹ • w
    rw [smul_smul, smul_smul, ← div_eq_mul_inv, ← div_eq_mul_inv]
    conv_rhs => rw [hn]
    exact h
  have h3 : (size z)⁻¹ * ‖z‖ = (size w)⁻¹ * ‖z‖ := by
    have := congrArg norm h2
    simpa [norm_smul, abs_of_pos (size_pos hz), abs_of_pos (size_pos hw), ← hn] using this
  rw [mul_right_cancel₀ hzn.ne' h3] at h2
  exact smul_right_injective ℂ (inv_ne_zero (size_pos hw).ne') h2

/-- The weights of the corners with sum `ρ`. -/
def weight (ρ : ℝ) (z : ℂ) (j : Fin 3) : ℝ := (ρ + 2 * height (toTriangle z) j) / 3

theorem continuous_weight (j : Fin 3) : Continuous fun p : ℝ × ℂ => weight p.1 p.2 j :=
  (continuous_fst.add (continuous_const.mul ((continuous_height j).comp
    (continuous_toTriangle.comp continuous_snd)))).div_const 3

theorem sum_weight (ρ : ℝ) (z : ℂ) : ∑ j, weight ρ z j = ρ := by
  simp [Fin.sum_univ_three, weight, height]
  ring

/-- All weights are non-negative exactly on the disc. -/
theorem weight_nonneg_iff {ρ : ℝ} {z : ℂ} : (∀ j, 0 ≤ weight ρ z j) ↔ ‖z‖ ≤ ρ := by
  rw [← size_toTriangle z, size, max_le_iff, max_le_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_one]
  simp only [weight, le_div_iff₀ (show (0 : ℝ) < 3 by norm_num), zero_mul]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    exact ⟨fun h => by linarith!, fun h => by linarith!⟩

/-- A weight vanishes exactly on the circle. -/
theorem exists_weight_eq_zero_iff {ρ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    (∃ j, weight ρ z j = 0) ↔ ‖z‖ = ρ := by
  have hw := weight_nonneg_iff.2 hz
  constructor
  · rintro ⟨j, hj⟩
    refine le_antisymm hz ?_
    rw [← size_toTriangle z]
    have hj' : ρ = -2 * height (toTriangle z) j := by
      rw [weight, div_eq_zero_iff] at hj
      linarith [hj.resolve_right three_ne_zero]
    fin_cases j
    · exact hj'.le.trans (le_max_left _ _)
    · exact hj'.le.trans (le_max_of_le_right (le_max_left _ _))
    · exact hj'.le.trans (le_max_of_le_right (le_max_right _ _))
  · intro h
    have hs := size_toTriangle z
    rw [h, size] at hs
    have hex : ∃ j, -2 * height (toTriangle z) j = ρ := by
      rcases max_choice (-2 * height (toTriangle z) 0)
        (max (-2 * height (toTriangle z) 1) (-2 * height (toTriangle z) 2)) with h0 | h0
      · exact ⟨0, h0.symm.trans hs⟩
      · rcases max_choice (-2 * height (toTriangle z) 1) (-2 * height (toTriangle z) 2) with
          h1 | h1
        · exact ⟨1, (h0.trans h1).symm.trans hs⟩
        · exact ⟨2, (h0.trans h1).symm.trans hs⟩
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, by rw [weight, ← hj]; ring⟩

/-- The weights determine the point. -/
theorem weight_injective {ρ ρ' : ℝ} {z w : ℂ} (h : ∀ j, weight ρ z j = weight ρ' w j) :
    ρ = ρ' ∧ z = w := by
  have hρ : ρ = ρ' := by
    rw [← sum_weight ρ z, ← sum_weight ρ' w, Finset.sum_congr rfl fun j _ => h j]
  subst hρ
  have hh : ∀ j, height (toTriangle z) j = height (toTriangle w) j := fun j => by
    have := h j
    simp only [weight] at this
    linarith
  refine ⟨rfl, toTriangle_injective (Complex.ext (by simpa [height] using hh 0) ?_)⟩
  have h1 := hh 1
  have h0 := hh 0
  simp only [height, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact mul_left_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 3)) (by linarith)

/-- Every triple of non-negative weights comes from a point of the disc. -/
theorem exists_weight_eq {q : Fin 3 → ℝ} (hq : ∀ j, 0 ≤ q j) :
    ∃ z : ℂ, ‖z‖ ≤ ∑ j, q j ∧ ∀ j, weight (∑ i, q i) z j = q j := by
  set ρ := ∑ j, q j with hρ
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  let y : ℂ := ⟨(3 * q 0 - ρ) / 2, 3 * (q 1 - q 2) / (2 * Real.sqrt 3)⟩
  obtain ⟨z, hz⟩ : ∃ z, toTriangle z = y := by
    rcases eq_or_ne y 0 with h | h
    · exact ⟨0, by simp [toTriangle, h]⟩
    · refine ⟨(size y / ‖y‖) • y, ?_⟩
      have hn := norm_pos_iff.2 h
      have hp := size_pos h
      rw [toTriangle, norm_smul, Real.norm_of_nonneg (div_nonneg hp.le hn.le),
        size_smul (div_nonneg hp.le hn.le), smul_smul, div_mul_cancel₀ _ hn.ne']
      refine (congrArg (· • y) ?_).trans (one_smul ℝ y)
      field_simp
  have hw : ∀ j, weight ρ z j = q j := fun j => by
    rw [weight, hz]
    have hd : Real.sqrt 3 * (3 * (q 1 - q 2) / (2 * Real.sqrt 3)) = 3 * (q 1 - q 2) / 2 := by
      field_simp
    have h3 : ρ = q 0 + q 1 + q 2 := by rw [hρ, Fin.sum_univ_three]
    fin_cases j <;> simp [height, y, hd] <;> linarith
  exact ⟨z, weight_nonneg_iff.1 fun j => by rw [hw]; exact hq j, hw⟩

/-- Conjugation exchanges the last two corners. -/
theorem weight_conj (ρ : ℝ) (z : ℂ) (j : Fin 3) :
    weight ρ (conj z) j = weight ρ z (Equiv.swap 1 2 j) := by
  have hh : ∀ w j, height (conj w) j = height w (Equiv.swap 1 2 j) := fun w j => by
    fin_cases j <;> simp [height, Equiv.swap_apply_def]
    all_goals ring
  have hsz : ∀ w, size (conj w) = size w := fun w => by
    simp only [size, hh]
    rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, Equiv.swap_apply_left,
      Equiv.swap_apply_right, max_comm (-2 * height w 2)]
  have ht : toTriangle (conj z) = conj (toTriangle z) := by
    simp [toTriangle, hsz]
  rw [weight, weight, ht, hh]

end LowDimensionalTopology.TriangleDisc

end
