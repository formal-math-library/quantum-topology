import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Radius and angle about the centre of a traced braid

The loops round the centre are the level sets of a radius: a point is given by radius, depth and
angle. The sector of the braid is the range of angles near `π`, where the loops are vertical.

## Main results

* `Canon.SlabTangle.sectorPoint_inj`: radius and angle up to turns are determined by the point.
* `Canon.SlabTangle.tracedChart_eq_sectorPoint`: the chart of the sector in radius and angle.
-/

noncomputable section

open scoped ContDiff
open Set
open Real (smoothTransition cos sin arctan)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {p : ℕ} {θ : ℝ}

/-- The point of radius `r` and depth `y` at the angle `θ`. -/
def sectorPoint (p : ℕ) (r y θ : ℝ) : V :=
  !₂[(p : ℝ) + 1 / 2 + r * loopShape θ * cos θ, y, 1 / 2 + r * loopShape θ * sin θ]

theorem loopPoint_eq_sectorPoint (p : ℕ) (r θ : ℝ) : loopPoint p r θ = sectorPoint p r 0 θ :=
  rfl

theorem loopShape_of_le (h : 9 / 10 ≤ -cos θ) : loopShape θ = (-cos θ)⁻¹ :=
  shapeFactor_of_ge h

private theorem loopShape_of_ge (h : -cos θ ≤ 3 / 5) : loopShape θ = 1 := shapeFactor_of_le h

theorem one_le_loopShape (θ : ℝ) : 1 ≤ loopShape θ :=
  (shapeFactor_mem (by linarith [Real.neg_one_le_cos θ])).1

theorem loopShape_pos (θ : ℝ) : 0 < loopShape θ := one_pos.trans_le (one_le_loopShape θ)

private theorem loopShape_le (h : 0 < -cos θ) : loopShape θ ≤ (-cos θ)⁻¹ := by
  have h1 : 1 ≤ (-cos θ)⁻¹ := (one_le_inv₀ h).2 (by linarith [Real.neg_one_le_cos θ])
  rw [loopShape, shapeFactor]
  nlinarith [smoothTransition.le_one ((-cos θ - 3 / 5) / (3 / 10))]

theorem neg_one_le_loopShape_mul_cos (θ : ℝ) : -1 ≤ loopShape θ * cos θ := by
  rcases le_or_gt (-cos θ) (3 / 5) with h | h
  · rw [loopShape_of_ge h]
    linarith
  · have hc : 0 < -cos θ := by linarith
    have := mul_le_mul_of_nonneg_right (loopShape_le hc) hc.le
    rw [inv_mul_cancel₀ hc.ne'] at this
    linarith

theorem loopShape_mul_cos_le (θ : ℝ) : loopShape θ * cos θ ≤ 1 := by
  rcases le_or_gt (-cos θ) (3 / 5) with h | h
  · rw [loopShape_of_ge h]
    linarith [Real.cos_le_one θ]
  · nlinarith [loopShape_pos θ]

theorem abs_loopShape_mul_sin_le (θ : ℝ) : |loopShape θ * sin θ| ≤ 4 / 3 := by
  rw [abs_mul, abs_of_pos (loopShape_pos θ)]
  rcases le_or_gt (-cos θ) (3 / 5) with h | h
  · rw [loopShape_of_ge h]
    linarith [Real.abs_sin_le_one θ]
  · have hs : |sin θ| ≤ 4 / 5 := abs_le_of_sq_le_sq
      (by nlinarith [Real.sin_sq_add_cos_sq θ]) (by norm_num)
    have h2 : (-cos θ)⁻¹ ≤ 5 / 3 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    calc loopShape θ * |sin θ| ≤ 5 / 3 * (4 / 5) :=
          mul_le_mul ((loopShape_le (by linarith)).trans h2) hs (abs_nonneg _) (by norm_num)
      _ = 4 / 3 := by norm_num

theorem contDiff_loopShape : ContDiff ℝ ∞ loopShape :=
  contDiff_shapeFactor.comp Real.contDiff_cos.neg

theorem sectorPoint_inj {r r' y y' θ' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h₀ : sectorPoint p r y θ 0 = sectorPoint p r' y' θ' 0)
    (h₂ : sectorPoint p r y θ 2 = sectorPoint p r' y' θ' 2) :
    r = r' ∧ ∃ k : ℤ, θ' = θ + k * (2 * Real.pi) := by
  simp [sectorPoint] at h₀ h₂
  have ha : 0 < r * loopShape θ := mul_pos hr (loopShape_pos θ)
  have hb : 0 < r' * loopShape θ' := mul_pos hr' (loopShape_pos θ')
  have hsq : (r * loopShape θ) ^ 2 = (r' * loopShape θ') ^ 2 := by
    calc (r * loopShape θ) ^ 2
        = (r * loopShape θ * cos θ) ^ 2 + (r * loopShape θ * sin θ) ^ 2 := by
          rw [mul_pow _ (cos θ), mul_pow _ (sin θ), ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      _ = (r' * loopShape θ' * cos θ') ^ 2 + (r' * loopShape θ' * sin θ') ^ 2 := by rw [h₀, h₂]
      _ = (r' * loopShape θ') ^ 2 := by
          rw [mul_pow _ (cos θ'), mul_pow _ (sin θ'), ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hab : r * loopShape θ = r' * loopShape θ' := by
    nlinarith [sq_nonneg (r * loopShape θ - r' * loopShape θ')]
  rw [← hab] at h₀ h₂
  have hcos := mul_left_cancel₀ ha.ne' h₀
  have hsin := mul_left_cancel₀ ha.ne' h₂
  have hS : loopShape θ = loopShape θ' := by rw [loopShape, loopShape, hcos]
  refine ⟨by rw [hS] at hab; exact mul_right_cancel₀ (loopShape_pos θ').ne' hab, ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hcos.symm hsin.symm)
  exact ⟨k, by linarith⟩

theorem sectorPoint_add_turns (p : ℕ) (r y θ : ℝ) (k : ℤ) :
    sectorPoint p r y (θ + k * (2 * Real.pi)) = sectorPoint p r y θ := by
  simp [sectorPoint, loopShape, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The angle of the height `z` of the sector. -/
def sectorAngle (p : ℕ) (z : ℝ) : ℝ :=
  Real.pi - arctan ((z - 1 / 2) / (6 * ((p : ℝ) + 1)))

theorem sectorAngle_strictAnti (p : ℕ) : StrictAnti (sectorAngle p) := fun a b h => by
  have : (a - 1 / 2) / (6 * ((p : ℝ) + 1)) < (b - 1 / 2) / (6 * ((p : ℝ) + 1)) := by
    gcongr
  have h' := Real.arctan_strictMono this
  simp only [sectorAngle]
  linarith

/-- Near the negative first axis the point of radius `r` lies on a vertical line. -/
theorem sectorPoint_vertical {m : ℝ} (hm : |m| ≤ 2 / 5) (p : ℕ) (r y : ℝ) :
    sectorPoint p r y (Real.pi - arctan m) = !₂[(p : ℝ) + 1 / 2 - r, y, 1 / 2 + r * m] := by
  have hs : Real.sqrt (1 + m ^ 2) ≤ 10 / 9 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_abs m, abs_nonneg m]⟩
  have hq : 0 < Real.sqrt (1 + m ^ 2) := by positivity
  have hc : -cos (Real.pi - arctan m) = 1 / Real.sqrt (1 + m ^ 2) := by
    rw [Real.cos_pi_sub, neg_neg, Real.cos_arctan]
  have h9 : 9 / 10 ≤ -cos (Real.pi - arctan m) := by
    rw [hc, le_div_iff₀ hq]
    linarith
  ext i
  fin_cases i <;>
    simp [sectorPoint, loopShape_of_le h9, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arctan,
      Real.sin_arctan] <;> field_simp <;> ring

/-- The chart of the sector in radius and angle. -/
theorem tracedChart_eq_sectorPoint {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (p : ℕ) (x y : ℝ) :
    tracedChart p !₂[x, y, z] = sectorPoint p (tracedRadius p x) y (sectorAngle p z) := by
  rw [sectorAngle, sectorPoint_vertical]
  · ext i
    fin_cases i <;> simp [tracedChart]
  · have hd : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> linarith [hz.1, hz.2, (Nat.cast_nonneg p : (0 : ℝ) ≤ _)]

theorem tracedChart_apply {x : V} (hz : x 2 ∈ Icc (0 : ℝ) 1) (p : ℕ) :
    tracedChart p x = sectorPoint p (tracedRadius p (x 0)) (x 1) (sectorAngle p (x 2)) := by
  rw [← tracedChart_eq_sectorPoint hz]
  congr 1
  ext i
  fin_cases i <;> rfl

end Canon.SlabTangle

end
