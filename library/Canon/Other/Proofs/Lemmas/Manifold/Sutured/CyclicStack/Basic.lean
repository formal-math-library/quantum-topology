import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.SheetTurn

/-!
# Sheets given by maps to the circle

A closed sheet is the level one of a map to the circle with one as regular value. Turned by a real
function the map stays in its class. Near the sheet the turn of the value is a function between
minus and plus one quarter, off it the turn is between zero and one; the slab off a sheet is taut
when no surface that separates its two edges has larger Euler characteristic than the sheet.

## Main definitions

* `Canon.Sutured.IsCircleSheet`, `Canon.Sutured.turn`, `Canon.Sutured.HasLift`,
  `Canon.Sutured.Crosses`
* `Canon.Sutured.signedTurn`, `Canon.Sutured.turnWidth`
* `Canon.Sutured.IsTautSlab`

## Main results

* `Canon.Sutured.exp_signedTurn`
* `Canon.Sutured.turnWidth_le_normSq_sub_one_iff`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A smooth map to the unit circle with one as regular value. -/
structure IsCircleSheet (f : M → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f
  norm_eq_one : ∀ x, ‖f x‖ = 1
  regular : ∀ x, f x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x ≠ 0

/-- The conjugate of a sheet is a sheet. -/
theorem IsCircleSheet.conj {f : M → ℂ} (hf : IsCircleSheet f) :
    IsCircleSheet fun x => (starRingEnd ℂ) (f x) where
  contMDiff := Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.comp hf.contMDiff
  norm_eq_one x := by rw [Complex.norm_conj, hf.norm_eq_one]
  regular x hx := by
    have hx' : f x = 1 := by simpa using congrArg (starRingEnd ℂ) hx
    rw [show (fun y => ((starRingEnd ℂ) (f y)).im) = -fun y => (f y).im from
      funext fun y => Complex.conj_im _, mfderiv_neg]
    exact fun h => hf.regular x hx' (neg_eq_zero.1 h)

/-- The map turned by a real function, counted in turns. -/
def turn (φ : M → ℂ) (u : M → ℝ) : M → ℂ := fun x => φ x * (Circle.exp (2 * π * u x) : ℂ)

/-- The map to the circle has a continuous angle. -/
def HasLift (f : M → ℂ) : Prop := ∃ v : C(M, ℝ), ∀ x, (Circle.exp (v x) : ℂ) = f x

/-- The sheets of two maps to the circle cross each other transversally. -/
def Crosses (φ f : M → ℂ) : Prop :=
  ∀ x, φ x = 1 → f x = 1 →
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (f y).im)) x)

/-- The turn of a number of positive real part, between minus and plus one quarter. -/
def signedTurn (z : ℂ) : ℝ := arctan (z.im / z.re) / (2 * π)

/-- The squared distance from one to a point of the circle turned by `η`. -/
def turnWidth (η : ℝ) : ℝ := 2 - 2 * cos (2 * π * η)

/-- The slab between the two copies of a sheet is taut: for all small widths spheres in it bound
balls and no surface without sphere components that separates the two edges has larger Euler
characteristic than the sheet. It is written without `Piece`, as the edge is not connected. -/
def IsTautSlab (φ : M → ℂ) : Prop :=
  ∃ ε > 0, ∀ δ ∈ Ioc (0 : ℝ) ε,
    Chartwise.IsCompactSide (fun x => Complex.normSq (φ x - 1) - δ) ∧
    Chartwise.SpheresBoundBalls {x | δ < Complex.normSq (φ x - 1)} ∧
    ∀ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      (∀ x, δ ≤ Complex.normSq (φ x - 1) → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) →
      (∀ x, Complex.normSq (φ x - 1) = δ → (g x ≠ 0 ∧ (0 < g x ↔ (φ x).im < 0))) →
      SphereFree ({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) →
      eulerCharacteristic ↥({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) ≤
        eulerCharacteristic ↥{x | φ x = 1}

theorem signedTurn_mem_Ioo (z : ℂ) : signedTurn z ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  have h := arctan_mem_Ioo (z.im / z.re)
  have hp : (0 : ℝ) < 2 * π := two_pi_pos
  rw [signedTurn]
  constructor
  · rw [lt_div_iff₀ hp]
    linarith [h.1]
  · rw [div_lt_iff₀ hp]
    linarith [h.2]

theorem contDiffAt_signedTurn {z : ℂ} (hz : z.re ≠ 0) : ContDiffAt ℝ ∞ signedTurn z :=
  (contDiff_arctan.contDiffAt.comp z
    (Complex.imCLM.contDiff.contDiffAt.div Complex.reCLM.contDiff.contDiffAt hz)).div_const _

theorem signedTurn_one : signedTurn 1 = 0 := by simp [signedTurn]

theorem exp_signedTurn {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) :
    (Circle.exp (2 * π * signedTurn z) : ℂ) = z := by
  have harg : Complex.arg z = arctan (z.im / z.re) := by
    rw [← Complex.tan_arg, arctan_tan]
    · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))).1
    · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))).2
  rw [signedTurn, mul_div_cancel₀ _ two_pi_pos.ne', Circle.coe_exp, ← harg]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- A turn is found from the value of the exponential up to an integer. -/
theorem exp_two_pi_eq_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ n : ℤ, s = t + n := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ two_pi_pos.ne' (by linear_combination h)

/-- On the right half of the circle the turn between zero and one is the signed turn, plus one
below the axis. -/
theorem sheetTurn_eq_signedTurn {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (hre : 0 < z.re) :
    sheetTurn z = signedTurn z + if z.im < 0 then 1 else 0 := by
  obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1
    (Subtype.ext ((exp_sheetTurn hz h1).trans (exp_signedTurn hz hre).symm))
  have ha := sheetTurn_mem_Ioo z
  have hs := signedTurn_mem_Ioo z
  have h2 : (-1 : ℝ) < n ∧ (n : ℝ) < 2 := ⟨by linarith [ha.1, hs.2], by linarith [ha.2, hs.1]⟩
  have hn01 : n = 0 ∨ n = 1 := by
    have : (-1 : ℤ) < n := by exact_mod_cast h2.1
    have : n < (2 : ℤ) := by exact_mod_cast h2.2
    omega
  have hsign : signedTurn z < 0 ↔ z.im < 0 := by
    rw [signedTurn, div_lt_iff₀ two_pi_pos, zero_mul, arctan_lt_zero, div_lt_iff₀ hre, zero_mul]
  split_ifs with him
  · rcases hn01 with rfl | rfl
    · linarith [ha.1, hsign.2 him, show ((0 : ℤ) : ℝ) = 0 from Int.cast_zero]
    · rw [hn, Int.cast_one]
  · rcases hn01 with rfl | rfl
    · rw [hn, Int.cast_zero]
    · linarith [ha.2, not_lt.1 (mt hsign.1 him), show ((1 : ℤ) : ℝ) = 1 from Int.cast_one]

theorem normSq_sub_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (z - 1) = 2 - 2 * z.re := by
  have h := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz, one_pow] at h
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination -h

theorem turnWidth_pos {η : ℝ} (h0 : 0 < η) (h1 : η < 1) : 0 < turnWidth η := by
  have h : cos (2 * π * η) < 1 := lt_of_le_of_ne (cos_le_one _) fun h => by
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h
    have hk' : (k : ℝ) = η := mul_right_cancel₀ two_pi_pos.ne' (by linarith)
    have h2 : (0 : ℤ) < k ∧ k < 1 :=
      ⟨by exact_mod_cast hk'.symm ▸ h0, by exact_mod_cast hk'.symm ▸ h1⟩
    omega
  rw [turnWidth]
  linarith

theorem tendsto_turnWidth : Filter.Tendsto turnWidth (nhds 0) (nhds 0) := by
  have h : Continuous turnWidth := continuous_const.sub (continuous_const.mul
    (continuous_cos.comp (continuous_const.mul continuous_id)))
  simpa [turnWidth] using h.tendsto 0

/-- The slab of width `turnWidth η` is where the turn is between `η` and `1 - η`. -/
theorem turnWidth_le_normSq_sub_one_iff {z : ℂ} (hz : ‖z‖ = 1) {η : ℝ} (h0 : 0 < η)
    (h1 : η < 1 / 2) :
    turnWidth η ≤ Complex.normSq (z - 1) ↔ z ≠ 1 ∧ sheetTurn z ∈ Icc η (1 - η) := by
  by_cases hz1 : z = 1
  · subst hz1
    simpa using turnWidth_pos h0 (by linarith)
  have hre : z.re = cos (2 * π * sheetTurn z) := by
    conv_lhs => rw [← exp_sheetTurn hz hz1]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have ha := sheetTurn_mem_Ioo z
  set a := sheetTurn z
  rw [normSq_sub_one hz, hre, turnWidth]
  simp only [ne_eq, hz1, not_false_eq_true, true_and, mem_Icc]
  have hη : 2 * π * η ∈ Icc (0 : ℝ) π := ⟨by positivity, by nlinarith [pi_pos]⟩
  rcases le_total a (1 / 2) with h | h
  · have hmem : 2 * π * a ∈ Icc (0 : ℝ) π :=
      ⟨mul_nonneg two_pi_pos.le ha.1.le, by nlinarith [pi_pos]⟩
    refine ⟨fun hc => ⟨?_, by linarith⟩, fun hc => ?_⟩
    · exact le_of_mul_le_mul_left
        ((strictAntiOn_cos.le_iff_ge hmem hη).1 (by linarith)) two_pi_pos
    · linarith [(strictAntiOn_cos.le_iff_ge hmem hη).2
        (mul_le_mul_of_nonneg_left hc.1 two_pi_pos.le)]
  · have hmem : 2 * π * (1 - a) ∈ Icc (0 : ℝ) π :=
      ⟨mul_nonneg two_pi_pos.le (by linarith [ha.2]), by nlinarith [pi_pos]⟩
    have hcos : cos (2 * π * a) = cos (2 * π * (1 - a)) := by
      rw [show 2 * π * (1 - a) = 2 * π - 2 * π * a by ring, cos_two_pi_sub]
    rw [hcos]
    refine ⟨fun hc => ⟨by linarith, ?_⟩, fun hc => ?_⟩
    · linarith [le_of_mul_le_mul_left
        ((strictAntiOn_cos.le_iff_ge hmem hη).1 (by linarith)) two_pi_pos]
    · linarith [(strictAntiOn_cos.le_iff_ge hmem hη).2
        (mul_le_mul_of_nonneg_left (show η ≤ 1 - a by linarith [hc.2]) two_pi_pos.le)]

end Canon.Sutured

end
