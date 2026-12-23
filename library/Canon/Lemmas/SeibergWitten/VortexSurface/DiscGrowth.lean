/-
Measures that grow like the areas of discs.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Measures that grow like the areas of discs

Let `r` be a function and `X` a vector field with `X r = r` whose divergence for a measure is two up
to a multiple of `r`. Then the measure of the set where `r` is small grows like the area of a disc.

## Main results

* `SeibergWitten.VortexSurface.IsDiscMeasure.exists_integral_exp_le`: integrals of exponentials.
* `SeibergWitten.VortexSurface.IsDiscMeasure.exists_measureReal_le`: large and small discs.
-/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {X : Type*} [MeasurableSpace X] {r δ : X → ℝ} {C b : ℝ}

/-- The measure `ν` has the divergence theorem for products of functions of `r ^ 2` with a vector
field `X` of divergence `δ` with `X r = r`. -/
def IsDiscMeasure (r δ : X → ℝ) (b : ℝ) (ν : Measure X) : Prop :=
  ∀ h : ℝ → ℝ, (∀ s, 0 ≤ s → ContDiffAt ℝ 1 h s) → (∀ s, b ≤ s → h s = 0) →
    Integrable (fun x => 2 * r x ^ 2 * deriv h (r x ^ 2) + δ x * h (r x ^ 2)) ν ∧
      ∫ x, (2 * r x ^ 2 * deriv h (r x ^ 2) + δ x * h (r x ^ 2)) ∂ν = 0

/-- The derivative of the smooth step is bounded. -/
private theorem exists_deriv_step_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ deriv smoothTransition x ∧ deriv smoothTransition x ≤ K ∧
      (x ≤ 0 ∨ 1 ≤ x → deriv smoothTransition x = 0) := by
  have h0 (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) : deriv smoothTransition x = 0 := by
    rcases hx with h | h
    · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [smoothTransition.zero_of_nonpos h]
      exact smoothTransition.nonneg y
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [smoothTransition.one_of_one_le h]
      exact smoothTransition.le_one y
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨K, hK0, fun x => ⟨smoothTransition.monotone.deriv_nonneg, ?_, h0 x⟩⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (le_abs_self _).trans (hK x hx)
  · refine (h0 x ?_).trans_le hK0
    rcases not_and_or.1 hx with h | h
    · exact .inl (not_le.1 h).le
    · exact .inr (not_le.1 h).le

private theorem hasDerivAt_step (x : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition x) x :=
  ((smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero x).hasDerivAt

/-- The growth of the outer factor. -/
private theorem neg_div_le_add {q ρ C w δ : ℝ} (hC : 0 ≤ C) (hw : 0 < w)
    (hwq : w ≤ q + ρ⁻¹) (hδ : |δ - 2| ≤ C * q) : -(C / ρ) ≤ C * (q ^ 2 / w) + (δ - 2) := by
  have h1 : q - 1 / ρ ≤ q ^ 2 / w := by
    rw [le_div_iff₀ hw]
    rcases le_or_gt (q - 1 / ρ) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hw.le).trans (sq_nonneg q)
    · refine (mul_le_mul_of_nonneg_left hwq h.le).trans ?_
      rw [← one_div]
      nlinarith [sq_nonneg (1 / ρ)]
  have h2 := (abs_le.1 hδ).1
  have h3 := mul_le_mul_of_nonneg_left h1 hC
  have h4 : C * (q - 1 / ρ) = C * q - C / ρ := by ring
  linarith

private theorem sq_sub_le_mul_sq {q ρ b k U : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hk : 0 ≤ k)
    (hU0 : 0 < U) (hU1 : U ≤ 1) (hkq : q ^ 2 ≤ b / 2 → k = 1) (hqU : q ^ 2 * U ≤ 1 / ρ ^ 2) :
    U ^ 2 - 2 / b / ρ ^ 2 ≤ k * U ^ 2 := by
  by_cases h : q ^ 2 ≤ b / 2
  · rw [hkq h, one_mul]
    have : 0 ≤ 2 / b / ρ ^ 2 := by positivity
    linarith
  · have h3 : b / 2 * U ≤ 1 / ρ ^ 2 :=
      (mul_le_mul_of_nonneg_right (not_le.1 h).le hU0.le).trans hqU
    have h4 : U ≤ 2 / b / ρ ^ 2 := by
      have h5 : 2 / b / ρ ^ 2 = 2 / b * (1 / ρ ^ 2) := by ring
      rw [h5]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
      field_simp
    have h6 : U ^ 2 ≤ U := by nlinarith
    have : 0 ≤ k * U ^ 2 := by positivity
    linarith

private theorem mul_sq_sub_le {ρ C k E E₀ U x : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) (hE : 1 ≤ E)
    (hE0 : E ≤ E₀) (hU0 : 0 < U) (hx : -(C / ρ) ≤ x) :
    k * U ^ 2 - E₀ * C ^ 2 / 4 / ρ ^ 2 ≤ E * k * U * (2 * U + x) := by
  have hEk : 0 ≤ E * k := mul_nonneg (zero_le_one.trans hE) hk
  have h1 : E * k * U * (2 * U - C / ρ) ≤ E * k * U * (2 * U + x) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hEk hU0.le)
  have h2 : E * k * U * (2 * U - C / ρ) = E * k * (U - C / ρ / 2) ^ 2 + E * k * U ^ 2 -
      E * k * (C / ρ / 2) ^ 2 := by ring
  have h3 : 0 ≤ E * k * (U - C / ρ / 2) ^ 2 := mul_nonneg hEk (sq_nonneg _)
  have h4 : 1 * (k * U ^ 2) ≤ E * (k * U ^ 2) :=
    mul_le_mul_of_nonneg_right hE (mul_nonneg hk (sq_nonneg U))
  have h5 : E * k ≤ E₀ := by
    have := mul_le_mul_of_nonneg_left hk1 (zero_le_one.trans hE)
    linarith
  have h6 : E * k * (C / ρ / 2) ^ 2 ≤ E₀ * (C / ρ / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
  have h7 : E₀ * (C / ρ / 2) ^ 2 = E₀ * C ^ 2 / 4 / ρ ^ 2 := by ring
  linarith

private theorem inner_inequality {q ρ C b K E₀ E w k k' δ : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hK : 0 ≤ K) (hρ : 1 ≤ ρ) (hw : 0 < w) (hwq : w ≤ q + ρ⁻¹) (hE : 1 ≤ E) (hE0 : E ≤ E₀)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (hkq : q ^ 2 ≤ b / 2 → k = 1) (hk0 : 0 ≤ k') (hkK : k' ≤ K)
    (hδ : |δ - 2| ≤ C * q) :
    (1 + ρ ^ 2 * q ^ 2)⁻¹ ^ 2 - (2 / b + E₀ * C ^ 2 / 4 + 4 * E₀ * K / b) / ρ ^ 2 ≤
      2 * q ^ 2 * ((-ρ ^ 2 / (1 + ρ ^ 2 * q ^ 2) ^ 2 * E + (1 + ρ ^ 2 * q ^ 2)⁻¹ *
        (E * (C * (1 / (2 * w))))) * k + (1 + ρ ^ 2 * q ^ 2)⁻¹ * E * (k' * -(2 / b))) +
          δ * ((1 + ρ ^ 2 * q ^ 2)⁻¹ * E * k) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hu0 : 0 < 1 + ρ ^ 2 * q ^ 2 := by positivity
  have h0 : -ρ ^ 2 / (1 + ρ ^ 2 * q ^ 2) ^ 2 = -ρ ^ 2 * (1 + ρ ^ 2 * q ^ 2)⁻¹ ^ 2 := by
    rw [inv_pow, div_eq_mul_inv]
  rw [h0]
  obtain ⟨U, hU⟩ : ∃ U, U = (1 + ρ ^ 2 * q ^ 2)⁻¹ := ⟨_, rfl⟩
  have hU0 : 0 < U := hU ▸ inv_pos.2 hu0
  have hU1 : (1 + ρ ^ 2 * q ^ 2) * U = 1 := hU ▸ mul_inv_cancel₀ hu0.ne'
  rw [← hU]
  clear h0 hU
  have h9 : 0 ≤ ρ ^ 2 * q ^ 2 * U := by positivity
  have e3 : q ^ 2 * U ≤ 1 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have e4 := sq_sub_le_mul_sq hb hρ0 hk hU0 (by linarith) hkq e3
  have e5 := mul_sq_sub_le hk hk1 hE hE0 hU0 (neg_div_le_add hC hw hwq hδ)
  have e1 : 2 * q ^ 2 * ((-ρ ^ 2 * U ^ 2 * E + U *
        (E * (C * (1 / (2 * w))))) * k + U * E * (k' * -(2 / b))) + δ * (U * E * k) =
      E * k * U * (2 * U + (C * (q ^ 2 / w) + (δ - 2))) - 4 / b * E * k' * (q ^ 2 * U) := by
    have h1 : 1 / (2 * w) = w⁻¹ / 2 := by rw [one_div, mul_inv]; ring
    rw [h1, div_eq_mul_inv (q ^ 2)]
    linear_combination (-2 * E * k * U) * hU1
  rw [e1]
  have hE1 : 0 < E₀ := one_pos.trans_le (hE.trans hE0)
  have e6 : 4 / b * E * k' * (q ^ 2 * U) ≤ 4 * E₀ * K / b / ρ ^ 2 := by
    have h1 : 4 / b * E * k' ≤ 4 / b * E₀ * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE0 (by positivity)) hkK hk0 (by positivity)
    calc 4 / b * E * k' * (q ^ 2 * U) ≤ 4 / b * E₀ * K * (1 / ρ ^ 2) :=
          mul_le_mul h1 e3 (by positivity) (by positivity)
      _ = _ := by ring
  have e7 : (2 / b + E₀ * C ^ 2 / 4 + 4 * E₀ * K / b) / ρ ^ 2 =
      2 / b / ρ ^ 2 + E₀ * C ^ 2 / 4 / ρ ^ 2 + 4 * E₀ * K / b / ρ ^ 2 := by ring
  rw [e7]
  linarith

/-- A function that is large where `ρ q ≤ 1`. -/
private theorem exists_inner_function (hC : 0 ≤ C) (hb : 0 < b) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ →
    ∃ h : ℝ → ℝ, (∀ s, 0 ≤ s → ContDiffAt ℝ 1 h s) ∧ (∀ s, b ≤ s → h s = 0) ∧
      ∀ q, 0 ≤ q → ∀ δ, (q ^ 2 < b → |δ - 2| ≤ C * q) →
        (1 + ρ ^ 2 * q ^ 2)⁻¹ ^ 2 - K / ρ ^ 2 ≤ 2 * q ^ 2 * deriv h (q ^ 2) + δ * h (q ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_step_le
  set E₀ := exp (C * √(b + 1)) with hE₀
  refine ⟨2 / b + E₀ * C ^ 2 / 4 + 4 * E₀ * K / b, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hu (s : ℝ) (hs : 0 ≤ s) : 0 < 1 + ρ ^ 2 * s := by positivity
  have hw (s : ℝ) (hs : 0 ≤ s) : 0 < s + (ρ ^ 2)⁻¹ := by positivity
  set f : ℝ → ℝ := fun s =>
    (1 + ρ ^ 2 * s)⁻¹ * exp (C * √(s + (ρ ^ 2)⁻¹)) * smoothTransition (2 - 2 * s / b) with hf
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f
      ((-ρ ^ 2 / (1 + ρ ^ 2 * s) ^ 2 * exp (C * √(s + (ρ ^ 2)⁻¹)) + (1 + ρ ^ 2 * s)⁻¹ *
        (exp (C * √(s + (ρ ^ 2)⁻¹)) * (C * (1 / (2 * √(s + (ρ ^ 2)⁻¹)))))) *
          smoothTransition (2 - 2 * s / b) + (1 + ρ ^ 2 * s)⁻¹ * exp (C * √(s + (ρ ^ 2)⁻¹)) *
            (deriv smoothTransition (2 - 2 * s / b) * -(2 / b))) s := by
    have h1 : HasDerivAt (fun s => (1 + ρ ^ 2 * s)⁻¹) (-ρ ^ 2 / (1 + ρ ^ 2 * s) ^ 2) s := by
      simpa using (((hasDerivAt_id s).const_mul (ρ ^ 2)).const_add 1).fun_inv (hu s hs).ne'
    have h2 : HasDerivAt (fun s => exp (C * √(s + (ρ ^ 2)⁻¹)))
        (exp (C * √(s + (ρ ^ 2)⁻¹)) * (C * (1 / (2 * √(s + (ρ ^ 2)⁻¹))))) s :=
      ((((hasDerivAt_id s).add_const (ρ ^ 2)⁻¹).sqrt (hw s hs).ne').const_mul C).exp
    have h3 : HasDerivAt (fun s => smoothTransition (2 - 2 * s / b))
        (deriv smoothTransition (2 - 2 * s / b) * -(2 / b)) s := by
      have h4 : HasDerivAt (fun s => 2 - 2 * s / b) (-(2 / b)) s := by
        simpa using (((hasDerivAt_id s).const_mul 2).div_const b).const_sub 2
      exact (hasDerivAt_step _).comp s h4
    exact (h1.fun_mul h2).fun_mul h3
  refine ⟨f, fun s hs => ?_, fun s hs => ?_, fun q hq δ hδ => ?_⟩
  · have h1 : ContDiffAt ℝ 1 (fun s => 1 + ρ ^ 2 * s) s :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    have h2 : ContDiffAt ℝ 1 (fun s => s + (ρ ^ 2)⁻¹) s := contDiffAt_id.add contDiffAt_const
    have h3 : ContDiffAt ℝ 1 (fun s => 2 - 2 * s / b) s :=
      contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).div_const b)
    exact ((h1.inv (hu s hs).ne').mul (contDiffAt_const.mul (h2.sqrt (hw s hs).ne')).exp).mul
      ((smoothTransition.contDiff (n := (1 : ℕ∞))).contDiffAt.comp s h3)
  · have h1 : 2 - 2 * s / b ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hb]
      linarith
    simp only [hf, smoothTransition.zero_of_nonpos h1, mul_zero]
  · rw [(hd (q ^ 2) (sq_nonneg q)).deriv]
    simp only [hf]
    have hw0 := hw (q ^ 2) (sq_nonneg q)
    obtain ⟨hk2, hk3, hk4⟩ := hK (2 - 2 * q ^ 2 / b)
    rcases le_or_gt b (q ^ 2) with hqb | hqb
    · have h1 : 2 - 2 * q ^ 2 / b ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hb]
        linarith
      rw [smoothTransition.zero_of_nonpos h1, hk4 (.inl h1)]
      have h2 : (1 + ρ ^ 2 * q ^ 2)⁻¹ ^ 2 ≤ 2 / b / ρ ^ 2 := by
        rw [inv_pow, div_div, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
          one_le_div (by positivity)]
        have h3 : b * ρ ^ 2 ≤ ρ ^ 2 * q ^ 2 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hqb (by positivity)
        have h4 : 0 ≤ ρ ^ 2 * q ^ 2 := by positivity
        linarith [sq_nonneg (ρ ^ 2 * q ^ 2)]
      have h3 : (2 / b + E₀ * C ^ 2 / 4 + 4 * E₀ * K / b) / ρ ^ 2 =
          2 / b / ρ ^ 2 + (E₀ * C ^ 2 / 4 + 4 * E₀ * K / b) / ρ ^ 2 := by ring
      have h4 : 0 ≤ (E₀ * C ^ 2 / 4 + 4 * E₀ * K / b) / ρ ^ 2 := by positivity
      simp only [mul_zero, zero_mul, add_zero]
      linarith
    refine inner_inequality hC hb hK0 hρ (sqrt_pos.2 hw0) ?_ ?_ ?_ (smoothTransition.nonneg _)
      (smoothTransition.le_one _) (fun h => smoothTransition.one_of_one_le ?_) hk2 hk3 (hδ hqb)
    · rw [sqrt_le_left (by positivity), ← inv_pow]
      nlinarith [mul_nonneg hq (inv_pos.2 hρ0).le]
    · exact one_le_exp (by positivity)
    · refine exp_le_exp.2 (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add hqb.le ?_)) hC)
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hρ)
    · rw [le_sub_comm, div_le_iff₀ hb]
      linarith

private theorem outer_identity {q ρ C a b E B k B' k' δ : ℝ} (hq : 0 < q) :
    2 * q ^ 2 * ((E * -(C * (1 / (2 * q))) * (B * (b - q ^ 2) * k) + E *
      ((B' * (4 * ρ ^ 2 / 3) * (b - q ^ 2) + B * -1) * k + B * (b - q ^ 2) *
        (k' * (-1 / (b - a))))) * (q ^ 2)⁻¹ +
          E * (B * (b - q ^ 2) * k) * -((q ^ 2) ^ 2)⁻¹) +
            δ * (E * (B * (b - q ^ 2) * k) * (q ^ 2)⁻¹) =
      2 * E * (B' * (4 * ρ ^ 2 / 3) * ((b - q ^ 2) * k)) - 2 * E * (B * k) -
        2 * E * (B * ((b - q ^ 2) * (k' * (1 / (b - a))))) -
          E * B * ((b - q ^ 2) * k) * (q ^ 2)⁻¹ * (C * q - (δ - 2)) := by
  have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have h2 : 1 / (2 * q) = q⁻¹ / 2 := by rw [one_div, mul_inv]; ring
  have h3 : (-1) / (b - a) = -(1 / (b - a)) := neg_div _ _
  rw [h2, h3]
  simp only [← inv_pow]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q⁻¹ := ⟨_, rfl⟩
  rw [← hQ] at h1 ⊢
  linear_combination (-E * C * B * (b - q ^ 2) * k * Q ^ 2 * q + 2 * E *
    ((B' * (4 * ρ ^ 2 / 3) * (b - q ^ 2) + B * -1) * k + B * (b - q ^ 2) * (k' * -(1 / (b - a)))) *
      (q * Q + 1) - 2 * E * B * (b - q ^ 2) * k * Q ^ 2 * (q * Q + 1)) * h1

/-- A function that is decreasing except where `ρ q ≤ 1`. -/
private theorem exists_outer_function (hC : 0 ≤ C) {a : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ ρ, 0 < ρ →
    ∃ h : ℝ → ℝ, (∀ s, 0 ≤ s → ContDiffAt ℝ 1 h s) ∧ (∀ s, b ≤ s → h s = 0) ∧
      ∀ q, 0 ≤ q → ∀ δ, (q ^ 2 < b → |δ - 2| ≤ C * q) →
        2 * q ^ 2 * deriv h (q ^ 2) + δ * h (q ^ 2) ≤
          (if ρ * q ≤ 1 then K * ρ ^ 2 else 0) - if ρ * q ≤ 1 ∨ a < q ^ 2 then 0 else c := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_step_le
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨8 / 3 * K * b, 2 * exp (-(C * √a)), by positivity, by positivity, fun ρ hρ => ?_⟩
  set f : ℝ → ℝ := fun s => exp (-(C * √s)) * (smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3) *
    (b - s) * smoothTransition ((b - s) / (b - a))) * s⁻¹ with hf
  have h0 (s : ℝ) (hs : b ≤ s) : f s = 0 := by
    have h1 : (b - s) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    simp only [hf, smoothTransition.zero_of_nonpos h1, mul_zero, zero_mul]
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f
      ((exp (-(C * √s)) * -(C * (1 / (2 * √s))) * (smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3) *
        (b - s) * smoothTransition ((b - s) / (b - a))) + exp (-(C * √s)) *
          ((deriv smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3) * (4 * ρ ^ 2 / 3) * (b - s) +
            smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3) * -1) *
              smoothTransition ((b - s) / (b - a)) +
              smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3) * (b - s) *
                (deriv smoothTransition ((b - s) / (b - a)) * (-1 / (b - a))))) * s⁻¹ +
        exp (-(C * √s)) * (smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3) * (b - s) *
          smoothTransition ((b - s) / (b - a))) * -(s ^ 2)⁻¹) s := by
    have h1 : HasDerivAt (fun s => exp (-(C * √s))) (exp (-(C * √s)) * -(C * (1 / (2 * √s)))) s :=
      ((((hasDerivAt_id s).sqrt hs.ne').const_mul C).fun_neg).exp
    have h2 : HasDerivAt (fun s => smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3))
        (deriv smoothTransition ((4 * (ρ ^ 2 * s) - 1) / 3) * (4 * ρ ^ 2 / 3)) s := by
      have h3 : HasDerivAt (fun s => (4 * (ρ ^ 2 * s) - 1) / 3) (4 * ρ ^ 2 / 3) s := by
        simpa using ((((hasDerivAt_id s).const_mul (ρ ^ 2)).const_mul 4).sub_const 1).div_const 3
      exact (hasDerivAt_step _).comp s h3
    have h4 : HasDerivAt (fun s => b - s) (-1) s := (hasDerivAt_id s).const_sub b
    have h5 : HasDerivAt (fun s => smoothTransition ((b - s) / (b - a)))
        (deriv smoothTransition ((b - s) / (b - a)) * (-1 / (b - a))) s :=
      (hasDerivAt_step _).comp s (h4.div_const _)
    exact (h1.fun_mul ((h2.fun_mul h4).fun_mul h5)).fun_mul (hasDerivAt_inv hs.ne')
  refine ⟨f, fun s hs => ?_, h0, fun q hq δ hδ => ?_⟩
  · rcases hs.eq_or_lt with rfl | hs
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), 4 * (ρ ^ 2 * s) < 1 :=
        (by fun_prop : Continuous fun s : ℝ => 4 * (ρ ^ 2 * s)).continuousAt.eventually_lt
          continuousAt_const (by simp)
      filter_upwards [h1] with s hs
      simp only [hf, smoothTransition.zero_of_nonpos (x := (4 * (ρ ^ 2 * s) - 1) / 3) (by linarith),
        mul_zero, zero_mul]
    · have hst := smoothTransition.contDiff (n := (1 : ℕ∞))
      have h1 : ContDiffAt ℝ 1 (fun s => (4 * (ρ ^ 2 * s) - 1) / 3) s :=
        ((contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id)).sub
          contDiffAt_const).div_const _
      have h2 : ContDiffAt ℝ 1 (fun s => b - s) s := contDiffAt_const.sub contDiffAt_id
      exact ((contDiffAt_const.mul (contDiffAt_id.sqrt hs.ne')).neg.exp.mul (((hst.contDiffAt.comp s
        h1).mul h2).mul (hst.contDiffAt.comp s (h2.div_const _)))).mul (contDiffAt_inv ℝ hs.ne')
  · have hR : 0 ≤ if ρ * q ≤ 1 then 8 / 3 * K * b * ρ ^ 2 else 0 := by
      split_ifs
      · positivity
      · exact le_rfl
    rcases hq.eq_or_lt with rfl | hq0
    · have h1 : f (0 ^ 2) = 0 := by simp [hf]
      rw [h1]
      simp only [mul_zero, zero_le_one, ↓reduceIte, true_or, sub_zero]
      simp
      positivity
    rw [(hd (q ^ 2) (by positivity)).deriv]
    simp only [hf]
    rw [sqrt_sq hq, outer_identity hq0]
    have hB := smoothTransition.nonneg ((4 * (ρ ^ 2 * q ^ 2) - 1) / 3)
    obtain ⟨hB1, hB2, hB3⟩ := hK ((4 * (ρ ^ 2 * q ^ 2) - 1) / 3)
    have hk := smoothTransition.nonneg ((b - q ^ 2) / (b - a))
    have hk1 := smoothTransition.le_one ((b - q ^ 2) / (b - a))
    obtain ⟨hk2, hk3, hk4⟩ := hK ((b - q ^ 2) / (b - a))
    have hE := exp_pos (-(C * q))
    have hE1 : exp (-(C * q)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hC hq))
    have hb0 : 0 < 1 / (b - a) := one_div_pos.2 hba
    rcases le_or_gt b (q ^ 2) with hqb | hqb
    · have h1 : (b - q ^ 2) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
      rw [smoothTransition.zero_of_nonpos h1, hk4 (.inl h1),
        if_pos (show ρ * q ≤ 1 ∨ a < q ^ 2 from .inr (hab.trans_le hqb)), sub_zero]
      simpa using hR
    have hx : 0 < b - q ^ 2 := sub_pos.2 hqb
    have h2 : 0 ≤ C * q - (δ - 2) := by linarith [(abs_le.1 (hδ hqb)).2]
    refine (sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hE.le hB)
      (mul_nonneg hx.le hk)) (by positivity)) h2)).trans ?_
    refine (sub_le_self _ (mul_nonneg (by positivity) (mul_nonneg hB (mul_nonneg hx.le
      (mul_nonneg hk2 hb0.le))))).trans ?_
    by_cases hρq : ρ * q ≤ 1
    · rw [if_pos hρq, if_pos (Or.inl hρq), sub_zero]
      refine (sub_le_self _ (by positivity)).trans ?_
      have h3 : (b - q ^ 2) * smoothTransition ((b - q ^ 2) / (b - a)) ≤ b * 1 :=
        mul_le_mul (by linarith [sq_nonneg q]) hk1 hk hb.le
      have h4 : deriv smoothTransition ((4 * (ρ ^ 2 * q ^ 2) - 1) / 3) * (4 * ρ ^ 2 / 3) *
          ((b - q ^ 2) * smoothTransition ((b - q ^ 2) / (b - a))) ≤
            K * (4 * ρ ^ 2 / 3) * (b * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hB2 (by positivity)) h3
          (mul_nonneg hx.le hk) (by positivity)
      have h5 : 2 * exp (-(C * q)) ≤ 2 := by linarith
      refine (mul_le_mul h5 h4 (mul_nonneg (mul_nonneg hB1 (by positivity)) (mul_nonneg hx.le hk))
        zero_le_two).trans (le_of_eq (by ring))
    · have h3 : 1 ≤ (4 * (ρ ^ 2 * q ^ 2) - 1) / 3 := by
        have h4 : 1 < (ρ * q) ^ 2 := one_lt_pow₀ (not_le.1 hρq) two_ne_zero
        rw [mul_pow] at h4
        linarith
      rw [hB3 (.inr h3), smoothTransition.one_of_one_le h3, if_neg hρq, zero_mul, zero_mul,
        mul_zero, one_mul]
      split_ifs with h4
      · have := mul_nonneg (mul_nonneg zero_le_two hE.le) hk
        linarith
      · obtain ⟨-, h5⟩ := not_or.1 h4
        have h6 : 1 ≤ (b - q ^ 2) / (b - a) := by
          rw [le_div_iff₀ hba]
          linarith
        rw [smoothTransition.one_of_one_le h6, mul_one, sub_le_sub_iff_left]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
        exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (not_lt.1 h5)) hC

/-- **Integrals of exponentials**: such a measure is small where `r` is at most `ρ⁻¹`. -/
theorem IsDiscMeasure.exists_integral_exp_le (hC : 0 ≤ C) (hb : 0 < b) {c : ℝ} (hc : 0 < c)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hδ : ∀ x, r x ^ 2 < b → |δ x - 2| ≤ C * r x) :
    ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ ν : Measure X, IsFiniteMeasure ν → IsDiscMeasure r δ b ν →
      ∫ x, exp (-(c * ρ * r x)) ∂ν ≤ K / ρ ^ 2 * ν.real univ := by
  obtain ⟨K, hK0, hK⟩ := exists_inner_function hC hb
  set A := (1 + (4 / c) ^ 2) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A * K, by positivity, fun ρ hρ ν hν h => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨f, hf1, hf2, hf3⟩ := hK ρ hρ
  obtain ⟨hi, h0⟩ := h f hf1 hf2
  have h1 (x : X) : exp (-(c * ρ * r x)) ≤ A * (1 + ρ ^ 2 * r x ^ 2)⁻¹ ^ 2 := by
    have hx : 0 ≤ ρ * r x := mul_nonneg hρ0.le (hr0 x)
    have h2 : ρ * r x ≤ 4 / c * exp (c * ρ * r x / 4) := by
      have h3 := (lt_add_one _).le.trans (add_one_le_exp (c * ρ * r x / 4))
      calc ρ * r x = 4 / c * (c * ρ * r x / 4) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h3 : 1 ≤ exp (c * ρ * r x / 4) := one_le_exp (by rw [mul_assoc]; positivity)
    have h4 : 1 + ρ ^ 2 * r x ^ 2 ≤ (1 + (4 / c) ^ 2) * exp (c * ρ * r x / 4) ^ 2 := by
      have h5 := pow_le_pow_left₀ hx h2 2
      have h6 := one_le_pow₀ h3 (n := 2)
      rw [mul_pow, mul_pow] at h5
      linarith
    have h5 : 0 < 1 + ρ ^ 2 * r x ^ 2 := by positivity
    have h6 := pow_le_pow_left₀ h5.le h4 2
    have h7 : (exp (c * ρ * r x / 4) ^ 2) ^ 2 = exp (c * ρ * r x) := by
      rw [← exp_nat_mul, ← exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, h7] at h6
    rw [exp_neg, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (exp_pos _)]
    exact h6.trans_eq (mul_comm _ _)
  have hm : Measurable fun x => (1 + ρ ^ 2 * r x ^ 2)⁻¹ ^ 2 := by fun_prop
  have h2 (x : X) : ‖(1 + ρ ^ 2 * r x ^ 2)⁻¹ ^ 2‖ ≤ 1 := by
    rw [norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  have h3 : Integrable (fun x => (1 + ρ ^ 2 * r x ^ 2)⁻¹ ^ 2) ν :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ h2)
  have h4 : ∫ x, ((1 + ρ ^ 2 * r x ^ 2)⁻¹ ^ 2 - K / ρ ^ 2) ∂ν ≤ 0 :=
    (integral_mono (h3.sub (integrable_const _)) hi fun x =>
      hf3 (r x) (hr0 x) (δ x) (hδ x)).trans_eq
      h0
  rw [integral_sub h3 (integrable_const _), integral_const, smul_eq_mul, sub_nonpos] at h4
  calc ∫ x, exp (-(c * ρ * r x)) ∂ν ≤ ∫ x, A * (1 + ρ ^ 2 * r x ^ 2)⁻¹ ^ 2 ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun x => (exp_pos _).le) (h3.const_mul A)
          (ae_of_all _ h1)
    _ = A * ∫ x, (1 + ρ ^ 2 * r x ^ 2)⁻¹ ^ 2 ∂ν := integral_const_mul _ _
    _ ≤ A * (ν.real univ * (K / ρ ^ 2)) := mul_le_mul_of_nonneg_left h4 hA0.le
    _ = _ := by ring

/-- **Large and small discs**: the measure of a disc of radius `ρ⁻¹` is at least its area. -/
theorem IsDiscMeasure.exists_measureReal_le (hC : 0 ≤ C) {a : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hδ : ∀ x, r x ^ 2 < b → |δ x - 2| ≤ C * r x) :
    ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ ν : Measure X, IsFiniteMeasure ν → IsDiscMeasure r δ b ν →
      ν.real {x | r x ^ 2 ≤ a} ≤ K * ρ ^ 2 * ν.real {x | ρ * r x ≤ 1} := by
  obtain ⟨K, c, hK0, hc, hK⟩ := exists_outer_function hC ha hab
  refine ⟨1 + K / c, by positivity, fun ρ hρ ν hν h => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨f, hf1, hf2, hf3⟩ := hK ρ hρ0
  obtain ⟨hi, h0⟩ := h f hf1 hf2
  have hm : MeasurableSet {x | ρ * r x ≤ 1} := measurableSet_le (hr.const_mul ρ) measurable_const
  have hm' : MeasurableSet ({x | ρ * r x ≤ 1} ∪ {x | a < r x ^ 2})ᶜ :=
    (hm.union (measurableSet_lt measurable_const (hr.pow_const 2))).compl
  have h1 : Integrable ({x | ρ * r x ≤ 1}.indicator fun _ => K * ρ ^ 2) ν :=
    (integrable_const _).indicator hm
  have h2 : Integrable (({x | ρ * r x ≤ 1} ∪ {x | a < r x ^ 2})ᶜ.indicator fun _ => c) ν :=
    (integrable_const _).indicator hm'
  have h3 : 0 ≤ ∫ x, ({x | ρ * r x ≤ 1}.indicator (fun _ => K * ρ ^ 2) x -
      ({x | ρ * r x ≤ 1} ∪ {x | a < r x ^ 2})ᶜ.indicator (fun _ => c) x) ∂ν := by
    refine h0.symm.trans_le (integral_mono hi (h1.sub h2) fun x => ?_)
    refine (hf3 (r x) (hr0 x) (δ x) (hδ x)).trans_eq ?_
    simp only [indicator, mem_compl_iff, mem_union, mem_ofPred_eq, ite_not]
  rw [integral_sub h1 h2, integral_indicator_const _ hm, integral_indicator_const _ hm',
    sub_nonneg, smul_eq_mul, smul_eq_mul] at h3
  have h4 : {x | r x ^ 2 ≤ a} ⊆ {x | ρ * r x ≤ 1} ∪ ({x | ρ * r x ≤ 1} ∪ {x | a < r x ^ 2})ᶜ := by
    intro x hx
    by_cases h : ρ * r x ≤ 1
    · exact .inl h
    · exact .inr fun h5 => h5.elim h fun h6 : a < r x ^ 2 => not_lt.2 hx h6
  have h5 := (measureReal_mono h4).trans (measureReal_union_le (μ := ν) _ _)
  have h6 : ν.real ({x | ρ * r x ≤ 1} ∪ {x | a < r x ^ 2})ᶜ ≤
      K / c * ρ ^ 2 * ν.real {x | ρ * r x ≤ 1} := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : 1 * ν.real {x | ρ * r x ≤ 1} ≤ ρ ^ 2 * ν.real {x | ρ * r x ≤ 1} :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ hρ) measureReal_nonneg
  linarith

end SeibergWitten.VortexSurface
