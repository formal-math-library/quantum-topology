/-
Comparison of the potentials of the solutions along a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Barrier
import Canon.Lemmas.SeibergWitten.ZeroLine.Basic

/-!
# Comparison of potentials

The right side of the equation for the potential of a solution along a line of zeros grows with the
potential. So a subsolution is at most a supersolution if this holds near infinity. It follows that
the potential is at most `log (C (|m| ^ (4 / 3) + c²)) / 2`.

## Main definition

* `SeibergWitten.ZeroLine.charge`: the difference `|α|² - |β|²`.

## Main results

* `SeibergWitten.ZeroLine.le_of_laplacian_le`: comparison.
* `SeibergWitten.ZeroLine.exists_exp_sq_le`: an upper bound for the potential.
-/

open Complex Filter InnerProductSpace Laplacian SeibergWitten.PlaneVortex
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c : ℝ} {m z : ℂ} {g : ℂ → ℝ}

/-- The difference `|α|² - |β|²` at a point, for the value `t` of the potential. -/
def charge (m z : ℂ) (t : ℝ) : ℝ := ‖z‖ ^ 2 * Real.exp (2 * t) - ‖m‖ ^ 2 * Real.exp (-(2 * t))

theorem charge_lt_charge (hm : m ≠ 0) {s t : ℝ} (hst : s < t) : charge m z s < charge m z t := by
  have h1 : ‖z‖ ^ 2 * Real.exp (2 * s) ≤ ‖z‖ ^ 2 * Real.exp (2 * t) := by gcongr
  have h2 : ‖m‖ ^ 2 * Real.exp (-(2 * t)) < ‖m‖ ^ 2 * Real.exp (-(2 * s)) := by gcongr
  exact (sub_lt_sub_left h2 _).trans_le (sub_le_sub_right h1 _)

/-- **Comparison** of a subsolution with a supersolution. -/
theorem le_of_laplacian_le (hκ : 0 < κ) (hm : m ≠ 0) {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (h1 : ∀ z, κ * (charge m z (u z) - c) ≤ Δ u z)
    (h2 : ∀ z, Δ v z ≤ κ * (charge m z (v z) - c))
    (h3 : ∀ᶠ z in cocompact ℂ, charge m z (u z) ≤ charge m z (v z)) (z : ℂ) : u z ≤ v z := by
  by_contra! hz
  obtain ⟨w, hw⟩ := (hu.sub hv).continuous.exists_forall_ge' z (by
    filter_upwards [h3] with w hw
    by_contra! h
    exact (charge_lt_charge hm (show v w < u w by linarith)).not_ge hw)
  have h4 : Δ (fun w => u w - v w) w = Δ u w - Δ v w :=
    hu.contDiffAt.laplacian_sub hv.contDiffAt
  have h5 := laplacian_nonpos_of_isLocalMax (hu.sub hv).contDiffAt (.of_forall hw)
  have h6 := mul_pos hκ (sub_pos.2 (charge_lt_charge (z := w) hm (show v w < u w by
    linarith [hw z])))
  linarith [h1 w, h2 w]

/-- The charge of a function which is the barrier. -/
private theorem barrier {l δ τ X E M : ℝ} (hκ : 0 < κ) (hl : 0 < l) (hτ : 0 < τ)
    (hδ : l * τ ^ 2 = δ) (hδ1 : δ ≤ 1) (hδκ : 64 * κ * δ ≤ 1) (hX : 1 ≤ X)
    (hE : E = 2 * l / (τ ^ 2 * X)) (hM : M ≤ l ^ 3) (hc : c ≤ l) :
    (2 ≤ X → l ≤ ((τ * X) ^ 2 - τ ^ 2) * E - M * E⁻¹ - c) ∧
      -(τ ^ 2 / (τ * X) ^ 4) ≤ κ * (((τ * X) ^ 2 - τ ^ 2) * E - M * E⁻¹ - c) := by
  have hX0 : 0 < X := one_pos.trans_le hX
  have h1 : ((τ * X) ^ 2 - τ ^ 2) * E = 2 * l * (X - X⁻¹) := by
    rw [hE]
    field_simp
  have h2 : M * E⁻¹ ≤ l * X / 2 := by
    have h3 : l ^ 3 * E⁻¹ = l * X / 2 * δ := by
      rw [hE, ← hδ]
      field_simp
    have h4 : 0 ≤ E⁻¹ := by rw [hE]; positivity
    exact (mul_le_mul_of_nonneg_right hM h4).trans (h3.trans_le
      (mul_le_of_le_one_right (by positivity) hδ1))
  rw [h1]
  have h3 (hX2 : 2 ≤ X) : l ≤ 2 * l * (X - X⁻¹) - M * E⁻¹ - c := by
    have h3 : X⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hX2
    have h4 := mul_le_mul_of_nonneg_left h3 hl.le
    have h5 := mul_le_mul_of_nonneg_left hX2 hl.le
    linarith
  refine ⟨h3, ?_⟩
  rcases le_or_gt 2 X with hX2 | hX2
  · exact (neg_nonpos.2 (by positivity)).trans (mul_nonneg hκ.le (hl.le.trans (h3 hX2)))
  · have h4 : -(2 * l) ≤ 2 * l * (X - X⁻¹) - M * E⁻¹ - c := by
      have h5 : 0 ≤ 2 * l * (X - X⁻¹) := mul_nonneg (by positivity)
        (sub_nonneg.2 ((inv_le_one_of_one_le₀ hX).trans hX))
      have h6 := mul_le_mul_of_nonneg_left hX2.le hl.le
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hκ.le)
    rw [mul_neg, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h5 : X ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hX0.le hX2.le 4
    have h6 : κ * (2 * l) * (τ * X) ^ 4 = 2 * κ * δ * τ ^ 2 * X ^ 4 := by rw [← hδ]; ring
    have h7 : 0 ≤ 2 * κ * δ * τ ^ 2 := by rw [← hδ]; positivity
    linarith [mul_le_mul_of_nonneg_left h5 h7, mul_le_mul_of_nonneg_right hδκ (sq_nonneg τ),
      sq_nonneg τ]

/-- **An upper bound** for the potential. -/
theorem exists_exp_sq_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 →
    IsPotential κ c m g → ∀ z, Real.exp (g z) ^ 2 ≤ C * (‖m‖ ^ (4 / 3 : ℝ) + c ^ 2) := by
  set δ : ℝ := min 1 (1 / (64 * κ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδκ : 64 * κ * δ ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (by field_simp)
  refine ⟨2 / δ, by positivity, fun {c m g} hm h z => ?_⟩
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  set l : ℝ := √(‖m‖ ^ (4 / 3 : ℝ) + c ^ 2) with hl
  have hl2 : l ^ 2 = ‖m‖ ^ (4 / 3 : ℝ) + c ^ 2 := Real.sq_sqrt (by positivity)
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hcl : c ≤ l := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by positivity))
  have hml : ‖m‖ ^ 2 ≤ l ^ 3 := by
    have h1 (n : ℕ) : (‖m‖ ^ (2 / 3 : ℝ)) ^ n = ‖m‖ ^ (2 / 3 * n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    have h2 : ‖m‖ ^ (2 / 3 : ℝ) ≤ l := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [h1]
      norm_num
      exact sq_nonneg c
    have h3 := pow_le_pow_left₀ (by positivity) h2 3
    rw [h1] at h3
    norm_num at h3
    exact h3
  set τ : ℝ := √(δ / l) with hτ
  have hτ0 : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hτ2 : l * τ ^ 2 = δ := by
    rw [hτ, Real.sq_sqrt (by positivity)]
    field_simp
  have hR (z : ℂ) : 0 < τ ^ 2 + ‖z‖ ^ 2 := by positivity
  have hL : ContDiff ℝ 2 fun z : ℂ => Real.log (τ ^ 2 + ‖z‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => (hR z).ne'
  -- the barrier
  set v : ℂ → ℝ := fun z =>
    1 / 2 * Real.log (2 * l / τ) + -(1 / 4) * Real.log (τ ^ 2 + ‖z‖ ^ 2) with hv
  have hvE (z : ℂ) : Real.exp (2 * v z) = 2 * l / (τ * √(τ ^ 2 + ‖z‖ ^ 2)) := by
    have h1 : 2 * v z = Real.log (2 * l / τ) - Real.log √(τ ^ 2 + ‖z‖ ^ 2) := by
      rw [Real.log_sqrt (hR z).le, hv]
      ring
    rw [h1, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (Real.sqrt_pos.2 (hR z)),
      div_div]
  have key (z : ℂ) : (2 * τ ≤ ‖z‖ → l ≤ charge m z (v z) - c) ∧
      -(τ ^ 2 / (τ ^ 2 + ‖z‖ ^ 2) ^ 2) ≤ κ * (charge m z (v z) - c) := by
    have hX : τ * (√(τ ^ 2 + ‖z‖ ^ 2) / τ) = √(τ ^ 2 + ‖z‖ ^ 2) := mul_div_cancel₀ _ hτ0.ne'
    have h1 := barrier (X := √(τ ^ 2 + ‖z‖ ^ 2) / τ) (E := Real.exp (2 * v z)) hκ hl0 hτ0 hτ2
      (min_le_left _ _) hδκ ?_ ?_ hml hcl
    · have h2 : (τ * (√(τ ^ 2 + ‖z‖ ^ 2) / τ)) ^ 4 = (τ ^ 2 + ‖z‖ ^ 2) ^ 2 := by
        rw [hX, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hR z).le]
      rw [h2, hX, Real.sq_sqrt (hR z).le, add_sub_cancel_left, ← Real.exp_neg] at h1
      refine ⟨fun hz2 => h1.1 ?_, h1.2⟩
      rw [le_div_iff₀ hτ0]
      exact hz2.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg τ)))
    · rw [le_div_iff₀ hτ0, one_mul]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    · rw [hvE]
      field_simp
  have h1 : g z ≤ v z := by
    refine le_of_laplacian_le (c := c) hκ hm (contDiff_infty.1 h.contDiff 2)
      (contDiff_const.add (contDiff_const.mul hL)) (fun z => (h.laplacian_eq z).ge) (fun z => ?_)
        ?_ z
    · have h2 : Δ v z = 0 + -(1 / 4) * Δ (fun z : ℂ => Real.log (τ ^ 2 + ‖z‖ ^ 2)) z := by
        refine ((contDiff_const.contDiffAt.laplacian_add (contDiff_const.mul hL).contDiffAt)).trans
          (congrArg₂ (· + ·) (congrFun laplacian_const z) ?_)
        exact laplacian_smul (-(1 / 4) : ℝ) hL.contDiffAt
      rw [h2, laplacian_log_add_norm_sq (sq_pos_of_pos hτ0)]
      refine (le_of_eq ?_).trans (key z).2
      ring
    · filter_upwards [h.tendsto.eventually_lt_const (lt_add_of_pos_right c hl0),
        tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * τ)] with z hz hz2
      exact hz.le.trans (by linarith [(key z).1 hz2])
  have h2 : Real.exp (g z) ^ 2 ≤ Real.exp (2 * v z) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 zero_le_two)
  refine h2.trans ?_
  have h3 : τ ≤ √(τ ^ 2 + ‖z‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  rw [hvE, ← hl2]
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hτ0 hτ0)
    (mul_le_mul_of_nonneg_left h3 hτ0.le)).trans_eq ?_
  rw [← hτ2]
  field_simp

end SeibergWitten.ZeroLine
