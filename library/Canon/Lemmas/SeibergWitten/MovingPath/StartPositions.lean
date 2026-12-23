/-
The zeros of solutions near approximate solutions along a surface, for fields that move.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine

/-!
# The zeros of solutions near a start

An approximate solution with vortices along a surface is long away from the surface. So a solution
near it has its zeros near the surface.

## Main results

* `SeibergWitten.MovingPath.fieldDirection_eq`, `SeibergWitten.MovingPath.fieldLength_eq`: direction
  and length of a field.
* `SeibergWitten.MovingPath.eventually_isNearOver_of_isNearbyLine`: the zeros.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*}

section Field

variable {W : ℝ → Y → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ} {y : Y}

/-- The direction of a positive multiple of a unit vector. -/
theorem fieldDirection_eq {c : ℝ} (hc : 0 < c) (hv : v ⬝ᵥ v = 1) (hW : W t y = c • v) :
    fieldDirection W t y = v := by
  rw [fieldDirection, hW, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one,
    Real.sqrt_mul_self hc.le, inv_smul_smul₀ hc.ne']

/-- The length of a positive multiple of a unit vector. -/
theorem fieldLength_eq {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (hv : v ⬝ᵥ v = 1)
    (hW : W t y = (r * l) • v) : fieldLength r W t y = l := by
  rw [fieldLength, hW, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one,
    Real.sqrt_mul_self (by positivity), mul_div_cancel_left₀ l hr.ne']

end Field

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y]
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)}
  {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
  (hz : HaveBoundsOver he u r W d O z)

include hn hr hz

/-- **Solutions near a start** have their zeros near the surface, if the start is the vacuum and a
vortex along it. -/
theorem eventually_isNearOver_of_isNearbyLine (j : ι) {v m : ℕ → ℝ → Y → Fin 3 → ℝ} {τ : ℝ}
    (hτ : τ ≤ 1 / 8) {χ : ℕ → ℝ → Y → ℝ} {B φ : ℕ → ℝ → Y → ℍ[ℝ]} {V : ℕ → ℝ → Y → SpinorPair}
    (h : ∀ᶠ n in atTop,
      IsNearbyLine he u (v n) (m n) τ √(r n) (χ n) (W n) (B n) (φ n) (V n) (z j n))
    (hφ : ∀ A, IsCompact A → A ⊆ O → ∃ c > 0, ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A, ∃ q ∈ S,
      c * min √(r n) (r n * dist (t, κ y) (q.1, κ q.2)) ≤ ‖φ n t y‖ + c⁻¹)
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z j n)) S := by
  obtain ⟨K, hK⟩ := hz A hA hAO
  obtain ⟨c, hc, hφ⟩ := hφ A hA hAO
  have hR := Real.tendsto_sqrt_atTop.comp hr
  filter_upwards [h, hK, hφ, hR.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hR).eventually_gt_atTop
      ((2 * K + c⁻¹ + 1) / (c * min 1 η))] with n h hK hφ hR1 hR2 p hp hpA
  obtain ⟨t, y⟩ := p
  obtain ⟨l, v, h1, h2⟩ := hK
  obtain ⟨h3, h4, -⟩ := h1 t y hpA
  obtain ⟨q, hq, h6⟩ := hφ t y hpA
  refine ⟨q, hq, ?_⟩
  simp only [Function.comp_apply] at hR1 hR2
  obtain ⟨R, hR⟩ : ∃ R, R = √(r n) := ⟨_, rfl⟩
  rw [← hR] at hR1 hR2 h6 ⊢
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hr : r n = R ^ 2 := by
    rw [hR, Real.sq_sqrt]
    by_contra! h
    rw [hR, Real.sqrt_eq_zero_of_nonpos h.le] at hR0
    exact hR0.false
  have hlK : l t y ≤ K :=
    (le_abs_self _).trans ((norm_le_derivSize 3 l t y).trans h4.derivSize_length_le)
  have hK0 : 0 < K := by
    by_contra! h
    nlinarith [h4.one_le, (norm_nonneg _).trans ((norm_le_derivSize 3 l t y).trans
      h4.derivSize_length_le)]
  -- the spinor at a zero
  have h7 : ‖(z j n t).2 y‖ ≤ 2 * K := by
    have h5 := ((h2 j).1 t y hpA).norm_sq_betaField_le
    have hl : 0 < l t y := pos_of_mul_pos_right (one_pos.trans_le h4.one_le) hK0.le
    have h7 : alphaPart (v t y) (direction he u y) ((z j n t).2 y) = 0 := by
      rw [← fieldDirection_eq (mul_pos (hr ▸ by positivity) hl)
        h4.eventually_dotProduct_self.self_of_nhds h3]
      exact hp
    have h8 := alphaPart_add_betaPart (v t y) (direction he u y) (R⁻¹ • (z j n t).2 y)
    rw [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm, ← alphaPart, h7, smul_zero,
      zero_add] at h8
    have h9 : r n * ‖R⁻¹ • (z j n t).2 y‖ ^ 2 = ‖(z j n t).2 y‖ ^ 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, hr]
      field_simp
    have h10 : K / r n ≤ K := div_le_self hK0.le (hr ▸ one_le_pow₀ hR1)
    simp only [betaField, Pi.smul_apply, ← hR, h8, h9, defect] at h5
    nlinarith [norm_nonneg ((z j n t).2 y), sq_nonneg ‖R⁻¹ • (z j n t).2 y‖]
  have h8 : ‖φ n t y‖ ≤ 2 * K + R ^ (5 / 8 : ℝ) := by
    obtain ⟨θ, g, hg, -, -, h8⟩ := h.exists_gauge
    rw [h8] at h7
    change ‖spinorSMul _ (g y) (spinorSMul _ (exp (θ t y * I)) (φ n t y + (V n t y).snd))‖ ≤ _ at h7
    have hn' : direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn y
    rw [norm_spinorSMul hn' (hg.2 y), norm_spinorSMul hn' (norm_exp_ofReal_mul_I _)] at h7
    have h9 := (WithLp.norm_snd_le _ (V n t y)).trans (h.norm_le t y)
    rw [← hR] at h9
    have h10 := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : 1 / 2 + τ ≤ 5 / 8)
    have h11 := norm_sub_le (φ n t y + (V n t y).snd) (V n t y).snd
    rw [add_sub_cancel_right] at h11
    linarith
  have h9 : R ^ (5 / 8 : ℝ) * R ^ (3 / 8 : ℝ) = R := by
    rw [← Real.rpow_add hR0]
    norm_num
  have h10 := Real.one_le_rpow hR1 (by norm_num : (0 : ℝ) ≤ 5 / 8)
  by_contra! h11
  rw [div_lt_iff₀ hR0] at h11
  have h12 : min 1 η * R ≤ min R (r n * dist (t, κ y) (q.1, κ q.2)) := by
    refine le_min ((mul_le_of_le_one_left hR0.le (min_le_left _ _))) ?_
    rw [hr]
    nlinarith [min_le_right 1 η]
  rw [div_lt_iff₀ (by positivity)] at hR2
  have h13 := mul_lt_mul_of_pos_left hR2 (one_pos.trans_le h10)
  rw [← mul_assoc, h9] at h13
  have h14 := mul_le_mul_of_nonneg_left h12 hc.le
  have h15 : 0 < c⁻¹ := inv_pos.2 hc
  nlinarith

end SeibergWitten.MovingPath
