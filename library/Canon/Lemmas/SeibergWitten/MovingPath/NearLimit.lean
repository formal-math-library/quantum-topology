/-
The zeros of solutions near the zeros of the section that describes their limit.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.StartPositions
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroLimit

/-!
# Zeros near their limit

Off the zeros of a section the spinors of a sequence of solutions are as long as those of the vacua.
So their part along the vacuum is only short where the section is small.

## Main result

* `SeibergWitten.MovingPath.HaveBoundsOver.eventually_norm_lt`
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Where the part along the vacuum is short, the section of the limit is small. -/
theorem HaveBoundsOver.eventually_norm_lt (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {O : Set Y}
    {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hz : HaveBoundsOver he u r W d O z)
    (hr : Tendsto r atTop atTop) {j : ι} {E : ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    (h : HasZeroLimitOver he u O E r W σ (z j)) {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A,
      4 * ‖alphaField he u (fieldDirection (W n)) (z j n) t y‖ ^ 2 ≤ 3 * √(W n t y ⬝ᵥ W n t y) →
        ‖σ t y‖ < δ := by
  obtain ⟨K, hK⟩ := hz A hA hAO
  obtain ⟨c, hc, hc1, hcK⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ δ ∧ c * (16 * (|K| + 1)) ≤ 1 :=
    ⟨min δ (1 / (16 * (|K| + 1))), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)⟩
  filter_upwards [hK, h.eventually_isVacuumOff c hc, hr.eventually_ge_atTop 1,
    hr.eventually_gt_atTop (32 * (|K| + 1) ^ 4)] with n hK h1 hr1 hr2 t y hy h2
  obtain ⟨l, v, h3, h4⟩ := hK
  obtain ⟨h5, h6, -⟩ := h3 t y hy
  by_contra! h7
  have h8 := h1 t y (hAO hy) (hc1.trans h7)
  have hr0 : 0 < r n := one_pos.trans_le hr1
  have hlK : l t y ≤ K :=
    (le_abs_self _).trans ((norm_le_derivSize 3 l t y).trans h6.derivSize_length_le)
  have hK0 : 0 < K := by
    by_contra! h
    nlinarith [h6.one_le, (norm_nonneg _).trans ((norm_le_derivSize 3 l t y).trans
      h6.derivSize_length_le)]
  have hl0 : 0 < l t y := pos_of_mul_pos_right (one_pos.trans_le h6.one_le) hK0.le
  have hv := h6.eventually_dotProduct_self.self_of_nhds
  rw [abs_of_pos hK0] at hcK hr2
  have h9 := fieldDirection_eq (mul_pos hr0 hl0) hv h5
  have h10 : √(W n t y ⬝ᵥ W n t y) = r n * l t y := by
    rw [h5, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one,
      Real.sqrt_mul_self (by positivity)]
  have h11 := ((h4 j).1 t y hy).norm_sq_betaField_le
  have h12 : r n * ‖betaField he u v (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) t y‖ ^ 2 =
      ‖betaPart (v t y) (direction he u y) ((z j n t).2 y)‖ ^ 2 := by
    rw [betaField]
    dsimp only
    rw [Pi.smul_apply, betaPart, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm,
      ← betaPart, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hr0.le, mul_inv_cancel_left₀ hr0.ne']
  rw [h12, defect] at h11
  rw [alphaField, h9, h10] at h2
  rw [h10, norm_sq_eq hv (hn y)] at h8
  have h13 : K / r n ≤ K := div_le_self hK0.le hr1
  have h14 : 16 * c ≤ l t y := by nlinarith [h6.one_le]
  have h15 : K * (l t y - ‖((√(r n))⁻¹ • (z j n t).2) y‖ ^ 2 + K / r n) ≤ K * (2 * K) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖((√(r n))⁻¹ • (z j n t).2) y‖]) hK0.le
  have h16 : 3 * (r n * l t y) ≤ 32 * K ^ 2 := by
    nlinarith
  have h17 : 3 * r n ≤ 32 * K ^ 3 := by
    nlinarith [h6.one_le]
  have h18 : K ^ 3 ≤ (K + 1) ^ 4 :=
    (pow_le_pow_left₀ hK0.le (by linarith) 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  linarith

end SeibergWitten.MovingPath
