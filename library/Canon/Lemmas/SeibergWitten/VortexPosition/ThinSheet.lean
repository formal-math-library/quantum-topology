/-
Vortex sections with one thin sheet of zeros, and cut-off functions near it.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisCutoff
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakCurvature

/-!
# Thin sheets of zeros

The zeros of a vortex section are one sheet within `σ ^ 4` of the axis. We cut off at the distance
`σ ^ 3`, where the section has nearly length one and the curvature is bounded. So integrals over the
border of the cut-off functions are small compared with `σ ^ 4`.

## Main definition

* `SeibergWitten.VortexPosition.IsThinSheet`: these sections.

## Main results

* `SeibergWitten.VortexPosition.exists_abs_one_sub_le`: away from the axis.
* `SeibergWitten.VortexPosition.exists_abs_integral_axisCutoff_mul_le`: the curvature and the zeros.
* `SeibergWitten.VortexPosition.exists_abs_integral_axisCutoff_torsion_le`: the part of type
  `(0, 2)` of the curvature.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The zeros of the section `w` are one sheet within `σ ^ 4` of the axis, for a small number
`σ`. -/
structure IsThinSheet (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K r σ : ℝ) (w : ℂ × ℂ → ℂ)
    (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) : Prop where
  pos : 0 < σ
  lt_one : 4 * σ < 1
  one_le : 1 ≤ K * σ ^ 4 * √r
  isAlongAxis : IsAlongAxis J K
  isNearAxis : IsNearAxis J K r (σ ^ 4) w A

namespace IsThinSheet

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r σ : ℝ} {w : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (h : IsThinSheet J K r σ w A)

include h

theorem sqrt_pos : 0 < √r := by
  by_contra! h1
  have h2 := h.one_le
  rw [le_antisymm h1 (Real.sqrt_nonneg r), mul_zero] at h2
  linarith

theorem r_pos : 0 < r := Real.sqrt_pos.1 h.sqrt_pos

theorem K_pos : 0 < K := by
  by_contra! h1
  have h2 := h.one_le
  have h3 : K * (σ ^ 4 * √r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (by
    have := h.sqrt_pos
    have := h.pos
    positivity)
  linarith

/-- The width of the zeros is smaller than their distance from the axis. -/
theorem one_div_le : 1 / r ≤ K ^ 2 * σ ^ 8 := by
  rw [div_le_iff₀ h.r_pos]
  have h1 := one_le_pow₀ h.one_le (n := 2)
  rw [mul_pow, Real.sq_sqrt h.r_pos.le] at h1
  exact h1.trans_eq (by ring)

/-- Exponentially small numbers. -/
theorem r_mul_exp_le : r * Real.exp (-(√r * (σ ^ 3 / 4) / K)) ≤
    Nat.factorial 8 * 4 ^ 8 * K ^ 14 := by
  have hK := h.K_pos
  have hr := h.r_pos
  have hσ := h.pos
  have hs := h.sqrt_pos
  set X := √r * (σ ^ 3 / 4) / K with hX
  have hX0 : 0 < X := by positivity
  have h1 := Real.pow_div_factorial_le_exp X hX0.le 8
  have h2 : 1 ≤ (r * (K ^ 2 * σ ^ 8)) ^ 3 := one_le_pow₀ (by
    have := h.one_div_le
    rwa [div_le_iff₀' hr] at this)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 : X ^ 8 = r ^ 4 * σ ^ 24 / (4 ^ 8 * K ^ 8) := by
    rw [hX, div_pow, mul_pow, show √r ^ 8 = (√r ^ 2) ^ 4 by ring, Real.sq_sqrt hr.le]
    field_simp
  rw [h3]
  have h4 : (Nat.factorial 8 * 4 ^ 8 * K ^ 14 : ℝ) *
      (r ^ 4 * σ ^ 24 / (4 ^ 8 * K ^ 8) / Nat.factorial 8) = r * (r * (K ^ 2 * σ ^ 8)) ^ 3 := by
    field_simp
  rw [h4]
  exact le_mul_of_one_le_right hr.le h2

end IsThinSheet

/-- **Away from the axis** the section has nearly length one, and its curvature is bounded. -/
theorem exists_abs_one_sub_le (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {J r σ w A}, IsThinSheet J K r σ w A →
    ∀ p : ℂ × ℂ, ‖p.1‖ < 3 / 2 → ‖p.2‖ < 3 / 2 → σ ^ 3 / 2 ≤ ‖p.2‖ →
      |1 - ‖w p‖ ^ 2| ≤ C * σ ^ 8 ∧ ∀ x y, |connectionCurvature A p x y| ≤ C * ‖x‖ * ‖y‖ := by
  set D : ℝ := Nat.factorial 8 * 4 ^ 8 * K ^ 14 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨|K| * (D + 1) * (K ^ 2 + 1), by positivity, fun {J r σ w A} h p hp1 hp2 hp => ?_⟩
  have hK := h.K_pos
  have hr := h.r_pos
  have hσ := h.pos
  have hσ1 := h.lt_one
  have hσ3 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le (by linarith)
  have hσ4 : σ ^ 4 < σ ^ 3 / 4 := by nlinarith [pow_pos hσ 3]
  have hb : closedBall p (σ ^ 3 / 4) ⊆ ball 0 2 := closedBall_subset_ball' (by
    rw [dist_zero_right]
    have := max_lt hp1 hp2
    rw [← Prod.norm_def] at this
    linarith)
  obtain ⟨h1, h2⟩ := h.isNearAxis.hasSmallTorsion.le_exp p _ (by positivity) hb fun q hq => by
    by_contra! h3
    have h4 := h.isNearAxis.norm_le q (hb hq) h3
    have h5 := norm_le_norm_add_norm_sub' p.2 q.2
    have h6 := (norm_snd_le (q - p)).trans (mem_closedBall_iff_norm.1 hq)
    rw [Prod.snd_sub, norm_sub_rev] at h6
    linarith
  have h3 := h.isNearAxis.hasSmallTorsion.le_one_sub p (hb (mem_closedBall_self (by positivity)))
  have h4 := h.r_mul_exp_le
  rw [← hD] at h4
  set E := Real.exp (-(√r * (σ ^ 3 / 4) / K))
  have h5 := h.one_div_le
  have h6 : E ≤ D * (1 / r) := by
    rw [mul_one_div, le_div_iff₀ hr]
    linarith
  rw [abs_of_pos hK]
  constructor
  · have h7 : K * (D + 1) * (1 / r) ≤ K * (D + 1) * (K ^ 2 + 1) * σ ^ 8 := by
      rw [mul_assoc _ (K ^ 2 + 1)]
      gcongr
      nlinarith [pow_pos hσ 8]
    have h8 : 0 ≤ K * D * (1 / r) := by positivity
    rw [div_eq_mul_one_div] at h3
    exact abs_le.2 ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left h6 hK.le]⟩
  · intro x y
    refine (h2 x y).trans ?_
    have h7 : K * (r * E + 1) ≤ K * (D + 1) * (K ^ 2 + 1) := by
      refine (mul_le_mul_of_nonneg_left (by linarith : r * E + 1 ≤ D + 1) hK.le).trans ?_
      exact le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg K])
    gcongr

/-- Integrals of bounded functions near the axis. -/
theorem integral_le_of_axis {F : ℂ × ℂ → ℝ} {s M : ℝ} (hs : 0 < s) (h : ∀ p, |F p| ≤ M)
    (hF : ∀ p : ℂ × ℂ, p.1 ∉ closedBall 0 1 ∨ s < ‖p.2‖ → F p = 0) :
    |∫ p, F p| ≤ 10 * M * s ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have h1 : ∫ p, F p = ∫ p in closedBall 0 1 ×ˢ closedBall 0 s, F p :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hF p (by
      by_contra! h1
      exact hp ⟨h1.1, mem_closedBall_zero_iff.2 h1.2⟩)).symm
  have h2 : volume.real (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) s) = π * (π * s ^ 2) := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Measure.real, Measure.real,
      Complex.volume_closedBall, Complex.volume_closedBall]
    simp [hs.le]
    ring
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const ((isCompact_closedBall 0 1).prod
    (isCompact_closedBall 0 s)).measure_lt_top fun p _ => h p).trans ?_
  rw [h2]
  have h3 : π * π ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h4 : 0 ≤ M * s ^ 2 := by positivity
  nlinarith

theorem norm_fderiv_fderiv {f : ℂ × ℂ → ℝ} {p : ℂ × ℂ} :
    ‖fderiv ℝ (fderiv ℝ f) p‖ = ‖iteratedFDeriv ℝ 2 f p‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

variable {k : ℂ → ℝ}

/-- The support of the cut-off function. -/
theorem tsupport_axisCutoff_subset_ball (hk1 : tsupport k ⊆ ball 0 1) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) : tsupport (axisCutoff k s) ⊆ ball 0 2 := fun p hp => by
  obtain ⟨h1, h2⟩ := tsupport_axisCutoff_subset hs hp
  exact mem_ball_zero_iff.2 (max_lt ((mem_ball_zero_iff.1 (hk1 h1)).trans one_lt_two)
    ((mem_closedBall_zero_iff.1 h2).trans_lt (by linarith)))

/-- **The curvature and the two-form of the zeros** agree against functions that vanish on the axis,
up to the sign. -/
theorem exists_abs_integral_axisCutoff_mul_le (K : ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) : ∃ C, 0 ≤ C ∧ ∀ {J r σ w A},
      IsThinSheet J K r σ w A → ∀ {c : ℂ × ℂ → ℝ} {B : ℝ}, ContDiffOn ℝ ∞ c (ball 0 2) →
      (∀ p ∈ ball 0 2, |c p| ≤ B * ‖p.2‖ ∧ ‖fderiv ℝ c p‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 c p‖ ≤ B) →
        ∀ x y, |∫ p, axisCutoff k (σ ^ 3) p * c p *
          (2 * π * windingForm w A p ![x, y] + connectionCurvature A p x y)| ≤
            C * B * σ ^ 6 * ‖x‖ * ‖y‖ := by
  obtain ⟨C₁, hC₁, hweak⟩ := exists_abs_integral_windingForm_add_le K
  obtain ⟨C₂, hC₂, hdecay⟩ := exists_abs_one_sub_le K
  obtain ⟨M, hM, hbound⟩ := exists_norm_fderiv_axisCutoff_mul_le hk hc hk1
  refine ⟨C₁ * (10 * (M * (4 + C₂))), by positivity, fun {J r σ w A} h {c B} hcs hcB x y => ?_⟩
  have hσ := h.pos
  have hσ1 : σ ≤ 1 := by linarith [h.lt_one]
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hcB 0 (mem_ball_self two_pos)).2.1
  have hsup := tsupport_axisCutoff_subset_ball hk1 hs hs1
  set H : ℂ × ℂ → ℝ := fun p => axisCutoff k (σ ^ 3) p * c p with hH
  have hHs : tsupport H ⊆ tsupport (axisCutoff k (σ ^ 3)) := tsupport_mul_subset_left
  have h1 := hweak isOpen_ball h.isAlongAxis.contDiffOn h.isAlongAxis.isNearlyStandard
    h.isNearAxis.isVortexSection (contDiff_smul_of_tsupport_subset (contDiff_axisCutoff hk)
      isOpen_ball hsup hcs) (hasCompactSupport_axisCutoff hs hc).mul_right (hHs.trans hsup) x y
  have h2 : |∫ p, (‖fderiv ℝ H p‖ + ‖fderiv ℝ (fderiv ℝ H) p‖ * |1 - ‖w p‖ ^ 2|)| ≤
      10 * (M * B * (4 + C₂)) * (σ ^ 3) ^ 2 := by
    have h3 (p) (hp : p ∉ tsupport (axisCutoff k (σ ^ 3))) :
        ‖fderiv ℝ H p‖ + ‖fderiv ℝ (fderiv ℝ H) p‖ * |1 - ‖w p‖ ^ 2| = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ fun h => hp (hHs h), fderiv_of_notMem_tsupport ℝ
        fun h => hp (hHs (tsupport_fderiv_subset ℝ h)), norm_zero, ContinuousLinearMap.opNorm_zero,
        zero_mul, add_zero]
    refine integral_le_of_axis hs (fun p => ?_) fun p hp => h3 p fun hp' => ?_
    · by_cases hp : p ∈ tsupport (axisCutoff k (σ ^ 3))
      swap
      · rw [h3 p hp, abs_zero]
        positivity
      obtain ⟨h4, h5, h6⟩ := hbound hs hs1 hcs hcB p
      rw [norm_fderiv_fderiv, abs_of_nonneg (by positivity)]
      have h7 : 0 ≤ M * B * C₂ := by positivity
      rcases lt_or_ge ‖p.2‖ (σ ^ 3 / 2) with h8 | h8
      · have h9 := h.isNearAxis.isVortexSection.norm_le p (hsup hp)
        have h10 : |1 - ‖w p‖ ^ 2| ≤ 3 := abs_le.2 ⟨by nlinarith [norm_nonneg (w p)],
          by nlinarith [norm_nonneg (w p)]⟩
        have h11 := mul_le_mul (h6 h8) h10 (abs_nonneg _) (by positivity)
        linarith
      · obtain ⟨h9, h10⟩ := tsupport_axisCutoff_subset hs hp
        have h11 := (hdecay h p (by linarith [mem_ball_zero_iff.1 (hk1 h9)])
          (by linarith [mem_closedBall_zero_iff.1 h10]) h8).1
        have h12 := mul_le_mul h5 h11 (abs_nonneg _) (by positivity)
        have h13 : M * B / (σ ^ 3) ^ 2 * (C₂ * σ ^ 8) = M * B * C₂ * σ ^ 2 := by
          field_simp
        have h14 : M * B * C₂ * σ ^ 2 ≤ M * B * C₂ :=
          mul_le_of_le_one_right h7 (pow_le_one₀ hσ.le hσ1)
        have h15 : 0 ≤ M * B := by positivity
        linarith
    · obtain ⟨h4, h5⟩ := tsupport_axisCutoff_subset hs hp'
      exact hp.elim (fun h6 => h6 (ball_subset_closedBall (hk1 h4)))
        fun h6 => h6.not_ge (mem_closedBall_zero_iff.1 h5)
  refine h1.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2)
    (by positivity)).trans_eq (by ring))

/-- **The part of type `(0, 2)`** of the curvature is small near the axis. -/
theorem exists_abs_integral_axisCutoff_torsion_le (K : ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) : ∃ C, 0 ≤ C ∧ ∀ {J r σ w A},
      IsThinSheet J K r σ w A → ∀ x y, |∫ p, axisCutoff k (σ ^ 3) p *
        (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y)| ≤
          C * σ ^ 6 * ‖x‖ * ‖y‖ := by
  obtain ⟨C, hC, hdecay⟩ := exists_abs_one_sub_le K
  obtain ⟨M, hM, hbound⟩ := exists_norm_iteratedFDeriv_axisCutoff_le hk hc
  refine ⟨|K| * (10 * (M * (7 + 2 * C + 2 * |K| ^ 3))), by positivity,
    fun {J r σ w A} h x y => ?_⟩
  have hσ := h.pos
  have hσ1 : σ ≤ 1 := by linarith [h.lt_one]
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hsup := tsupport_axisCutoff_subset_ball hk1 hs hs1
  set g := axisCutoff k (σ ^ 3)
  have h1 := h.isNearAxis.hasSmallTorsion.abs_integral_le g (contDiff_axisCutoff hk)
    (hasCompactSupport_axisCutoff hs hc) hsup x y
  have h2 : |∫ p, (|g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) *
      (1 - ‖w p‖ ^ 2 + K / r))| ≤ 10 * (M * (7 + 2 * C + 2 * |K| ^ 3)) * (σ ^ 3) ^ 2 := by
    have h3 (p) (hp : p ∉ tsupport g) : |g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) *
        (1 - ‖w p‖ ^ 2 + K / r) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ hp, fderiv_of_notMem_tsupport ℝ
        fun h => hp (tsupport_fderiv_subset ℝ h), norm_zero, ContinuousLinearMap.opNorm_zero,
        image_eq_zero_of_notMem_tsupport hp, abs_zero, zero_add, zero_add, zero_mul]
    refine integral_le_of_axis hs (fun p => ?_) fun p hp => h3 p fun hp' => ?_
    · by_cases hp : p ∈ tsupport g
      swap
      · rw [h3 p hp, abs_zero]
        positivity
      have hK := h.K_pos
      have h4 := (hbound hs hs1 p 0 (by norm_num)).1
      obtain ⟨h5, h5'⟩ := hbound hs hs1 p 1 (by norm_num)
      obtain ⟨h6, h6'⟩ := hbound hs hs1 p 2 le_rfl
      rw [norm_iteratedFDeriv_zero, pow_zero, div_one, Real.norm_eq_abs] at h4
      rw [norm_iteratedFDeriv_one] at h5 h5'
      have h7 := h.isNearAxis.hasSmallTorsion.le_one_sub p (hsup hp)
      have h8 : K / r ≤ K ^ 3 * σ ^ 8 := by
        rw [div_eq_mul_one_div]
        exact (mul_le_mul_of_nonneg_left h.one_div_le hK.le).trans_eq (by ring)
      have h9 : σ ^ 8 ≤ 1 := pow_le_one₀ hσ.le hσ1
      rw [norm_fderiv_fderiv, abs_of_nonneg (by positivity), abs_of_pos hK]
      rcases lt_or_ge ‖p.2‖ (σ ^ 3 / 2) with h10 | h10
      · have h11 : 1 - ‖w p‖ ^ 2 + K / r ≤ 1 + K ^ 3 := by
          nlinarith [sq_nonneg ‖w p‖, pow_pos hK 3]
        have h12 := mul_le_mul (add_le_add (h5' h10) (h6' h10)) h11 h7 (by positivity)
        have h13 : 0 ≤ M * C := by positivity
        linarith
      · obtain ⟨h11, h12⟩ := tsupport_axisCutoff_subset hs hp
        have h13 := (abs_le.1 (hdecay h p (by linarith [mem_ball_zero_iff.1 (hk1 h11)])
          (by linarith [mem_closedBall_zero_iff.1 h12]) h10).1).2
        have h14 : M / (σ ^ 3) ^ 1 ≤ M / (σ ^ 3) ^ 2 :=
          div_le_div_of_nonneg_left hM (by positivity) (pow_le_pow_of_le_one hs.le hs1 one_le_two)
        have h15 := mul_le_mul (add_le_add (h5.trans h14) h6) (add_le_add h13 h8) h7 (by positivity)
        have h16 : (M / (σ ^ 3) ^ 2 + M / (σ ^ 3) ^ 2) * (C * σ ^ 8 + K ^ 3 * σ ^ 8) =
            2 * M * (C + K ^ 3) * σ ^ 2 := by
          field_simp
          ring
        have h17 : 2 * M * (C + K ^ 3) * σ ^ 2 ≤ 2 * M * (C + K ^ 3) :=
          mul_le_of_le_one_right (by positivity) (pow_le_one₀ hσ.le hσ1)
        linarith
    · obtain ⟨h4, h5⟩ := tsupport_axisCutoff_subset hs hp'
      exact hp.elim (fun h6 => h6 (ball_subset_closedBall (hk1 h4)))
        fun h6 => h6.not_ge (mem_closedBall_zero_iff.1 h5)
  rw [abs_of_pos h.K_pos] at *
  have hK := h.K_pos
  refine h1.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2)
    (by positivity)).trans_eq (by ring))

end SeibergWitten.VortexPosition
