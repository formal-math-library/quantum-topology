/-
The explicit field and the solutions on the planes off the ray of a perturbation.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.PlaneVacuum
import Canon.Lemmas.SeibergWitten.ZeroLine.RaySlices

/-!
# The explicit field off the ray and the solutions on the planes

Off the ray on which the component of the perturbation along the line is positive, the explicit
field is close to a vacuum of the perturbation. So are the solutions on the planes across the line,
if the component along the line changes slowly.

## Main results

* `SeibergWitten.ZeroLine.exists_norm_sub_vacua_le`: the solutions on the planes.
* `SeibergWitten.ZeroLine.exists_near_vacuum`: the explicit field.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- **The solutions on the planes off the ray** are vacua. -/
theorem exists_norm_sub_vacua_le {ε b₀ M : ℝ} (hε : 0 < ε) (hb₀ : 0 < b₀) (hM : 0 < M) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ {μ : ℂ} {c ρ : ℝ} {g : ℂ → ℝ} {z : ℂ} {L : ℝ}, ‖μ‖ = M → ρ₀ ≤ ρ →
      IsPotential (1 / 2) (ρ ^ 2 * c) (ρ ^ 2 * μ) g →
      L = √(c ^ 2 + 4 * ‖μ * conj z‖ ^ 2) → b₀ ≤ L - c →
        ‖profileSection g z - ρ * (conj (μ * conj z) * (μ / ‖μ‖) / √((L - c) / 2))‖ ≤ ε * ρ * √L ∧
        ‖betaSection (ρ ^ 2 * μ) g z - ρ * (√((L - c) / 2) * (μ / ‖μ‖))‖ ≤ ε * ρ * √L ∧
        ‖realConnection g z‖ ≤ ε * ρ * √L := by
  obtain ⟨A, H⟩ := exists_norm_sub_vacuum_le (κ := 1 / 2) (by norm_num) hε
  refine ⟨max 1 (max ((|A| * (2 * M) / b₀) ^ 3 / M) (|A| / (M * (b₀ / (2 * M)) ^ 3))),
    by positivity, fun {μ c ρ g z L} hμM hρ hg hL hLc => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ2, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hμ : μ ≠ 0 := norm_pos_iff.1 (hμM ▸ hM)
  have hm : (ρ : ℂ) ^ 2 * μ ≠ 0 := mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 hρ0.ne')) hμ
  have hmn : ‖(ρ : ℂ) ^ 2 * μ‖ = ρ ^ 2 * M := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le, hμM]
  have hx : ‖μ * conj z‖ = M * ‖z‖ := by rw [norm_mul, norm_conj, hμM]
  have hx0 : 0 ≤ M * ‖z‖ := by positivity
  obtain ⟨r1, r2, r3, r4⟩ := root_parts (norm_nonneg _) hL
  rw [hx] at r2 hL
  have hL1 : L ≤ |c| + 2 * (M * ‖z‖) := by
    rw [hL]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs c, mul_nonneg (abs_nonneg c) hx0]
  have hρρ : ρ ≤ ρ ^ 2 := by nlinarith
  have h1 : A * ‖(ρ : ℂ) ^ 2 * μ‖ ^ (2 / 3 : ℝ) ≤ |ρ ^ 2 * c| + ‖(ρ : ℂ) ^ 2 * μ‖ * ‖z‖ := by
    rw [hmn, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    have h2 : b₀ ≤ 2 * (|c| + M * ‖z‖) := by linarith [neg_abs_le c]
    have hX : 0 < ρ ^ 2 * M := by positivity
    obtain ⟨q, hq⟩ : ∃ q, q = (ρ ^ 2 * M) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by rw [hq]; positivity
    have hq2 : (ρ ^ 2 * M) ^ (2 / 3 : ℝ) = q ^ 2 := by
      rw [hq, ← Real.rpow_mul_natCast hX.le]
      norm_num
    have hq3 : q ^ 3 = ρ ^ 2 * M := by
      rw [hq, ← Real.rpow_mul_natCast hX.le]
      norm_num
    have h3 : |A| * (2 * M) / b₀ ≤ q := by
      refine le_of_pow_le_pow_left₀ three_ne_zero hq0 ?_
      rw [hq3]
      rw [div_le_iff₀ hM] at hρ2
      exact hρ2.trans (mul_le_mul_of_nonneg_right hρρ hM.le)
    rw [div_le_iff₀ hb₀] at h3
    rw [hq2]
    have h4 : |A| * q ^ 2 * (2 * M) ≤ ρ ^ 2 * M * b₀ := by
      rw [← hq3]
      linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg q)]
    have h5 : |A| * q ^ 2 * 2 ≤ ρ ^ 2 * b₀ := by
      refine le_of_mul_le_mul_right ?_ hM
      linarith
    have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg q)
    linarith
  have h2 : 0 < ρ ^ 2 * c → A ≤ (ρ ^ 2 * c + ‖(ρ : ℂ) ^ 2 * μ‖ * ‖z‖) * ‖z‖ ^ 2 := fun hc => by
    have hc0 : 0 < c := pos_of_mul_pos_right hc (sq_nonneg ρ)
    rw [abs_of_pos hc0] at hL1
    have h3 : b₀ / (2 * M) ≤ ‖z‖ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [hmn]
    rw [div_le_iff₀ (by positivity)] at hρ3
    have h4 := pow_le_pow_left₀ (by positivity) h3 3
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ρ ^ 2 * M by positivity)
    have h6 := mul_le_mul_of_nonneg_right hρρ (show 0 ≤ M * (b₀ / (2 * M)) ^ 3 by positivity)
    have h7 : 0 ≤ ρ ^ 2 * c * ‖z‖ ^ 2 := by positivity
    linarith [le_abs_self A]
  have hs : √((ρ ^ 2 * c) ^ 2 + 4 * ‖(ρ : ℂ) ^ 2 * μ * z‖ ^ 2) = ρ ^ 2 * L := by
    rw [norm_mul, hmn, hL, ← Real.sqrt_sq (sq_nonneg ρ), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_sq (sq_nonneg ρ)]
    ring
  obtain ⟨h3, h4, h5⟩ := H hm hg z h1 h2
  simp only [hs] at h3 h4 h5
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Real.sqrt_nonneg _
  have hs1 : √(ρ ^ 2 * L) = ρ * √L := by
    rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0.le]
  have hs2 (x : ℝ) : √(ρ ^ 2 * x / 2) = ρ * √(x / 2) := by
    rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0.le]
  rw [hs1, ← mul_add, hs2] at h3
  rw [hs1, ← mul_sub, hs2, hmn] at h4
  rw [hs1, ← mul_assoc] at h5
  have hβ : 0 < √((L - c) / 2) := Real.sqrt_pos.2 (by linarith)
  have hM1 : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hβ1 : (√((L - c) / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  rw [hμM]
  refine ⟨?_, ?_, h5⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · simp only [profileSection, zero_mul, map_zero, mul_zero, zero_div, sub_zero, norm_zero]
      positivity
    have hz0 := norm_pos_iff.2 hz
    refine le_of_mul_le_mul_right ?_ hz0
    rw [← norm_norm z, ← norm_real ‖z‖, ← norm_mul, norm_real, norm_norm]
    refine (le_of_eq (congrArg _ ?_)).trans (h3.trans_eq (by ring))
    have k1 : conj (μ * conj z) * μ = M ^ 2 * z := by
      rw [map_mul, conj_conj, ← hμM]
      linear_combination z * conj_mul' μ
    have k2 : (√((L + c) / 2) : ℂ) * √((L - c) / 2) = M * ‖z‖ := by exact_mod_cast r2
    have k3 : conj (μ * conj z) * (μ / M) = M * z := by
      rw [← mul_div_assoc, k1]
      field_simp
    rw [k3]
    push_cast
    field_simp
    linear_combination z * ρ * k2
  · refine le_of_mul_le_mul_right ?_ (show 0 < ρ ^ 2 * M by positivity)
    refine (le_of_eq ?_).trans (h4.trans_eq (by ring))
    nth_rw 1 [← Real.norm_of_nonneg (show 0 ≤ ρ ^ 2 * M by positivity)]
    rw [← norm_real, ← norm_mul]
    congr 1
    push_cast
    field_simp

/-- Far from its zeros the spinor of the vortex is a multiple of the section. -/
theorem norm_vortexSpinor_sub_le {Y : Type*} {g₀ : ℂ → ℝ} {C δ : ℝ} (hC : HasRadialBounds g₀ C δ)
    {σ B : ℝ → Y → ℍ[ℝ]} {M t ρ : ℝ} {y : Y} (hρ : 0 < ρ) (hσ : σ t y ≠ 0) (hB : ‖B t y‖ ≤ 2 * M) :
    ‖vortexSpinor (1 / 2) g₀ ρ σ B t y - (ρ / ‖σ t y‖) • σ t y‖ ≤ C / ‖σ t y‖ + C ^ 2 * M := by
  have hs := norm_pos_iff.2 hσ
  have hr : 0 < ρ * ‖σ t y‖ := mul_pos hρ hs
  have hC0 := hC.nonneg
  have h4 : √(2 * (1 / 2)) = (1 : ℝ) := by norm_num
  have h5 : √(1 / 2 / 2) = (1 / 2 : ℝ) := by
    rw [show (1 / 2 / 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 := hC.one_sub_nonneg _ hr.le
  have h2 := hC.mul_one_sub_le _ hr.le
  have h3 := hC.exp_neg_le_one hr.le
  have h6 := hC.one_sub_mul_exp_neg_le_const hr.le
  have h7 := hC.one_sub_mul_exp_neg_nonneg hr.le
  rw [vortexSpinor, h4, h5, mul_one]
  generalize Real.exp (-g₀ (ρ * ‖σ t y‖ : ℝ)) = E' at *
  have hE := Real.exp_pos (g₀ (ρ * ‖σ t y‖ : ℝ))
  generalize Real.exp (g₀ (ρ * ‖σ t y‖ : ℝ)) = E at *
  have h8 : (ρ ^ 2 * E) • σ t y + (1 / 2 * (1 - (ρ * ‖σ t y‖ * E) ^ 2) * E') • B t y -
      (ρ / ‖σ t y‖) • σ t y = (-(ρ / ‖σ t y‖ * (1 - ρ * ‖σ t y‖ * E))) • σ t y +
        (1 / 2 * ((1 - (ρ * ‖σ t y‖ * E) ^ 2) * E')) • B t y := by
    have h9 : ρ ^ 2 * E = ρ / ‖σ t y‖ * (ρ * ‖σ t y‖ * E) := by field_simp
    rw [h9]
    module
  rw [h8]
  refine norm_add_le_of_le ?_ ?_
  · have h9 : 0 ≤ ρ * ‖σ t y‖ * E := by positivity
    have h10 : ρ * ‖σ t y‖ * E ≤ 1 := by nlinarith
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith)),
      le_div_iff₀ hs]
    have h11 : ρ * ‖σ t y‖ * (1 - (ρ * ‖σ t y‖ * E) ^ 2) ≤ C := by
      refine (mul_le_mul_of_nonneg_right ?_ h1).trans (h2.trans (mul_le_of_le_one_right hC0 h3))
      exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) four_ne_zero)
    have h12 : ρ / ‖σ t y‖ * (1 - ρ * ‖σ t y‖ * E) * ‖σ t y‖ * ‖σ t y‖ =
        ρ * ‖σ t y‖ * (1 - ρ * ‖σ t y‖ * E) := by field_simp
    rw [h12]
    refine (mul_le_mul_of_nonneg_left ?_ hr.le).trans h11
    nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul h6 hB (norm_nonneg _) (sq_nonneg C)]

/-- **The vacuum** in flat coordinates. -/
theorem smul_section_eq {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} (hw : IsFlatFrame v n 1 (imQ m) w) {μ W : ℂ}
    (hμ : μ ≠ 0) {c L : ℝ} (hL0 : 0 < L) (hLc : c < L) (hL : L ^ 2 = c ^ 2 + 4 * ‖W‖ ^ 2) {σ : ℍ[ℝ]}
    (hσ : σ = partsSpinor m n w (conj W * μ / (‖μ‖ ^ 2 * L : ℝ))
      (((L - c) / (2 * ‖μ‖ ^ 2 * L) : ℝ) * μ)) : ‖σ‖ * (‖μ‖ * √L) = √((L - c) / 2) ∧
      (√L / ‖σ‖) • σ = partsSpinor m n w (conj W * (μ / ‖μ‖) / √((L - c) / 2))
        (√((L - c) / 2) * (μ / ‖μ‖)) := by
  have hμ0 := norm_pos_iff.2 hμ
  have h1 := norm_section_sq hw hμ hL0 hL
  rw [← hσ] at h1
  have hβ : 0 < √((L - c) / 2) := Real.sqrt_pos.2 (by linarith)
  have hβ2 : √((L - c) / 2) ^ 2 = (L - c) / 2 := Real.sq_sqrt (by linarith)
  have h2 : ‖σ‖ * (‖μ‖ * √L) = √((L - c) / 2) := by
    rw [← Real.sqrt_sq (show 0 ≤ ‖σ‖ * (‖μ‖ * √L) by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hL0.le, h1]
    congr 1
    field_simp
  refine ⟨h2, ?_⟩
  have hσ0 : ‖σ‖ ≠ 0 := fun h => by
    rw [h, zero_mul] at h2
    exact hβ.ne h2
  have h3 : √L / ‖σ‖ = ‖μ‖ * L / √((L - c) / 2) := by
    rw [← h2]
    have h4 := Real.mul_self_sqrt hL0.le
    have h5 := Real.sqrt_pos.2 hL0
    field_simp
    linarith
  have h4 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL0.ne'
  have h5 : (‖μ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ0.ne'
  have h6 : (√((L - c) / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have h7 : (√((L - c) / 2) : ℂ) ^ 2 = (L - c) / 2 := by exact_mod_cast hβ2
  rw [h3, hσ, ← partsSpinor_smul]
  congr 1
  · push_cast
    field_simp
  · push_cast
    field_simp
    linear_combination (-2) * h7

/-- The derivatives of the section on a compact set. -/
theorem exists_norm_fderiv_le (m n : Fin 3 → ℝ) (w : ℍ[ℝ]) {μ : ℂ} (hμ : μ ≠ 0) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) {K : Set (ℝ × ℂ)} (hK : IsCompact K) {L : ℝ × ℂ → ℝ}
    (hL : L = fun q => √(c q.1 ^ 2 + 4 * ‖acrossField c μ q‖ ^ 2)) (hL0 : ∀ p ∈ K, 0 < L p) :
    ContinuousOn L K ∧ ∃ C, ∀ p ∈ K, DifferentiableAt ℝ (fun q => Real.log (L q)) p ∧
      DifferentiableAt ℝ (fun q => partsSpinor m n w
        (conj (acrossField c μ q) * μ / (‖μ‖ ^ 2 * L q : ℝ))
          (((L q - c q.1) / (2 * ‖μ‖ ^ 2 * L q) : ℝ) * μ)) p ∧
      ‖fderiv ℝ (fun q => Real.log (L q)) p‖ ≤ C ∧
      ‖fderiv ℝ (fun q => partsSpinor m n w (conj (acrossField c μ q) * μ / (‖μ‖ ^ 2 * L q : ℝ))
        (((L q - c q.1) / (2 * ‖μ‖ ^ 2 * L q) : ℝ) * μ)) p‖ ≤ C := by
  have hμ0 := norm_pos_iff.2 hμ
  have hc1 : ContDiff ℝ 1 fun q : ℝ × ℂ => c q.1 := (hc.of_le (by simp)).comp contDiff_fst
  have hW : ContDiff ℝ 1 (acrossField c μ) := by
    have h1 : ContDiff ℝ 1 fun q : ℝ × ℂ => deriv c q.1 :=
      ((contDiff_infty_iff_deriv.1 hc).2.of_le (by simp)).comp contDiff_fst
    have h2 : ContDiff ℝ 1 fun q : ℝ × ℂ => conj q.2 := conjCLE.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ 1 fun q : ℝ × ℂ => q.2.re := reCLM.contDiff.comp contDiff_snd
    exact (contDiff_const.mul h2).add (contDiff_const.mul (ofRealCLM.contDiff.comp (h1.mul h3)))
  have hL1 (p) (hp : p ∈ K) : ContDiffAt ℝ 1 L p := by
    have h1 := hL0 p hp
    rw [hL] at h1 ⊢
    exact ((hc1.pow 2).add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp hW))).contDiffAt.sqrt
      (Real.sqrt_pos.1 h1).ne'
  have hb {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℂ → V}
      (hG : ∀ p ∈ K, ContDiffAt ℝ 1 G p) : ∃ C, ∀ p ∈ K, ‖fderiv ℝ G p‖ ≤ C :=
    hK.exists_bound_of_continuousOn fun p hp =>
      ((hG p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have h1 (p) (hp : p ∈ K) : ContDiffAt ℝ 1 (fun q => Real.log (L q)) p :=
    (hL1 p hp).log (hL0 p hp).ne'
  have h2 (p) (hp : p ∈ K) : ContDiffAt ℝ 1 (fun q => partsSpinor m n w
      (conj (acrossField c μ q) * μ / (‖μ‖ ^ 2 * L q : ℝ))
        (((L q - c q.1) / (2 * ‖μ‖ ^ 2 * L q) : ℝ) * μ)) p := by
    have h3 := hL0 p hp
    refine contDiffAt_partsSpinor ?_ ?_
    · simp only [div_eq_mul_inv]
      exact ((conjCLE.contDiff.comp hW).contDiffAt.mul contDiffAt_const).mul
        ((ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul (hL1 p hp))).inv
          (ofReal_ne_zero.2 (mul_pos (pow_pos hμ0 2) h3).ne'))
    · exact (ofRealCLM.contDiff.contDiffAt.comp p (((hL1 p hp).sub hc1.contDiffAt).div
        (contDiffAt_const.mul (hL1 p hp)) (mul_pos (mul_pos two_pos (pow_pos hμ0 2)) h3).ne')).mul
          contDiffAt_const
  obtain ⟨C₁, hC₁⟩ := hb h1
  obtain ⟨C₂, hC₂⟩ := hb h2
  exact ⟨fun p hp => (hL1 p hp).continuousAt.continuousWithinAt, max C₁ C₂, fun p hp =>
    ⟨(h1 p hp).differentiableAt one_ne_zero, (h2 p hp).differentiableAt one_ne_zero,
      (hC₁ p hp).trans (le_max_left _ _), (hC₂ p hp).trans (le_max_right _ _)⟩⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The explicit field off the ray** is near the solutions on the planes. -/
theorem exists_near_vacuum {g₀ : ℂ → ℝ} (hg₀ : IsProfile (1 / 2) g₀) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ 1 / 8) (hδε : 48 * δ ≤ ε) {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D K : Set (ℝ × ℂ)}
    {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ}
    (hF : IsFlatLine he u v m n w D f μ c F) (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, p.2 = 0 → c p.1 < 0)
    (hK1 : ∀ p ∈ K, ‖acrossField c μ p - μ * conj p.2‖ ≤
      δ * (√(c p.1 ^ 2 + 4 * ‖μ * conj p.2‖ ^ 2) - c p.1)) (Q : ℝ) :
    ∃ ρ₀ : ℝ, ∀ {S : Set (ℝ × ℂ)} {v' d : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ}
      {σ P B : ℝ → Y → ℍ[ℝ]}, IsOpen S → S ⊆ D → IsStart m n w f μ F S v' l σ P B →
      ∀ p ∈ S, p ∈ K → ∀ t, ‖imQ (d t (f p))‖ ≤ Q → ∀ ρ, ρ₀ ≤ ρ →
      ∀ {g : ℂ → ℝ}, IsPotential (1 / 2) (ρ ^ 2 * c p.1) (ρ ^ 2 * μ) g →
        ‖-(1 / 2 : ℝ) • star (vortexForm he u v' g₀ ρ P σ t (f p) + strengthForm e v' l t (f p)) +
          imQ m * lineValue v (realConnection g p.2)‖ ≤ ε * ‖betaSection (ρ ^ 2 * μ) g p.2‖ ∧
        ‖√(l t (f p)) • correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t (f p) -
          partsSpinor m n w (profileSection g p.2) (betaSection (ρ ^ 2 * μ) g p.2)‖ ≤
            ε * ‖betaSection (ρ ^ 2 * μ) g p.2‖ := by
  obtain ⟨C, δ₀, hC⟩ := hg₀.exists_radialBounds (by norm_num)
  have hμ := hF.rate_ne_zero
  have hμ0 := norm_pos_iff.2 hμ
  have hC1 := hC.one_le
  -- the length of the perturbation and that of its main part
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ × ℂ → ℝ,
    L' = fun p => √(c p.1 ^ 2 + 4 * ‖μ * conj p.2‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ → ℝ,
    L = fun p => √(c p.1 ^ 2 + 4 * ‖acrossField c μ p‖ ^ 2) := ⟨_, rfl⟩
  have hcc : Continuous fun p : ℝ × ℂ => c p.1 := hF.contDiff.continuous.comp continuous_fst
  have hL'c : Continuous L' := by
    rw [hL']
    exact ((hcc.pow 2).add (continuous_const.mul ((continuous_const.mul
      (continuous_conj.comp continuous_snd)).norm.pow 2))).sqrt
  have hb (p) (hp : p ∈ K) : 0 < L' p - c p.1 := by
    have h1 := norm_nonneg (μ * conj p.2)
    rw [hL', sub_pos]
    rcases eq_or_ne p.2 0 with h0 | h0
    · exact (hK0 p hp h0).trans_le (Real.sqrt_nonneg _)
    · refine Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ ?_)
      have := norm_pos_iff.2 (mul_ne_zero hμ ((map_ne_zero (starRingEnd ℂ)).2 h0))
      positivity
  obtain ⟨b₀, hb₀, hb₁⟩ : ∃ b₀, 0 < b₀ ∧ ∀ p ∈ K, b₀ ≤ L' p - c p.1 :=
    hK.exists_forall_le' (hL'c.sub hcc).continuousOn hb
  have hcL (p) (hp : p ∈ K) := norm_vacuum_sub_le (b := μ / ‖μ‖) (ε := δ) (c := c p.1)
    (L := L p) (L' := L' p) (W := acrossField c μ p) (Z := μ * conj p.2) (by simp [hμ]) hδ
    (by rw [hL]) (by rw [hL']) (by linarith [hb p hp]) (by rw [hL']; exact hK1 p hp)
  have hL0 (p) (hp : p ∈ K) : 0 < L p := by
    have h1 := (hcL p hp).1
    have h2 := (root_parts (norm_nonneg _) (congrFun hL p)).2.2.2
    linarith [neg_abs_le (c p.1)]
  obtain ⟨hLc, C₁, hC₁⟩ := exists_norm_fderiv_le m n w hμ hF.contDiff hK hL hL0
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ, 1 ≤ Λ ∧ ∀ p ∈ K, √(L p) ≤ Λ ∧ √(L' p) ≤ Λ := by
    obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn hLc.sqrt
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hL'c.sqrt.continuousOn
    exact ⟨max 1 (max a b), le_max_left _ _, fun p hp =>
      ⟨(le_abs_self _).trans ((ha p hp).trans ((le_max_left _ _).trans (le_max_right _ _))),
        (le_abs_self _).trans ((hb p hp).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩⟩
  obtain ⟨β₀, hβ₀, hβ₁⟩ : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ p ∈ K, β₀ ≤ √((L' p - c p.1) / 2) :=
    ⟨√(b₀ / 2), by positivity, fun p hp => Real.sqrt_le_sqrt (by linarith [hb₁ p hp])⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min (1 / 2) (ε / 16) * β₀ / Λ := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨ρ₁, hρ₁, H⟩ := exists_norm_sub_vacua_le hε0 hb₀ hμ0
  obtain ⟨A, hA⟩ : ∃ A, A = Λ * (|Q| * (C + C ^ 2 * ‖μ‖) + C * (4 * ‖μ‖ * Λ / β₀) +
    C ^ 2 * ‖μ‖) + (6 * |C₁| * (4 * ‖μ‖ * Λ / β₀) + 2 * |C₁|) := ⟨_, rfl⟩
  refine ⟨max 1 (max ρ₁ (8 * A / (ε * β₀))),
    fun {S v' d l σ P B} hS hSD h p hp hpK t hd ρ hρ g hg => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ2, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  rw [div_le_iff₀ (by positivity)] at hρ3
  obtain ⟨h1, h2, h3⟩ := H rfl hρ2 hg (congrFun hL' p) (hb₁ p hpK)
  obtain ⟨h4, h5, h6⟩ := hcL p hpK
  obtain ⟨hΛ1, hΛ2⟩ := hΛ p hpK
  have hβp := hβ₁ p hpK
  have hLp := hL0 p hpK
  obtain ⟨k1, k2, k3, k4⟩ := hC₁ p hpK
  -- the size of the solutions on the planes
  obtain ⟨R, hR⟩ : ∃ R, R = ρ * √((L' p - c p.1) / 2) := ⟨_, rfl⟩
  have hρR : ρ * β₀ ≤ R := by
    rw [hR]
    exact mul_le_mul_of_nonneg_left hβp hρ0.le
  have hR0 : 0 < R := (mul_pos hρ0 hβ₀).trans_le hρR
  have h7 : ε' * ρ * √(L' p) ≤ min (1 / 2) (ε / 16) * R := by
    have h8 := mul_le_mul_of_nonneg_left hΛ2 (show 0 ≤ ε' * ρ by positivity)
    have h9 : ε' * ρ * Λ = min (1 / 2) (ε / 16) * (ρ * β₀) := by
      rw [hε']
      field_simp
    rw [h9] at h8
    exact h8.trans (mul_le_mul_of_nonneg_left hρR (by positivity))
  have h8 : ε' * ρ * √(L' p) ≤ ε / 16 * R :=
    h7.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le)
  have h9 : R / 2 ≤ ‖betaSection (ρ ^ 2 * μ) g p.2‖ := by
    have h10 := h7.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le)
    have h11 : ‖(ρ : ℂ) * (√((L' p - c p.1) / 2) * (μ / ‖μ‖))‖ = R := by
      have h12 : ‖μ / (‖μ‖ : ℂ)‖ = 1 := by simp [hμ]
      rw [norm_mul, norm_mul, h12, mul_one, norm_real, norm_real, Real.norm_of_nonneg hρ0.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hR]
    have h12 := norm_sub_norm_le ((ρ : ℂ) * (√((L' p - c p.1) / 2) * (μ / ‖μ‖)))
      (betaSection (ρ ^ 2 * μ) g p.2)
    rw [norm_sub_rev, h11] at h12
    linarith
  have hAR : A ≤ ε / 8 * R := by
    have h10 := mul_le_mul_of_nonneg_left hρR hε.le
    linarith
  -- the data near the point
  have hev : ∀ᶠ q in 𝓝 p, ∀ s, l s (f q) = L q ∧ σ s (f q) =
      partsSpinor m n w (conj (acrossField c μ q) * μ / (‖μ‖ ^ 2 * L q : ℝ))
        (((L q - c q.1) / (2 * ‖μ‖ ^ 2 * L q) : ℝ) * μ) ∧
      B s (f q) = partsSpinor m n w (-(2 * conj (acrossField c μ q) * μ / L q))
        (((L q + c q.1) / L q : ℝ) * μ) := by
    filter_upwards [hS.mem_nhds hp] with q hq s
    obtain ⟨h10, h11, h12⟩ := hF.parts_eq (hSD hq) (h.pos s q hq) (h.field_eq s q hq)
      (h.dotProduct_eq s q hq) (congrFun hL q)
    exact ⟨h10, (h.section_eq s q hq).trans h11, (h.correction_eq s q hq).trans h12⟩
  obtain ⟨h10, h11, h12⟩ := hev.self_of_nhds t
  have hv1 := h.dotProduct_eq t p hp
  have hL2 : L p ^ 2 = c p.1 ^ 2 + 4 * ‖acrossField c μ p‖ ^ 2 := by
    rw [congrFun hL p, Real.sq_sqrt (by positivity)]
  obtain ⟨h13, h14⟩ := smul_section_eq hF.isFlatFrame hμ hLp h4 hL2 h11
  have hB : ‖B t (f p)‖ ≤ 2 * ‖μ‖ := by
    rw [h12]
    exact norm_correction_sq hF.isFlatFrame hLp hL2
  have h15 : 0 < ‖σ t (f p)‖ ∧ 1 / ‖σ t (f p)‖ ≤ 4 * ‖μ‖ * Λ / β₀ := by
    have h16 : β₀ / 4 ≤ ‖σ t (f p)‖ * (‖μ‖ * Λ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛ1 hμ0.le)
        (norm_nonneg _))
      rw [h13]
      have h17 := mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg ((L' p - c p.1) / 2))
      linarith [(abs_le.1 h6).1]
    have h17 : 0 < ‖σ t (f p)‖ := pos_of_mul_pos_left ((by positivity : 0 < β₀ / 4).trans_le h16)
      (by positivity)
    refine ⟨h17, ?_⟩
    rw [div_le_div_iff₀ h17 hβ₀]
    linarith
  obtain ⟨h16, h17⟩ := h15
  have h18 (x : ℝ) (hx : 0 ≤ x) : x / ‖σ t (f p)‖ ≤ x * (4 * ‖μ‖ * Λ / β₀) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left h17 hx
  have hC0 := abs_nonneg C₁
  have hQ : |Q| = Q := abs_of_nonneg ((norm_nonneg _).trans hd)
  have hX : 0 ≤ 4 * ‖μ‖ * Λ / β₀ := by positivity
  have hσ := hev.mono fun q hq s => (hq s).2.1
  constructor
  · have h19 : ‖vortexForm he u v' g₀ ρ P σ t (f p)‖ ≤ 12 * |C₁| * (4 * ‖μ‖ * Λ / β₀) := by
      have k5 := hF.isFlatRegion.mdifferentiableAt_of_steady (he := he) (hSD hp) hσ k2 t
      obtain ⟨k6, k7⟩ := sq_mul_slope_mem hg₀ (by norm_num) hC (mul_pos hρ0 h16).le
      have k8 := hF.isFlatRegion.norm_vacuumForm_le (he := he) (u := u) (t := t) (hSD hp)
        hF.direction_eq hF.isFlatFrame.spinorDirection hv1 hσ k2
        (by rw [← h11]; exact norm_pos_iff.1 h16)
      rw [← h11] at k8
      rw [vortexForm_eq_smul hg₀ hρ0 k5 (norm_pos_iff.1 h16) (h.form_eq t p hp), norm_smul,
        Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans
        (k8.trans ((h18 _ (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hX)))
      linarith [le_abs_self C₁]
    have h20 : ‖strengthForm e v' l t (f p)‖ ≤ 3 * |C₁| := by
      have k5 := hF.isFlatRegion.norm_strengthForm_le (he := he) (t := t) (hSD hp) hv1
        (hev.mono fun q hq s => (hq s).1) k1
      linarith [le_abs_self C₁]
    refine (norm_add_le _ _).trans ?_
    rw [norm_imQ_mul_lineValue hF.isFlatFrame, norm_smul, norm_star, norm_neg,
      Real.norm_of_nonneg (by norm_num)]
    have h21 := norm_add_le (vortexForm he u v' g₀ ρ P σ t (f p)) (strengthForm e v' l t (f p))
    have h22 : 6 * |C₁| * (4 * ‖μ‖ * Λ / β₀) + 2 * |C₁| ≤ A := by
      rw [hA]
      exact le_add_of_nonneg_left (by positivity)
    linarith [mul_le_mul_of_nonneg_left h9 hε.le, mul_pos hε hR0]
  · have h19 := norm_correctedSpinor_sub_le (σ := σ) hC hρ1 hB hv1 hd
    have h20 := norm_vortexSpinor_sub_le hC hρ0 (norm_pos_iff.1 h16) hB
    have h21 : √(l t (f p)) •
        correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t (f p) -
          partsSpinor m n w (profileSection g p.2) (betaSection (ρ ^ 2 * μ) g p.2) =
        √(L p) • (correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t (f p) -
            vortexSpinor (1 / 2) g₀ ρ σ B t (f p) +
          (vortexSpinor (1 / 2) g₀ ρ σ B t (f p) - (ρ / ‖σ t (f p)‖) • σ t (f p))) +
        ρ • ((√(L p) / ‖σ t (f p)‖) • σ t (f p) - partsSpinor m n w
          (conj (μ * conj p.2) * (μ / ‖μ‖) / √((L' p - c p.1) / 2))
            (√((L' p - c p.1) / 2) * (μ / ‖μ‖))) -
        partsSpinor m n w (profileSection g p.2 -
            ρ * (conj (μ * conj p.2) * (μ / ‖μ‖) / √((L' p - c p.1) / 2)))
          (betaSection (ρ ^ 2 * μ) g p.2 - ρ * (√((L' p - c p.1) / 2) * (μ / ‖μ‖))) := by
      rw [h10, partsSpinor_sub, partsSpinor_smul]
      module
    have h22 : √(L p) * (Q * (C + C ^ 2 * ‖μ‖) / ρ + (C / ‖σ t (f p)‖ + C ^ 2 * ‖μ‖)) ≤ A := by
      have h23 : Q * (C + C ^ 2 * ‖μ‖) / ρ ≤ |Q| * (C + C ^ 2 * ‖μ‖) := by
        rw [hQ]
        exact div_le_self (mul_nonneg (hQ ▸ abs_nonneg Q) (by positivity)) hρ1
      rw [hA]
      refine le_add_of_le_of_nonneg (mul_le_mul hΛ1 ?_ ?_ (by positivity)) (by positivity)
      · linarith [h18 C hC.nonneg]
      · exact add_nonneg ((norm_nonneg _).trans h19) ((norm_nonneg _).trans h20)
    rw [h21, h14, ← partsSpinor_sub]
    refine (norm_sub_le_of_le (norm_add_le_of_le ?_ ?_)
      ((norm_partsSpinor_le hF.isFlatFrame _ _).trans (add_le_add h1 h2))).trans
        (?_ : A + 12 * δ * R + _ ≤ _)
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (norm_add_le_of_le h19 h20) (Real.sqrt_nonneg _)).trans h22
    · have h23 : ‖(√((L p - c p.1) / 2) : ℂ) * (μ / ‖μ‖) - √((L' p - c p.1) / 2) * (μ / ‖μ‖)‖ ≤
          6 * δ * √((L' p - c p.1) / 2) := by
        have h24 : ‖μ / (‖μ‖ : ℂ)‖ = 1 := by simp [hμ]
        rwa [← sub_mul, norm_mul, h24, mul_one, ← ofReal_sub, norm_real]
      have h24 := (norm_partsSpinor_le hF.isFlatFrame _ _).trans (add_le_add h5 h23)
      rw [norm_smul, Real.norm_of_nonneg hρ0.le, hR]
      linarith [mul_le_mul_of_nonneg_left h24 hρ0.le]
    · have h23 := mul_le_mul_of_nonneg_right hδε hR0.le
      linarith [mul_le_mul_of_nonneg_left h9 hε.le, mul_pos hε hR0]

end SeibergWitten.ZeroLine
