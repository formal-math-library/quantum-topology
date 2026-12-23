/-
The gauge of the radial vortex in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.InnerGauge

/-!
# The gauge of the radial vortex in a tube

A solution in a tube whose section has nearly the norm of a radial vortex `z ^ k exp g` is near the
vortex after a change of gauge. Far from the origin of the discs the section then has the phase of
`z ^ k`.

## Main result

* `SeibergWitten.VortexLine.exists_forall_gauge`
-/

open Complex Set SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ d t : ℝ} {k : ℕ} {g : ℂ → ℝ} {P : ℂ → ℂ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ}
  {q α b : ℝ → ℂ → ℂ} {z : ℂ}

/-- The phase that is the inner gauge where `χ` is one and the outer gauge where it is zero. -/
def tubeGauge (k : ℕ) (χ : ℂ → ℝ) (q α : ℝ → ℂ → ℂ) (p : ℝ × ℂ) : ℂ :=
  ((1 - χ p.2) * outerGauge k α p + χ p.2 * innerGauge q α p) /
    ‖(1 - χ p.2) * outerGauge k α p + χ p.2 * innerGauge q α p‖

private theorem tubeGauge_of_eq_one {χ : ℂ → ℝ} (hχ : χ z = 1) (h0 : α t 1 ≠ 0) :
    tubeGauge k χ q α (t, z) = innerGauge q α (t, z) := by
  rw [tubeGauge, hχ, ofReal_one, sub_self, zero_mul, zero_add, one_mul, (norm_innerGauge h0).1,
    ofReal_one, div_one]

private theorem tubeGauge_of_eq_zero {χ : ℂ → ℝ} (hχ : χ z = 0) (h0 : α t z ≠ 0) (hz : z ≠ 0) :
    tubeGauge k χ q α (t, z) = outerGauge k α (t, z) := by
  rw [tubeGauge, hχ, ofReal_zero, sub_zero, zero_mul, add_zero, one_mul, (norm_outerGauge h0 hz).1,
    ofReal_one, div_one]

/-- In the outer gauge the section is as near the radial vortex as its norm. -/
private theorem norm_outerGauge_mul_sub (hP : ∀ z, P z = z ^ k * Real.exp (g z)) (h0 : α t z ≠ 0)
    (hz : z ≠ 0) : ‖outerGauge k α (t, z) * α t z - P z‖ = |‖α t z‖ - ‖P z‖| := by
  have h1 : P z = ‖P z‖ * (z / ‖z‖) ^ k := by
    have h2 : (‖z‖ : ℂ) ^ k ≠ 0 := pow_ne_zero k (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
    rw [hP, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, div_pow]
    push_cast
    field_simp
  have h2 : ‖(z / ‖z‖) ^ k‖ = 1 := by
    rw [norm_pow, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz), one_pow]
  rw [(norm_outerGauge h0 hz).2, h1, ← sub_mul, norm_mul, h2, mul_one, ← ofReal_sub, norm_real,
    ← h1, Real.norm_eq_abs]

/-- The gauge is periodic. -/
private theorem tubeGauge_add {l : ℝ} (hd : 1 < d) (hz : ‖z‖ < d)
    (hq : ∀ t z, ‖z‖ < d → q (t + l) z = q t z ∧ α (t + l) z = α t z) (χ : ℂ → ℝ) (t : ℝ) :
    tubeGauge k χ q α (t + l, z) = tubeGauge k χ q α (t, z) := by
  have h1 {w : ℂ} (hw : ‖w‖ < d) : rayIntegral q (t + l) w = rayIntegral q t w := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    simp only [(hq t _ (norm_mul_lt hr hw)).1]
  have h2 : ‖(1 : ℂ)‖ < d := by simpa using hd
  simp only [tubeGauge, innerGauge, outerGauge, h1 hz, h1 h2, (hq t z hz).2, (hq t 1 h2).2]

/-- **The gauge of the radial vortex**: a solution whose spinor has nearly the norm of the radial
vortex is near it after a change of gauge, in which the phase of the spinor is that of `z ^ k` far
from the orbit. -/
theorem exists_forall_gauge (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (hv : IsVortex κ (realConnection g) fun z => z ^ k * Real.exp (g z)) (K : ℝ) {l : ℝ}
    (hl : 0 < l) {ν : ℝ → ℝ} {μ : ℝ → ℂ} (hν : Continuous ν) (hμ : Continuous μ)
    (hνl : ∀ t, ν (t + l) = ν t) (hμl : ∀ t, μ (t + l) = μ t) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ ε ρ₀ : ℝ, 0 < ε ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ s q α b,
      IsTubeSolution κ K ρ (2 * η * ρ) ν μ s q α b →
      (∀ t z, ‖z‖ < 2 * η * ρ → s (t + l) z = s t z ∧ q (t + l) z = q t z ∧ α (t + l) z = α t z) →
      (∀ t z, ‖z‖ < 2 * η * ρ → |‖α t z‖ - ‖z‖ ^ k * Real.exp (g z)| ≤ ε) →
      ∃ c : ℝ → ℂ → ℂ, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => c p.1 p.2) {p | ‖p.2‖ < 2 * η * ρ} ∧
        (∀ t z, c (t + l) z = c t z) ∧ ∀ t z, ‖z‖ < 2 * η * ρ → ‖c t z‖ = 1 ∧
          (η * ρ ≤ ‖z‖ → c t z * α t z = ‖α t z‖ * (z / ‖z‖) ^ k) ∧
          ‖c t z * α t z - z ^ k * Real.exp (g z)‖ ≤ δ ∧
          ‖q t z - 2 * I * conj (c t z) * wirtingerBar (c t) z - realConnection g z‖ ≤ δ ∧
          ‖s t z - I * conj (c t z) * (deriv (fun t' => c t' z) t +
            fderiv ℝ (c t) z (flow (ν t) (μ t) z))‖ ≤ δ * ρ := by
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, ∀ z, P z = z ^ k * Real.exp (g z) := ⟨_, fun _ => rfl⟩
  have hPn (z : ℂ) : ‖P z‖ = ‖z‖ ^ k * Real.exp (g z) := by
    rw [hP, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [← hP, ← hPn] at hv ⊢
  rcases lt_or_ge K 0 with hK | hK
  · refine ⟨1, 1, one_pos, one_pos, fun ρ hρ s q α b h => absurd ((norm_nonneg _).trans
      (h.norm_second_deriv_le 0 0 ?_).1) hK.not_ge⟩
    rw [norm_zero]
    positivity
  obtain ⟨N, hN⟩ : ∃ N, ∀ t, ‖ν t‖ + ‖μ t‖ ≤ N := by
    have h1 : Function.Periodic (fun t => ‖ν t‖ + ‖μ t‖) l := fun t => by simp only [hνl, hμl]
    obtain ⟨N, hN⟩ := (h1.compact_of_continuous hl.ne' (hν.norm.add hμ.norm)).bddAbove
    exact ⟨N, fun t => hN (mem_range_self t)⟩
  obtain ⟨R, ε₂, ρ₂, hR, hε₂, h₂⟩ := exists_forall_outerGauge hκ hv hP hK (δ := δ / 8)
    (by positivity)
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, by positivity, lt_add_one R⟩
  obtain ⟨L, hL⟩ : ∃ L, ∀ z, ‖fderiv ℝ χ z‖ ≤ L :=
    (χ.contDiff.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set τ : ℝ := min (1 / 8) (δ / (32 * (L + 1))) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨ε₁, ρ₁, C, hε₁, h₁⟩ := exists_forall_innerGauge hκ hg hv hP hK (R := R + 1) (δ := τ)
    (by linarith) hτ0
  have hN0 : 0 ≤ N := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hN 0)
  set B : ℝ := |C| * (1 + N) + (2 * K + k * N) with hB
  have hB0 : 0 ≤ B := by positivity
  set D : ℝ := 2 * (B + L * (N * (R + 1))) with hD
  refine ⟨min (min ε₁ ε₂) τ, max (max ρ₁ ρ₂) (max ((R + 4) / η) (max (D / δ) 1)), by positivity,
    by positivity, fun ρ hρ s q α b h hper hα => ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4, -⟩ : (ρ₁ ≤ ρ ∧ ρ₂ ≤ ρ) ∧ R + 4 ≤ η * ρ ∧ D ≤ δ * ρ ∧ 1 ≤ ρ := by
    simp only [max_le_iff, div_le_iff₀' hη, div_le_iff₀' hδ] at hρ
    exact hρ
  set d : ℝ := 2 * η * ρ with hd
  replace h₁ := h₁ ρ hρ1 d ν μ s q α b (by linarith) h fun t z hz =>
    (hα t z hz).trans ((min_le_left _ _).trans (min_le_left _ _))
  replace h₂ := h₂ ρ hρ2 d ν μ s q α b h fun t z hz =>
    (hα t z hz).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd1 : 1 < d := by linarith
  have hτ1 : τ ≤ 1 / 8 := min_le_left _ _
  have hLτ : 0 ≤ L * τ := by positivity
  have hτ2 : 32 * τ + 32 * (L * τ) ≤ δ := by
    have h3 := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 8) (δ / (32 * (L + 1))))
    linarith
  have hB1 (t : ℝ) : C * (1 + ‖ν t‖ + ‖μ t‖) ≤ B := by
    have h3 : C * (1 + ‖ν t‖ + ‖μ t‖) ≤ |C| * (1 + N) :=
      mul_le_mul (le_abs_self C) (by linarith [hN t]) (by positivity) (abs_nonneg C)
    have h4 : 0 ≤ k * N := by positivity
    linarith
  have hB2 (t : ℝ) : 2 * K + k * (‖ν t‖ + ‖μ t‖) ≤ B := by
    have h3 : 0 ≤ |C| * (1 + N) := by positivity
    linarith [mul_le_mul_of_nonneg_left (hN t) k.cast_nonneg]
  have hBρ : B ≤ δ * ρ := by
    have h3 : 0 ≤ L * (N * (R + 1)) := by positivity
    linarith
  have hε (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) : |‖α t z‖ - ‖P z‖| ≤ τ :=
    (hα t z hz).trans (min_le_right _ _)
  have key (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) :
      ‖tubeGauge k χ q α (t, z) * α t z - P z‖ ≤ δ ∧
        IsVortexGauge g ν μ s q (δ / 2) (δ * ρ) (tubeGauge k χ q α) t z := by
    rcases lt_or_ge ‖z‖ R with hzR | hzR
    · have h3 : tubeGauge k χ q α =ᶠ[𝓝 (t, z)] innerGauge q α := by
        filter_upwards [(continuous_snd.norm.continuousAt (x := (t, z))).eventually_lt_const hzR]
          with p hp
        exact tubeGauge_of_eq_one (χ.one_of_mem_closedBall (by simpa using hp.le)) (h₁ p.1).1
      obtain ⟨h4, h5⟩ := (h₁ t).2 z (by linarith)
      rw [h3.eq_of_nhds]
      exact ⟨h4.trans (by linarith), (h5.mono (by linarith)
        ((hB1 t).trans hBρ)).congr_of_eventuallyEq h3⟩
    obtain ⟨h4, h5⟩ := h₂ t z hzR hz
    have hα0 : α t z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h6 := (norm_outerGauge_mul_sub hP hα0 hz0).trans_le (hε t z hz)
    rcases lt_or_ge (R + 1) ‖z‖ with hzR' | hzR'
    · have h3 : tubeGauge k χ q α =ᶠ[𝓝 (t, z)] outerGauge k α := by
        filter_upwards [(continuous_snd.norm.continuousAt (x := (t, z))).eventually_const_lt hzR',
          (continuous_snd.norm.continuousAt (x := (t, z))).eventually_lt_const hz] with p hp hp'
        refine tubeGauge_of_eq_zero (χ.zero_of_le_dist (by simpa using hp.le)) ?_ ?_
        · exact norm_pos_iff.1 (by linarith [(h₂ p.1 p.2 (by linarith) hp').1])
        · exact norm_pos_iff.1 (by linarith)
      rw [h3.eq_of_nhds]
      exact ⟨h6.trans (by linarith), (h5.mono (by linarith)
        ((hB2 t).trans hBρ)).congr_of_eventuallyEq h3⟩
    obtain ⟨h7, h8⟩ := (h₁ t).2 z hzR'
    have hc : ‖outerGauge k α (t, z) - innerGauge q α (t, z)‖ ≤ 4 * τ := by
      have h9 : (outerGauge k α (t, z) - innerGauge q α (t, z)) * α t z =
          (outerGauge k α (t, z) * α t z - P z) -
            (innerGauge q α (t, z) * α t z - P z) := by ring
      have h10 := (congrArg norm h9).trans_le ((norm_sub_le _ _).trans (add_le_add h6 h7))
      rw [norm_mul] at h10
      linarith [mul_le_mul_of_nonneg_left h4
        (norm_nonneg (outerGauge k α (t, z) - innerGauge q α (t, z)))]
    have h9 := (h5.mono le_rfl (hB2 t)).glue (h8.mono (by linarith) (hB1 t)) χ.contDiff χ.nonneg
      χ.le_one hc (by linarith) (hL z)
    refine ⟨?_, h9.mono (by linarith) ?_⟩
    · have h10 : ‖tubeGauge k χ q α (t, z) - outerGauge k α (t, z)‖ ≤ 2 * (4 * τ) :=
        norm_glue_sub_le h5.norm_eq_one χ.nonneg χ.le_one hc fun h10 => by
          simpa [h10] using h9.norm_eq_one
      have h11 : tubeGauge k χ q α (t, z) * α t z - P z =
          (tubeGauge k χ q α (t, z) - outerGauge k α (t, z)) * α t z +
            (outerGauge k α (t, z) * α t z - P z) := by ring
      have h12 : ‖α t z‖ ≤ 2 := by
        linarith [(abs_le.1 (hε t z hz)).2, hv.norm_le_one z]
      rw [h11]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      linarith [mul_le_mul h10 h12 (norm_nonneg _) (by positivity)]
    · have h10 : ‖flow (ν t) (μ t) z‖ ≤ N * (R + 1) := (norm_flow_le_mul_norm _ _ _).trans
        (mul_le_mul (hN t) hzR' (norm_nonneg _) hN0)
      have h11 : L * ‖flow (ν t) (μ t) z‖ * (4 * τ) ≤ L * (N * (R + 1)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h10 hL0) (by linarith) (by positivity) (by positivity)
      linarith
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ → ℂ → ℂ, (∀ t z, ‖z‖ < d → c t z = tubeGauge k χ q α (t, z)) ∧
      ∀ t z, d ≤ ‖z‖ → c t z = 0 :=
    ⟨fun t z => if ‖z‖ < d then tubeGauge k χ q α (t, z) else 0, fun t z hz => if_pos hz,
      fun t z hz => if_neg hz.not_gt⟩
  refine ⟨c, ContDiffOn.congr (fun p hp => (key p.1 p.2 hp).2.contDiffAt.contDiffWithinAt)
    fun p hp => hc p.1 p.2 hp, fun t z => ?_, fun t z hz => ?_⟩
  · rcases lt_or_ge ‖z‖ d with hz | hz
    · rw [hc _ _ hz, hc _ _ hz, tubeGauge_add hd1 hz (fun t z hz => (hper t z hz).2)]
    · rw [hc' _ _ hz, hc' _ _ hz]
  · obtain ⟨h3, h4⟩ := key t z hz
    have h5 : (fun p : ℝ × ℂ => c p.1 p.2) =ᶠ[𝓝 (t, z)] tubeGauge k χ q α := by
      filter_upwards [(continuous_snd.norm.continuousAt (x := (t, z))).eventually_lt_const hz]
        with p hp using hc p.1 p.2 hp
    replace h4 := h4.congr_of_eventuallyEq h5
    refine ⟨h4.norm_eq_one, fun h6 => ?_, by rwa [hc t z hz], h4.norm_plane_le.trans_eq (by ring),
      h4.norm_line_le⟩
    have h7 := (h₂ t z (by linarith) hz).1
    have hα0 : α t z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [hc t z hz, tubeGauge_of_eq_zero (χ.zero_of_le_dist (by simpa using by linarith)) hα0 hz0,
      (norm_outerGauge hα0 hz0).2]

end SeibergWitten.VortexLine
