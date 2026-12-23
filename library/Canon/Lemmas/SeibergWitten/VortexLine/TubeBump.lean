/-
Cut-off functions of small tubes about closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.OperatorBound
import Canon.Lemmas.SeibergWitten.VortexLine.TubeJets
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexLine.TubeBump.Basic

/-!
# Cut-off functions of small tubes

In a linear tube there are functions which are one at distance at most `r` from the orbit, vanish at
distance `2 r`, and have derivatives of order `r⁻¹`.

## Main definition

* `SeibergWitten.VortexLine.LinearTube.bump`: these functions.

## Main results

* `SeibergWitten.VortexLine.LinearTube.exists_norm_frameDeriv_bump_le`: the derivatives.
* `SeibergWitten.VortexLine.LinearTube.sq_mul_meanNorm_sq`: the square mean of a field on a tube.
-/

open Complex Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (meanNorm meanNorm_add_le meanNorm_le_mul meanNorm_sq)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) {r : ℝ} {p : ℝ × ℂ} {y : Y}

/-- A function equal to one at distance at most `r` from the orbit that vanishes at distance
`2 r`. -/
def bump (r : ℝ) : Y → ℝ :=
  T.extend fun p => T.cutoff ((T.radius / (3 * r) : ℝ) * p.2)

theorem bump_apply (hp : ‖p.2‖ < T.radius) :
    T.bump r (T p) = T.cutoff ((T.radius / (3 * r) : ℝ) * p.2) :=
  T.extend_apply (fun _ _ => rfl) hp

theorem bump_mem_Icc (y : Y) : T.bump r y ∈ Set.Icc 0 1 := by
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    rw [T.bump_apply hp]
    exact T.cutoff_mem_Icc _
  · rw [bump, T.extend_eq_zero hy]
    exact ⟨le_rfl, zero_le_one⟩

theorem norm_bump_argument (hr : 0 < r) (z : ℂ) :
    ‖((T.radius / (3 * r) : ℝ) : ℂ) * z‖ = T.radius / 3 * (‖z‖ / r) := by
  have h := T.radius_pos
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem bump_eq_one (hr : 0 < r) (hr' : r ≤ T.radius) (hy : y ∈ T.image r) : T.bump r y = 1 := by
  obtain ⟨p, hp, rfl⟩ := hy
  have hp' : ‖p.2‖ < r := hp
  rw [T.bump_apply (hp'.trans_le hr'), T.cutoff_eq_one]
  rw [T.norm_bump_argument hr]
  exact mul_le_of_le_one_right (by linarith [T.radius_pos]) ((div_le_one hr).2 hp'.le)

theorem cutoff_bump_eq_zero (hr : 0 < r) {z : ℂ} (hz : 2 * r ≤ ‖z‖) :
    T.cutoff ((T.radius / (3 * r) : ℝ) * z) = 0 := by
  refine T.cutoff_eq_zero ?_
  rw [T.norm_bump_argument hr]
  have h : 2 ≤ ‖z‖ / r := (le_div_iff₀ hr).2 hz
  nlinarith [T.radius_pos]

theorem bump_eq_zero (hr : 0 < r) (hy : y ∉ T.image (2 * r)) : T.bump r y = 0 := by
  by_cases hy' : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy'
    rw [T.bump_apply hp, T.cutoff_bump_eq_zero hr (not_lt.1 fun h => hy ⟨p, h, rfl⟩)]
  · exact T.extend_eq_zero hy'

theorem contDiff_bump_coordinate (r : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => T.cutoff ((T.radius / (3 * r) : ℝ) * p.2) :=
  T.contDiff_cutoff.comp (contDiff_const.mul contDiff_snd)

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
include he

theorem contMDiff_bump (hr : 0 < r) (hr' : 2 * r < T.radius) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (T.bump r) :=
  T.contMDiff_extend he (T.contDiff_bump_coordinate r) (fun _ _ => rfl) hr' fun _ hp =>
    T.cutoff_bump_eq_zero hr hp

/-- **The derivatives of the cut-off function of a small tube.** -/
theorem exists_norm_frameDeriv_bump_le : ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → 2 * r < T.radius → ∀ k y,
    ‖frameDeriv e k (T.bump r) y‖ ≤ C / r := by
  have hT := T.radius_pos
  obtain ⟨B, hB⟩ := T.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).2
  obtain ⟨C, hC⟩ := (T.contDiff_cutoff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) (.intro (isCompact_closedBall 0 T.radius) fun z hz =>
      T.cutoff_eq_zero (by
        have := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
        linarith)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hF : ∀ k (p : ℝ × ℂ), ‖p.2‖ < T.radius → ‖(T.field k p).2‖ ≤ 1 + 2 * B * T.radius :=
    fun k p hp => by
    have h1 := norm_flow_le (hB p.1).1 (hB p.1).2 hp.le
    have h2 : 0 ≤ 2 * B * T.radius := by positivity
    fin_cases k
    · exact h1.trans (by linarith)
    · simpa [field] using h2
    · simpa [field] using h2
  refine ⟨C * (T.radius / 3) * (1 + 2 * B * T.radius), by positivity, fun r hr hr' k y => ?_⟩
  rw [bump, frameDeriv_extend he (T.contDiff_bump_coordinate r) (fun _ _ => rfl) hr' fun _ hp =>
    T.cutoff_bump_eq_zero hr hp]
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ < T.radius := hp
    rw [T.extend_apply (fderiv_field_add (fun _ _ => rfl) k) hp']
    have h1 := (T.contDiff_cutoff.differentiable (by simp)
      ((T.radius / (3 * r) : ℝ) * p.2)).hasFDerivAt.comp p
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul ((T.radius / (3 * r) : ℝ) : ℂ))
    have h2 : fderiv ℝ (fun p : ℝ × ℂ => T.cutoff ((T.radius / (3 * r) : ℝ) * p.2)) p
        (T.field k p) = fderiv ℝ T.cutoff ((T.radius / (3 * r) : ℝ) * p.2)
          ((T.radius / (3 * r) : ℝ) * (T.field k p).2) :=
      congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L (T.field k p)) h1.fderiv
    rw [h2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [T.norm_bump_argument hr]
    have h3 : T.radius / 3 * (‖(T.field k p).2‖ / r) ≤
        T.radius / 3 * ((1 + 2 * B * T.radius) / r) := by
      have := hF k p hp'
      gcongr
    refine (mul_le_mul (hC _) h3 (by positivity) hC0).trans_eq ?_
    ring
  · rw [T.extend_eq_zero hy, norm_zero]
    positivity

section Mean

variable {W : Type*} [NormedAddCommGroup W] {f : ℝ × ℂ → W} {d : ℝ}

omit he [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- The sum of a field on the manifold and a field on the tube in the coordinates of the tube. -/
theorem pull_add_extend {L : Y → W} (hl : ∀ t z, f (t + T.period, z) = f (t, z))
    (hd : d ≤ T.radius) (h0 : ∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → f p = 0) (p : ℝ × ℂ) :
    T.pull (fun y => L y + T.extend f y) p = T.pull L p + f p := by
  rcases lt_or_ge ‖p.2‖ T.radius with h | h
  · rw [T.pull_apply h, T.pull_apply h, T.extend_apply hl h]
  · rw [h0 p (hd.trans h), add_zero, T.pull_of_not_lt h.not_gt, T.pull_of_not_lt h.not_gt]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
/-- The square mean of a difference. -/
theorem _root_.SeibergWitten.VortexLine.meanNorm_sub_le {f g : Y → W} (hf : Continuous f)
    (hg : Continuous g) : meanNorm e (fun y => f y - g y) ≤ meanNorm e f + meanNorm e g := by
  have h := meanNorm_le_mul he hg zero_le_one (f := -g) fun y => by simp
  simp only [sub_eq_add_neg]
  exact (meanNorm_add_le he hf hg.neg).trans (add_le_add le_rfl (h.trans_eq (one_mul _)))

/-- The square mean of a field in the coordinates of the tube, in lengths `ρ⁻¹`. -/
theorem sq_mul_meanNorm_sq {f : Y → W} (hf : Continuous f) (h0 : ∀ y ∉ T.image T.radius, f y = 0)
    (ρ : ℝ) : ρ ^ 2 * meanNorm e f ^ 2 =
      ∫ t in 0..T.period, ∫ z : ℂ, ‖T.pull f (t, z / ρ)‖ ^ 2 := by
  have h1 := T.sq_mul_integral_eq he (f := fun y => ‖f y‖ ^ 2) (hf.norm.pow 2)
    (fun y hy => by simp [h0 y hy]) ρ
  simp only [T.pull_comp (f := f) (φ := fun v => ‖v‖ ^ 2) (by simp)] at h1
  rw [meanNorm_sq he hf, h1]

/-- The square mean of a zero mode away from the orbit. -/
theorem meanNorm_smul_firstField_sq_le {κ ρ R : ℝ} {q α : ℂ → ℂ}
    {f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {a : ℂ → ℝ} (hf : IsModePath κ q α f)
    (hfl : ∀ t, f (t + T.period) = f t) (hρ : 0 < ρ) (hac : Continuous a) (ha : ∀ z, |a z| ≤ 1)
    (ha0 : ∀ z, ‖z‖ < R / ρ → a z = 0) :
    Continuous (T.extend fun p => a p.2 • T.firstField ρ f p) ∧
      meanNorm e (T.extend fun p => a p.2 • T.firstField ρ f p) ^ 2 ≤
        outerPart κ q α R * ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2 := by
  have h1 : Continuous fun p : ℝ × ℂ => a p.2 • T.firstField ρ f p :=
    (hac.comp continuous_snd).smul (T.continuous_firstField hf.continuous)
  have h2 : 2 * T.radius / 3 < T.radius := by linarith [T.radius_pos]
  have h3 : ∀ p : ℝ × ℂ, 2 * T.radius / 3 ≤ ‖p.2‖ → a p.2 • T.firstField ρ f p = 0 :=
    fun p hp => by rw [T.firstField_eq_zero hp, smul_zero]
  have h4 : ∀ t z, a (t + T.period, z).2 • T.firstField ρ f (t + T.period, z) =
      a (t, z).2 • T.firstField ρ f (t, z) := fun t z => by rw [T.firstField_add_period hfl]
  have h5 := T.continuous_extend he h1 h4 h2 h3
  refine ⟨h5, ?_⟩
  have h6 := T.sq_mul_meanNorm_sq he h5 (fun y hy => T.extend_eq_zero hy) 1
  have h7 := T.pull_add_extend (L := fun _ => 0) h4 h2.le h3
  simp only [zero_add] at h7
  have h8 : ∀ p, T.pull (fun _ : Y => (0 : SpinorPair)) p = 0 := fun p =>
    T.pull_comp (f := fun _ : Y => (0 : SpinorPair)) (φ := fun _ => (0 : SpinorPair)) rfl p
  simp only [one_pow, one_mul, ofReal_one, div_one, h7, h8, zero_add] at h6
  rw [h6, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le T.period_pos.le,
    intervalIntegral.integral_of_le T.period_pos.le]
  exact integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun z => sq_nonneg _)
    ((hf.continuous_integral.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun t => T.integral_norm_smul_firstField_sq_le (hf.mem_zeroModes t) hρ ha ha0)

end Mean

end SeibergWitten.VortexLine.LinearTube
