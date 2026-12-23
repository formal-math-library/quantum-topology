import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Squeezing a bounded interval onto a shorter one that it contains

For a segment `[0, T]` inside `[-T, 2 T]` some smooth map of the line with positive derivative
fixes every point of the segment and brings the long interval as close to it as wanted.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon

/-- Some smooth increasing map of the line fixes `[0, T]` and maps `[-T, 2 T]` into
`(-μ, T + μ)`. -/
theorem exists_segment_squeeze {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ∈ Icc 0 T, h t = t) ∧
      ∀ t ∈ Icc (-T) (2 * T), h t ∈ Ioo (-μ) (T + μ) := by
  set d : ℝ := min (μ / 3) T
  have hd : 0 < d := lt_min (by positivity) hT
  have hdT : d ≤ T := min_le_right _ _
  set κ : ℝ := min 1 (μ / (3 * T))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκT : κ * T ≤ μ / 3 := by
    calc κ * T ≤ μ / (3 * T) * T := mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le
      _ = μ / 3 := by field_simp
  set φ : ℝ → ℝ := fun s => smoothTransition ((s + d) / d) * smoothTransition ((T + d - s) / d)
  set ρ : ℝ → ℝ := fun s => κ + (1 - κ) * φ s
  have hρs : ContDiff ℝ ∞ ρ := by
    refine contDiff_const.add (contDiff_const.mul (ContDiff.mul ?_ ?_)) <;>
      exact smoothTransition.contDiff.comp (by fun_prop)
  have hφI : ∀ s, φ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have hρI : ∀ s, ρ s ∈ Icc κ 1 := fun s => by
    have h1 : (0 : ℝ) ≤ 1 - κ := sub_nonneg.2 (min_le_left _ _)
    obtain ⟨a, b⟩ := hφI s
    constructor <;> simp only [ρ] <;> nlinarith
  have hρ1 : ∀ s ∈ Icc 0 T, ρ s = 1 := fun s hs => by
    simp only [ρ, φ]
    rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd]; linarith [hs.1]),
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd]; linarith [hs.2])]
    ring
  have hρ0 : ∀ s, s ≤ -d ∨ T + d ≤ s → ρ s = κ := fun s hs => by
    simp only [ρ, φ]
    rcases hs with hs | hs
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
      simp
    · rw [smoothTransition.zero_of_nonpos
        (show (T + d - s) / d ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
      simp
  set h : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ρ s
  have hi : ∀ a b, IntervalIntegrable ρ MeasureTheory.volume a b := fun a b =>
    hρs.continuous.intervalIntegrable a b
  have hd' : ∀ t, HasDerivAt h (ρ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hi 0 t)
      (hρs.continuous.stronglyMeasurableAtFilter _ _) hρs.continuous.continuousAt
  have hderiv : deriv h = ρ := funext fun t => (hd' t).deriv
  have hcont : ContDiff ℝ ∞ h :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hd' t).differentiableAt, hderiv ▸ hρs⟩
  have hid : ∀ t ∈ Icc 0 T, h t = t := fun t ht => by
    simp only [h]
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
    · simp
    · rw [uIcc_of_le ht.1] at hs
      exact hρ1 s ⟨hs.1, hs.2.trans ht.2⟩
  have hmono : StrictMono h := strictMono_of_deriv_pos fun t => by
    rw [hderiv]
    exact hκ.trans_le (hρI t).1
  have hbound : ∀ a b, a ≤ b → h b - h a ≤ b - a := fun a b hab => by
    simp only [h]
    rw [intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)]
    calc (∫ s in a..b, ρ s) ≤ ∫ _ in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hab (hi a b) intervalIntegrable_const fun s _ =>
            (hρI s).2
      _ = b - a := by simp
  have hflat : ∀ a b, a ≤ b → (b ≤ -d ∨ T + d ≤ a) → h b - h a = κ * (b - a) := fun a b hab hs =>
    by
    simp only [h]
    rw [intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a),
      intervalIntegral.integral_congr (g := fun _ => κ) fun s hs' => ?_]
    · simp [mul_comm]
    · rw [uIcc_of_le hab] at hs'
      exact hρ0 s (hs.imp hs'.2.trans fun hs => hs.trans hs'.1)
  refine ⟨h, hcont, fun t => by rw [hderiv]; exact hκ.trans_le (hρI t).1, hid, fun t ht => ?_⟩
  have e0 := hid 0 ⟨le_rfl, hT.le⟩
  have eT := hid T ⟨hT.le, le_rfl⟩
  have hd3 : d ≤ μ / 3 := min_le_left _ _
  have l1 := hbound (-d) 0 (by linarith)
  have l2 := hflat (-T) (-d) (by linarith) (Or.inl le_rfl)
  have r1 := hbound T (T + d) (by linarith)
  have r2 := hflat (T + d) (2 * T) (by linarith) (Or.inr le_rfl)
  have b1 := hmono.monotone ht.1
  have b2 := hmono.monotone ht.2
  constructor <;> nlinarith

end Canon
