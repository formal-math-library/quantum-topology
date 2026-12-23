/-
Gauge transformations between two pairs near approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Orbit
import Canon.Lemmas.SeibergWitten.VortexLine.ParityHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallPhase
import Canon.Lemmas.SeibergWitten.VortexSurface.StartGauge

/-!
# Phases between pairs near a start

Let two static pairs be near an approximate solution with thin vortices over a part of a
three-manifold, and let a gauge transformation carry one to the other there. Then the gauge
transformation is the exponential of a small function. For the spinor of the approximate solution is
large away from the vortices, so the gauge transformation is near one in square mean.

## Main results

* `SeibergWitten.VortexSurface.norm_frameDeriv_le_of_gaugeField`: the bounds at each point.
* `SeibergWitten.VortexSurface.exists_phase_of_isMovingStart`: the small function.
* `SeibergWitten.VortexSurface.exists_exp_mul_eq_of_isMovingStart`: a gauge transformation is one
  over the part up to a small function.
-/

open Complex Filter Manifold MeasureTheory Set MonopoleFloer
open FarTopology.InstantonClosed
open FurtherProofs.MonopoleKnot (SpinorPair exp_mem_gaugeGroup mul_mem_gaugeGroup)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The derivatives of a function of modulus one. -/
private theorem norm_frameDeriv_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {g : Y → ℂ} {y : Y} (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y) (h : ∀ᶠ p in 𝓝 y, ‖g p‖ = 1)
    (k : Fin 3) : ‖frameDeriv e k g y‖ = |((g y)⁻¹ * frameDeriv e k g y).im| := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g y := hg.mdifferentiableAt (by simp)
  have hdc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => conj (g y)) y :=
    ((conjCLE : ℂ →L[ℝ] ℂ).contMDiff.contMDiffAt.comp y hg).mdifferentiableAt (by simp)
  have h1 : (fun y => conj (g y) * g y) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := h.mono fun p hp => by
    simp only [conj_mul', hp, ofReal_one, one_pow]
  have hc : frameDeriv e k (fun y => conj (g y)) y = conj (frameDeriv e k g y) :=
    frameDeriv_clm_apply e k (conjCLE : ℂ →L[ℝ] ℂ) hd
  have h2 := frameDeriv_fun_mul e k hdc hd
  rw [frameDeriv_eq_of_eventuallyEq h1, frameDeriv_fun_const, hc] at h2
  have h3 := h.self_of_nhds
  have h4 : (g y)⁻¹ = conj (g y) := by
    rw [inv_def, normSq_eq_norm_sq, h3]
    simp
  have h5 : (conj (g y) * frameDeriv e k g y).re = 0 := by
    have h6 := congrArg re h2
    simp only [zero_re, add_re, mul_re, conj_re, conj_im] at h6 ⊢
    linarith
  rw [h4]
  calc ‖frameDeriv e k g y‖ = ‖conj (g y) * frameDeriv e k g y‖ := by
        rw [norm_mul, RCLike.norm_conj, h3, one_mul]
    _ = _ := abs_im_eq_norm.2 h5 |>.symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **The phase between two pairs near a start**: its derivatives and its distance from one, where
the spinor is large, are bounded by both differences. -/
theorem norm_frameDeriv_le_of_gaugeField (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {O : Set Y} (hO : IsOpen O) {A φ : Y → ℍ[ℝ]} {V₀ V₁ : Y → SpinorPair}
    {z₀ z₁ : MonopoleFloer.Field Y} {g : Y → ℂ}
    (h₀ : ∀ y ∈ O, A y - 2 * star (V₀ y).fst = imQ (z₀.1 y) ∧ φ y + (V₀ y).snd = z₀.2 y)
    (h₁ : ∀ y ∈ O, A y - 2 * star (V₁ y).fst = imQ (z₁.1 y) ∧ φ y + (V₁ y).snd = z₁.2 y)
    (hg : ∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1 ∧
      (gaugeField he u g z₀).1 y = z₁.1 y ∧ (gaugeField he u g z₀).2 y = z₁.2 y) {y : Y}
    (hy : y ∈ O) : (∀ k, ‖frameDeriv e k g y‖ ≤ ‖V₀ y‖ + ‖V₁ y‖) ∧
      ‖φ y‖ * ‖g y - 1‖ ≤ ‖V₀ y‖ + ‖V₁ y‖ := by
  have hn : direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu1 y
  refine ⟨fun k => ?_, ?_⟩
  · rw [norm_frameDeriv_eq (hg y hy).1
      (eventually_of_mem (hO.mem_nhds hy) fun p hp => (hg p hp).2.1)]
    obtain ⟨r, hr⟩ : ∃ r : Fin 3 → ℝ, r = fun k => ((g y)⁻¹ * frameDeriv e k g y).im := ⟨_, rfl⟩
    have h2 : z₁.1 y = z₀.1 y - (2 : ℝ) • r := by
      rw [← (hg y hy).2.2.1, hr]
      rfl
    have h3 : imQCLM r = star ((V₁ y).fst - (V₀ y).fst) := by
      have h4 : A y - 2 * star (V₀ y).fst = imQCLM (z₀.1 y) := (h₀ y hy).1
      have h5 : A y - 2 * star (V₁ y).fst = imQCLM (z₁.1 y) := (h₁ y hy).1
      rw [h2, map_sub, map_smul, ← h4] at h5
      refine smul_right_injective ℍ[ℝ] (two_ne_zero (α := ℝ)) ?_
      have h6 := sub_eq_iff_eq_add.1 h5.symm
      have h7 : (2 : ℝ) • imQCLM r = A y - 2 * star (V₀ y).fst - (A y - 2 * star (V₁ y).fst) :=
        eq_sub_of_add_eq' h6.symm
      change (2 : ℝ) • imQCLM r = (2 : ℝ) • star ((V₁ y).fst - (V₀ y).fst)
      rw [h7, star_sub, smul_sub, two_smul, two_smul, two_mul, two_mul]
      abel
    have h4 := (norm_le_pi_norm r k).trans (Cylinder.norm_le_norm_imQCLM r)
    rw [h3, norm_star, hr] at h4
    refine h4.trans ((norm_sub_rev _ _).trans_le ((norm_sub_le _ _).trans (add_le_add ?_ ?_))) <;>
      exact WithLp.norm_fst_le _ _
  · have h1 := (hg y hy).2.2.2
    have h2 := (h₀ y hy).2
    have h3 := (h₁ y hy).2
    have h4 : spinorSMul (direction he u y) (g y) (φ y + (V₀ y).snd) = φ y + (V₁ y).snd := by
      rw [h3, ← h1]
      exact congrArg (spinorSMul _ _) h2
    have h5 : spinorSMul (direction he u y) (g y - 1) (φ y) =
        (V₁ y).snd - spinorSMul (direction he u y) (g y) (V₀ y).snd := by
      rw [spinorSMul_add] at h4
      rw [Cylinder.spinorSMul_sub_left, eq_sub_of_add_eq h4]
      have h6 : spinorSMul (direction he u y) 1 (φ y) = φ y := by simp [spinorSMul]
      rw [h6]
      abel
    rw [mul_comm, ← Cylinder.norm_spinorSMul_eq hn, h5]
    refine (norm_sub_le _ _).trans ?_
    rw [Cylinder.norm_spinorSMul_eq hn, (hg y hy).2.1, one_mul, add_comm]
    exact add_le_add (WithLp.norm_snd_le _ _) (WithLp.norm_snd_le _ _)

variable [T2Space Y] [CompactSpace Y]

/-- **The scale of a start** for static functions. -/
theorem IsMovingStart.rpow_mul_meanNorm_le [Nonempty Y] {w v m : ℝ → Y → Fin 3 → ℝ} {K τ ρ : ℝ}
    {χ : ℝ → Y → ℝ} {k : ℕ} {W : Fin k → ℝ → Y → SpinorPair} {A : ℝ → Y → ℍ[ℝ]} {φ : Y → ℍ[ℝ]}
    (h : IsMovingStart he u w v m K τ ρ χ W A fun _ => φ) (hρ : 0 < ρ) {q : Y → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) :
    (ρ ^ (2 / 3 : ℝ) * meanNorm e q) ^ 2 ≤ K * (meanNorm e q ^ 2 +
      ∑ k, meanNorm e (frameDeriv e k q) ^ 2 + meanNorm e (fun y => ‖φ y‖ * q y) ^ 2) := by
  obtain ⟨a, l, S, T, ha, hac, hl, -, -, h1, h2, -⟩ := exists_slow_cutoff one_pos
  have h3 := h.pathMean_scale_le (fun t y => a t • q y) (isTestField_smul hq ha hac)
  have hqc (k : Fin 3) := (contMDiff_frameDeriv' he k hq).continuous
  have hI : 0 ≤ ∫ t, deriv a t ^ 2 := integral_nonneg fun t => sq_nonneg _
  have h4 : pathMean e (fun t y => VortexSurface.pathDeriv e (fun t y => a t • q y) t y (unit 0)) ≤
      l * meanNorm e q := by
    have h5 := pathMean_smul he hq.continuous (Real.sqrt_nonneg _) (Real.sq_sqrt hI).symm
    have h6 (t : ℝ) (y : Y) : deriv (fun s => a s • q y) t = deriv a t • q y :=
      deriv_smul_const (ha.differentiable (by simp) t) (q y)
    simp only [pathDeriv_unit_zero, h6, h5]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨hl.le, by simpa using h2⟩)
      ENNReal.toReal_nonneg
  have h5 (k : Fin 3) : pathMean e (fun t y => VortexSurface.pathDeriv e (fun t y => a t • q y) t y
      (unit k.succ)) = l * meanNorm e (frameDeriv e k q) := by
    rw [← pathMean_smul he (hqc k) hl.le h1]
    have h6 (t : ℝ) (y : Y) : frameDeriv e k (fun y => a t • q y) y = a t • frameDeriv e k q y := by
      rw [frameDeriv_fun_smul e k mdifferentiableAt_const (hq.mdifferentiableAt (by simp)),
        frameDeriv_fun_const, zero_smul, add_zero]
    simp only [pathDeriv_unit_succ, h6]
  have h6 : pathMean e (fun t y => ‖φ y‖ * a t • q y) = l * meanNorm e fun y => ‖φ y‖ * q y := by
    have h7 : Continuous φ :=
      h.contMDiff_spinor.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun y : Y => ((0 : ℝ), y))
    rw [← pathMean_smul (V := fun y => ‖φ y‖ * q y) he (h7.norm.mul hq.continuous) hl.le h1]
    exact congrArg (pathMean e) (funext₂ fun t y => mul_left_comm _ _ _)
  have h7 : ρ ^ (2 / 3 : ℝ) * (l * meanNorm e q) ≤
      pathMean e fun t y => localScale w (ρ ^ 2) t y * a t • q y := by
    rw [← pathMean_smul he hq.continuous hl.le h1]
    have h7 : 0 < ρ ^ (2 / 3 : ℝ) := by positivity
    refine (le_inv_mul_iff₀ h7).1
      (pathMean_le_mul he (inv_pos.2 h7).le (Ω := univ) ?_ fun t y => ?_)
    · have h8 := isTestField_smul hq ha hac
      exact ⟨(contMDiff_localScale (by positivity) h.contMDiff_perturbation).mul h8.1,
        h8.2.1.mul_left, subset_univ _⟩
    · rw [norm_mul, ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact (rpow_le_localScale_sq hρ.le).trans (le_abs_self _)
  have hK : 0 ≤ K := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.norm_perturbation_le 0 y))
      (by positivity)
  rw [Fin.sum_univ_succ, h6] at h3
  simp only [h5] at h3
  have h8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  have hq0 : 0 ≤ meanNorm e q := ENNReal.toReal_nonneg
  have h9 := (pow_le_pow_left₀ (by positivity) h7 2).trans (h3.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left h8 _) _) hK))
  have hl2 : 0 < l ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hl2
  refine (le_of_eq ?_).trans (h9.trans (le_of_eq ?_))
  · ring
  · simp only [mul_pow, ← Finset.mul_sum]
    ring

/-- A phase that has bounded derivatives and is near one where the spinor of a start is large is
near one in square mean. -/
private theorem exists_meanNorm_le [Nonempty Y] (K : ℝ) {O : Set Y} {ψ : Y → ℝ}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ) (hψI : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (hψO : tsupport ψ ⊆ O) :
    ∃ D, ∀ {ρ τ₀ : ℝ} {w v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {k : ℕ}
      {W : Fin k → ℝ → Y → SpinorPair} {A : ℝ → Y → ℍ[ℝ]} {φ : Y → ℍ[ℝ]} {g : Y → ℂ} {b : Y → ℝ},
      0 < ρ → IsMovingStart he u w v m K τ₀ ρ χ W A (fun _ => φ) →
      (∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1) →
      (∀ y ∈ O, (∀ k, ‖frameDeriv e k g y‖ ≤ b y) ∧ ‖φ y‖ * ‖g y - 1‖ ≤ b y) → Continuous b →
      (∀ y, 0 ≤ b y) → meanNorm e b ≤ 1 →
      meanNorm e (fun y => ψ y • (g y - 1)) ≤ D * ρ ^ (-2 / 3 : ℝ) := by
  have h1 (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv' he k hψ).continuous.continuousOn
  choose M hM using h1
  obtain ⟨P, hP⟩ : ∃ P, P = meanNorm e fun _ : Y => (1 : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ ENNReal.toReal_nonneg
  refine ⟨2 * √(|K| * ((2 * P) ^ 2 + ∑ k, (1 + |M k| * 2 * P) ^ 2 + 1)),
    fun {ρ τ₀ w v m χ k W A φ g b} hρ hstart hg hb hbc hb0 hb1 => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : Y → ℂ, h = fun y => ψ y • (g y - 1) := ⟨_, rfl⟩
  have hhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h := by
    rw [hh]
    exact contMDiff_of_tsupport fun y hy =>
      have hy := tsupport_smul_subset_left _ _ hy
      (hψ y).smul ((hg y (hψO hy)).1.sub contMDiffAt_const)
  have hout {y : Y} (hy : y ∉ tsupport ψ) : h =ᶠ[𝓝 y] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hy).mono fun p hp => by
      simp only [hh, hp, Pi.zero_apply, zero_smul]
  have hg1 {y : Y} (hy : y ∈ O) : ‖g y - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [(hg y hy).2, norm_one]
    norm_num)
  have hn (y : Y) : ‖h y‖ ≤ 2 ∧ ‖φ y‖ * ‖h y‖ ≤ b y ∧
      ∀ k, ‖frameDeriv e k h y‖ ≤ b y + |M k| * 2 := by
    by_cases hy : y ∈ tsupport ψ
    · have h2 : ‖h y‖ ≤ ‖g y - 1‖ := by
        rw [hh, norm_smul, Real.norm_of_nonneg (hψI y).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψI y).2
      refine ⟨h2.trans (hg1 (hψO hy)), (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans
        (hb y (hψO hy)).2, fun k => ?_⟩
      rw [hh, frameDeriv_fun_smul e k (hψ.mdifferentiableAt (by simp))
        (((hg y (hψO hy)).1.sub contMDiffAt_const).mdifferentiableAt (by simp))]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have h3 : frameDeriv e k (fun y => g y - 1) y = frameDeriv e k g y := by
          simp only [sub_eq_add_neg]
          rw [frameDeriv_fun_add e k ((hg y (hψO hy)).1.mdifferentiableAt (by simp))
            mdifferentiableAt_const, frameDeriv_fun_const, add_zero]
        rw [h3, norm_smul, Real.norm_of_nonneg (hψI y).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hψI y).2).trans ((hb y (hψO hy)).1 k)
      · rw [norm_smul]
        exact mul_le_mul ((hM k y trivial).trans (le_abs_self _)) (hg1 (hψO hy)) (norm_nonneg _)
          (abs_nonneg _)
    · have h2 := hout hy
      rw [h2.self_of_nhds, norm_zero, mul_zero]
      refine ⟨zero_le_two, hb0 y, fun k => ?_⟩
      rw [frameDeriv_eq_of_eventuallyEq h2, frameDeriv_fun_const, norm_zero]
      have := hb0 y
      positivity
  have key (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) : meanNorm e (fun y => L (h y)) ≤
      √(|K| * ((2 * P) ^ 2 + ∑ k, (1 + |M k| * 2 * P) ^ 2 + 1)) * ρ ^ (-2 / 3 : ℝ) := by
    have hLs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => L (h y) := L.contMDiff.comp hhs
    have h2 := hstart.rpow_mul_meanNorm_le hρ hLs
    have h3 : meanNorm e (fun y => L (h y)) ≤ 2 * P := by
      rw [hP]
      refine meanNorm_le_mul he continuous_const zero_le_two fun y => ?_
      rw [norm_one, mul_one]
      exact (hL _).trans (hn y).1
    have h4 : meanNorm e (fun y => ‖φ y‖ * L (h y)) ≤ 1 := by
      refine (meanNorm_le_mul he hbc zero_le_one fun y => ?_).trans (by rwa [one_mul])
      rw [norm_mul, norm_norm, one_mul]
      exact (mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)).trans ((hn y).2.1.trans
        (le_abs_self _))
    have h5 (k : Fin 3) : meanNorm e (frameDeriv e k fun y => L (h y)) ≤ 1 + |M k| * 2 * P := by
      have h6 := VortexLine.meanNorm_le_add he (f := frameDeriv e k fun y => L (h y)) (g := b)
        (h := fun _ => (1 : ℝ)) hbc continuous_const zero_le_one (b := |M k| * 2) (by positivity)
          fun y => by
            rw [frameDeriv_clm_apply e k L (hhs.mdifferentiableAt (by simp)), norm_one, mul_one,
              one_mul]
            exact (hL _).trans (((hn y).2.2 k).trans (add_le_add_left (le_abs_self _) _))
      rw [one_mul, ← hP] at h6
      linarith
    have h6 : ρ ^ (2 / 3 : ℝ) * ρ ^ (-2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hρ]
      norm_num
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ρ ^ (2 / 3 : ℝ))
    rw [mul_left_comm, h6, mul_one]
    have h0 (q : Y → ℝ) : 0 ≤ meanNorm e q := ENNReal.toReal_nonneg
    refine Real.le_sqrt_of_sq_le (h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
      (add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (sq_nonneg _))).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (pow_le_pow_left₀ (h0 _) h3 2) (Finset.sum_le_sum fun k _ =>
            pow_le_pow_left₀ (h0 _) (h5 k) 2)) (pow_le_one₀ (h0 _) h4)) (abs_nonneg K))))
  have h2 := VortexLine.meanNorm_le_add he (f := h) (reCLM.continuous.comp hhs.continuous)
    (imCLM.continuous.comp hhs.continuous) zero_le_one zero_le_one fun y => by
      rw [one_mul, one_mul]
      exact norm_le_abs_re_add_abs_im (h y)
  rw [one_mul, one_mul] at h2
  have h3 := h2.trans (add_le_add (key reCLM abs_re_le_norm) (key imCLM abs_im_le_norm))
  rw [← hh]
  linarith

/-- **Small phases near a start.** A function of modulus one whose derivatives are small in the norm
with exponent four, and which is near one where the spinor of a start is large, is the exponential
of a small function. -/
theorem exists_phase_of_isMovingStart [ConnectedSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K : ℝ) {B O : Set Y} (hB : IsClosed B) (hO : IsOpen O)
    (hBO : B ⊆ O) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 8) :
    ∃ O' ⊆ O, IsOpen O' ∧ B ⊆ O' ∧ ∀ D : ℝ, ∃ C ρ₀ : ℝ, ∀ {ρ τ₀ : ℝ} {w v m : ℝ → Y → Fin 3 → ℝ}
      {χ : ℝ → Y → ℝ} {k : ℕ} {W : Fin k → ℝ → Y → SpinorPair} {A : ℝ → Y → ℍ[ℝ]} {φ : Y → ℍ[ℝ]}
      {g : Y → ℂ} {b : Y → ℝ}, ρ₀ ≤ ρ → IsMovingStart he u w v m K τ₀ ρ χ W A (fun _ => φ) →
      (∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1 ∧
        (∀ k, ‖frameDeriv e k g y‖ ≤ b y) ∧ ‖φ y‖ * ‖g y - 1‖ ≤ b y) →
      Continuous b → (∀ y, 0 ≤ b y) → l4Norm e b ≤ D * ρ ^ (τ - 1 / 2) →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, |f y| ≤ C * ρ ^ (τ - 1 / 2)) ∧
        ∀ y ∈ O', g y = exp (f y * I) := by
  obtain ⟨ψ, hψ, hψI, hψO, O', hO'O, hO', hBO', H₁⟩ :=
    exists_phase_of_frameDeriv_le he hB hO hBO hτ hτ1
  refine ⟨O', hO'O, hO', hBO', fun D => ?_⟩
  rcases isEmpty_or_nonempty Y with _ | _
  · exact ⟨0, 0, fun {ρ τ₀ w v m χ k W A φ g b} _ _ _ _ _ _ => ⟨0, contMDiff_const, isEmptyElim,
      fun y => isEmptyElim y⟩⟩
  obtain ⟨M, H₂⟩ := exists_meanNorm_le (he := he) (u := u) K hψ hψI hψO
  obtain ⟨L, hL, hL'⟩ := VortexLine.exists_meanNorm_le_l4Norm he ℝ
  obtain ⟨C, ρ₁, H₁⟩ := H₁ (max D M)
  obtain ⟨ρ₂, H₃⟩ := eventually_atTop.1 (((tendsto_rpow_neg_atTop
    (by linarith : 0 < 1 / 2 - τ)).const_mul (L * D)).eventually_le_const
      (by norm_num : L * D * 0 < 1))
  refine ⟨C, max 1 (max ρ₁ ρ₂), fun {ρ τ₀ w v m χ k W A φ g b} hρ hstart hg hbc hb0 hb4 => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h5 := H₃ ρ hρ₂
  rw [neg_sub] at h5
  have hb2 : meanNorm e b ≤ 1 := (hL' b hbc).trans ((mul_le_mul_of_nonneg_left hb4 hL).trans
    (by rwa [← mul_assoc]))
  have hpow (a : ℝ) : 0 ≤ ρ ^ a := by positivity
  exact H₁ hρ₁ (fun y hy => ⟨(hg y hy).1, (hg y hy).2.1, (hg y hy).2.2.1⟩) hbc
    (hb4.trans (mul_le_mul_of_nonneg_right (le_max_left D M) (hpow _)))
      ((H₂ hρ0 hstart (fun y hy => ⟨(hg y hy).1, (hg y hy).2.1⟩) (fun y hy => (hg y hy).2.2) hbc hb0
        hb2).trans (mul_le_mul_of_nonneg_right (le_max_right D M) (hpow _)))

/-- A small angle is small if its point on the circle is near one. -/
private theorem abs_le_two_mul_norm {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ 2 * ‖exp (x * I) - 1‖ := by
  have h1 := norm_exp_sub_one_sub_id_le (x := x * I) (by simpa using hx.trans (by norm_num))
  have h2 := norm_sub_norm_le (x * I) (exp (x * I) - 1)
  have h3 : ‖(x : ℂ) * I‖ = |x| := by simp
  rw [norm_sub_rev (x * I : ℂ), h3] at h2
  rw [h3] at h1
  nlinarith [abs_nonneg x]

/-- **The gauge transformation between two pairs near a start** is one over the part, up to a small
phase. -/
theorem exists_exp_mul_eq_of_isMovingStart [ConnectedSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (K : ℝ) {B O : Set Y} (hB : IsClosed B)
    (hO : IsOpen O) (hBO : B ⊆ O) {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : τ < τ') (hτ1 : τ' ≤ 1 / 8) :
    ∃ C ρ₀ : ℝ, ∀ {ρ τ₀ : ℝ} {w v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {k : ℕ}
      {W : Fin k → ℝ → Y → SpinorPair} {A φ : Y → ℍ[ℝ]} {V₀ V₁ : Y → SpinorPair}
      {z₀ z₁ : MonopoleFloer.Field Y} {g : Y → ℂ}, ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ₀ ρ χ W (fun _ => A) (fun _ => φ) →
      (∀ V z, (V, z) ∈ ({(V₀, z₀), (V₁, z₁)} : Set ((Y → SpinorPair) × MonopoleFloer.Field Y)) →
        Continuous V ∧ windowFour e (fun _ => V) 0 ≤ ρ ^ (τ - 1 / 2) ∧
          ∀ y ∈ O, A y - 2 * star (V y).fst = imQ (z.1 y) ∧ φ y + (V y).snd = z.2 y) →
      g ∈ gaugeGroup Y →
      (∀ y ∈ O, (gaugeField he u g z₀).1 y = z₁.1 y ∧ (gaugeField he u g z₀).2 y = z₁.2 y) →
      ∃ (ξ : Y → ℝ) (γ : Y → ℂ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧ γ ∈ gaugeGroup Y ∧
        (∀ y, g y = exp (ξ y * I) * γ y) ∧ (∀ y ∈ B, γ y = 1) ∧ ∀ y, |ξ y| ≤ ρ ^ (τ' - 1 / 2) ∧
          ‖φ y‖ * |ξ y| ≤ C * (1 + ‖V₀ y‖ + ‖V₁ y‖) ∧
            ∀ i, |frameDeriv e i ξ y| ≤ C * (1 + ‖V₀ y‖ + ‖V₁ y‖) := by
  obtain ⟨O', hO'O, hO', hBO', H⟩ :=
    exists_phase_of_isMovingStart he u K hB hO hBO hτ (by linarith : τ ≤ 1 / 8)
  obtain ⟨C, ρ₁, H⟩ := H 2
  obtain ⟨ψ, -, hψ, hψ1, hψO, hψI, -⟩ := exists_cutoff he hB hO' hBO'
  have h1 (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv' he k hψ).continuous.continuousOn
  choose M hM using h1
  obtain ⟨N, hN⟩ := Finite.exists_le M
  obtain ⟨ρ₂, h2⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (by linarith : 0 < τ' - τ)).eventually_ge_atTop C)
  obtain ⟨ρ₃, h3⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop
    (by linarith : 0 < 1 / 2 - τ')).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max 2 (|N| + 1), max 1 (max ρ₁ (max ρ₂ ρ₃)),
    fun {ρ τ₀ w v m χ k W A φ V₀ V₁ z₀ z₁ g} hρ hstart hz hg hgz => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂, hρ₃⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hV₀, h4₀, hz₀⟩ := hz V₀ z₀ (.inl rfl)
  obtain ⟨hV₁, h4₁, hz₁⟩ := hz V₁ z₁ (.inr rfl)
  obtain ⟨b, hb⟩ : ∃ b : Y → ℝ, b = fun y => ‖V₀ y‖ + ‖V₁ y‖ := ⟨_, rfl⟩
  have hbc : Continuous b := hb ▸ hV₀.norm.add hV₁.norm
  have hb0 (y : Y) : 0 ≤ b y := by
    rw [hb]
    positivity
  have hbg (y : Y) (hy : y ∈ O) : (∀ k, ‖frameDeriv e k g y‖ ≤ b y) ∧ ‖φ y‖ * ‖g y - 1‖ ≤ b y :=
    hb ▸ norm_frameDeriv_le_of_gaugeField hu1 hO hz₀ hz₁
      (fun y hy => ⟨hg.1 y, hg.2 y, hgz y hy⟩) hy
  have hb4 : l4Norm e b ≤ 2 * ρ ^ (τ - 1 / 2) := by
    have h6 := windowFour_le_add he (f := fun _ => V₀) (g := fun _ => V₁) (h := fun _ => b)
      (hV₀.comp continuous_snd) (hV₁.comp continuous_snd) (hbc.comp continuous_snd) zero_le_one
        zero_le_one (fun _ y => by rw [one_mul, one_mul, Real.norm_of_nonneg (hb0 y), hb]) 0
    rw [windowFour_const he hbc] at h6
    linarith
  obtain ⟨f, hf, hfC, hfg⟩ := H hρ₁ hstart (fun y hy => ⟨hg.1 y, hg.2 y, hbg y hy⟩) hbc hb0 hb4
  have hfρ (y : Y) : |f y| ≤ ρ ^ (τ' - 1 / 2) := by
    refine (hfC y).trans ?_
    have h6 := mul_le_mul_of_nonneg_right (h2 ρ hρ₂) (by positivity : 0 ≤ ρ ^ (τ - 1 / 2))
    rwa [← Real.rpow_add hρ0, sub_add_sub_cancel] at h6
  have hf1 (y : Y) : |f y| ≤ 1 / 2 := (hfρ y).trans (by
    have := h3 ρ hρ₃
    rwa [neg_sub] at this)
  obtain ⟨ξ, hξf⟩ : ∃ ξ : Y → ℝ, ∀ y, ξ y = ψ y * f y := ⟨_, fun _ => rfl⟩
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ := (hψ.mul hf).congr hξf
  have hexp (y : Y) : exp (ξ y * I) * exp ((-1 * ξ y : ℝ) * I) = 1 := by
    rw [← exp_add]
    simp
  refine ⟨ξ, fun y => exp ((-1 * ξ y : ℝ) * I) * g y, hξ,
    mul_mem_gaugeGroup (exp_mem_gaugeGroup hξ (-1)) hg,
    fun y => by rw [← mul_assoc, hexp, one_mul], fun y hy => ?_, fun y => ?_⟩
  · have h4 : ξ y = f y := by
      rw [hξf, (eventually_nhdsSet_iff_forall.1 hψ1 y hy).self_of_nhds, one_mul]
    dsimp only
    rw [hfg y (hBO' hy), ← h4, mul_comm, hexp]
  · have hle : |ξ y| ≤ |f y| := by
      rw [hξf, abs_mul, abs_of_nonneg (hψI y).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψI y).2
    have h0 := hb0 y
    rw [add_assoc, show ‖V₀ y‖ + ‖V₁ y‖ = b y by rw [hb]]
    obtain ⟨hC2, hCN⟩ : 2 ≤ max 2 (|N| + 1) ∧ |N| + 1 ≤ max 2 (|N| + 1) := by simp
    refine ⟨hle.trans (hfρ y), ?_⟩
    by_cases hy : y ∈ tsupport ψ
    · have hyO := hψO hy
      obtain ⟨h5, h6⟩ := hbg y (hO'O hyO)
      refine ⟨?_, fun i => ?_⟩
      · have h7 := mul_le_mul_of_nonneg_left (hle.trans (abs_le_two_mul_norm (hf1 y)))
          (norm_nonneg (φ y))
        rw [← hfg y hyO] at h7
        nlinarith
      · have h7 : |frameDeriv e i f y| ≤ b y := by
          have h8 := h5 i
          rwa [frameDeriv_eq_of_eventuallyEq (eventually_of_mem (hO'.mem_nhds hyO) hfg),
            frameDeriv_expI (hf.mdifferentiableAt (by simp)), norm_smul, norm_mul, norm_I, one_mul,
            norm_exp_ofReal_mul_I, mul_one] at h8
        have h8 : |frameDeriv e i ξ y| ≤ |N| * |f y| + b y := by
          rw [funext hξf, frameDeriv_fun_mul e i (hψ.mdifferentiableAt (by simp))
            (hf.mdifferentiableAt (by simp)), add_comm]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (((hM i y trivial).trans (hN i)).trans (le_abs_self N))
              (abs_nonneg _)
          · rw [abs_mul, abs_of_nonneg (hψI y).1]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hψI y).2).trans h7
        nlinarith [hf1 y, abs_nonneg N]
    · have h4 : ξ =ᶠ[𝓝 y] fun _ => 0 := (notMem_tsupport_iff_eventuallyEq.1 hy).mono fun p hp => by
        simp only [hξf, hp, Pi.zero_apply, zero_mul]
      refine ⟨?_, fun i => ?_⟩
      · rw [h4.self_of_nhds, abs_zero, mul_zero]
        positivity
      · rw [frameDeriv_eq_of_eventuallyEq h4, frameDeriv_fun_const, abs_zero]
        positivity

end SeibergWitten.VortexSurface
