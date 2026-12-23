/-
The degree of a solution in a tube about a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.LargeField.APriori
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential
import Canon.Lemmas.SeibergWitten.VortexLine.Elliptic
import Canon.Lemmas.SeibergWitten.VortexLine.FromManifold
import Canon.Lemmas.SeibergWitten.VortexLine.Hyperbolic
import Canon.Lemmas.SeibergWitten.VortexLine.Profile
import Canon.Lemmas.SeibergWitten.VortexLine.Slices
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexLine.Winding
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# The degree of a solution in a tube

A solution of the Seiberg-Witten equations with a large perturbation has a degree in a tube about a
nondegenerate closed orbit: its spinor has nearly the length of the radial vortex of this degree. It
is at most one if the orbit is hyperbolic.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_forall_degree`: this statement.
-/

open Complex Set Manifold MeasureTheory MonopoleFloer SeibergWitten.LargeField Metric
open SeibergWitten.PlaneVortex SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ}

/-- A solution in a tube is one in a smaller tube with weaker bounds. -/
theorem IsTubeSolution.mono {K K' ρ d d' : ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ}
    {q α b : ℝ → ℂ → ℂ} (h : IsTubeSolution κ K ρ d ν μ s q α b) (hρ : 0 < ρ) (hK : K ≤ K')
    (hK0 : 0 ≤ K') (hd : d' ≤ d) : IsTubeSolution κ K' ρ d' ν μ s q α b := by
  have h1 : {p : ℝ × ℂ | ‖p.2‖ < d'} ⊆ {p | ‖p.2‖ < d} := fun p hp => lt_of_lt_of_le hp hd
  have h2 : K / ρ ^ 2 ≤ K' / ρ ^ 2 := div_le_div_of_nonneg_right hK (sq_nonneg ρ)
  have h3 (t : ℝ) (z : ℂ) (hz : ‖z‖ < d') : K * (1 - ‖α t z‖ ^ 2 + K / ρ ^ 2) ≤
      K' * (1 - ‖α t z‖ ^ 2 + K' / ρ ^ 2) := by
    have h4 := h.norm_first_sq_le t z (hz.trans_le hd)
    exact (mul_le_mul_of_nonneg_right hK (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hK0)
  exact {
    contDiffOn_line := h.contDiffOn_line.mono h1
    contDiffOn_connection := h.contDiffOn_connection.mono h1
    contDiffOn_first := h.contDiffOn_first.mono h1
    contDiffOn_second := h.contDiffOn_second.mono h1
    curvature_line := fun t z hz => h.curvature_line t z (hz.trans_le hd)
    deriv_first := fun t z hz => h.deriv_first t z (hz.trans_le hd)
    curvature_plane := fun t z hz => h.curvature_plane t z (hz.trans_le hd)
    deriv_second := fun t z hz => h.deriv_second t z (hz.trans_le hd)
    norm_first_sq_le := fun t z hz => (h.norm_first_sq_le t z (hz.trans_le hd)).trans (by linarith)
    norm_second_sq_le := fun t z hz => (h.norm_second_sq_le t z (hz.trans_le hd)).trans (h3 t z hz)
    norm_del_first_sq_le := fun t z hz =>
      (h.norm_del_first_sq_le t z (hz.trans_le hd)).trans (h3 t z hz)
    norm_dbar_first_le := fun t z hz => (h.norm_dbar_first_le t z (hz.trans_le hd)).trans
      (div_le_div_of_nonneg_right hK hρ.le)
    norm_second_deriv_le := fun t z hz =>
      ⟨(h.norm_second_deriv_le t z (hz.trans_le hd)).1.trans hK,
        (h.norm_second_deriv_le t z (hz.trans_le hd)).2.trans hK⟩ }

/-- **Degrees of solutions in tubes** with the flow of a nondegenerate orbit in normal form. -/
theorem exists_forall_degree (hκ : 0 < κ) {g : ℕ → ℂ → ℝ} (hg : ∀ d, ContDiff ℝ ∞ (g d))
    (h : ∀ d, IsVortex κ (realConnection (g d)) fun z => z ^ d * Real.exp (g d z)) {ν : ℝ → ℝ}
    {μ : ℝ → ℂ} {l : ℝ} (hl : 0 < l) (hν : (∃ k : ℝ, (∀ m : ℕ, 0 < m → exp (I * k * l * m) ≠ 1) ∧
      ∀ t, ν t = k ∧ μ t = 0) ∨ ∃ k c : ℝ, 0 < c ∧ exp (2 * I * k * l) = 1 ∧
        ∀ t, ν t = k ∧ μ t = c * exp (2 * I * k * t)) (K : ℝ) (M : ℤ) :
    ∃ η₀, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ ε, 0 < ε → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ s q α b,
      IsTubeSolution κ K ρ (2 * η * ρ) ν μ s q α b →
        (∀ t z, ‖z‖ < 2 * η * ρ → α (t + l) z = α t z ∧ b (t + l) z = b t z) → ∀ m ≤ M,
        (∀ t, HasWinding m (η * ρ) (2 * η * ρ) (α t)) →
        (∀ t z, η * ρ ≤ ‖z‖ → ‖z‖ < 2 * η * ρ → 1 - ‖α t z‖ ^ 2 ≤ K / ρ ^ 2) →
          ∃ d : ℕ, d = m ∧ (μ ≠ 0 → d ≤ 1) ∧
            ∀ t z, ‖z‖ < 2 * η * ρ → |‖α t z‖ - ‖z‖ ^ d * Real.exp (g d z)| ≤ ε := by
  obtain ⟨g₁, hg₁⟩ := exists_isProfile hκ
  have hg1 : g 1 = g₁ := by
    rw [← potential_eq hκ Polynomial.monic_X (hg 1) (by simpa using h 1),
      potential_eq hκ Polynomial.monic_X hg₁.contDiff]
    simp only [Polynomial.eval_X]
    exact hg₁.isVortex
  have hg0 : g 0 = fun _ => 0 := by
    rw [← potential_eq hκ Polynomial.monic_one (hg 0) (by simpa using h 0),
      potential_eq hκ Polynomial.monic_one contDiff_const]
    have h1 := isVortex_one κ
    have h2 : realConnection (fun _ => 0) = fun _ => 0 := by
      funext z
      simp [realConnection, StableMappingClass.Moduli.wirtingerBar]
    rw [h2]
    simpa using h1
  obtain ⟨η₁, hη₁, h₁⟩ := exists_forall_slice hκ hg₁ K
  rcases hν with ⟨k, hk, hν⟩ | ⟨k, c, hc, hk, hν⟩
  · obtain ⟨η₂, hη₂, h₂⟩ := exists_forall_elliptic hκ hg h K k M.toNat hl fun m hm _ => hk m hm
    refine ⟨min η₁ η₂, by positivity, fun η hη ε hε => ?_⟩
    obtain ⟨ρ₁, h₁⟩ := h₁ η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ ε hε
    obtain ⟨ρ₂, h₂⟩ := h₂ η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ ε hε
    refine ⟨max ρ₁ ρ₂, fun ρ hρ s q α b hs hp m hm hw ha => ?_⟩
    have h0 := (h₁ ρ ((le_max_left _ _).trans hρ) _ _ _ _ _ _ hs 0 m (hw 0) (ha 0)).1
    lift m to ℕ using h0
    have e1 : ν = fun _ => k := funext fun t => (hν t).1
    have e2 : μ = fun _ => 0 := funext fun t => (hν t).2
    rw [e1, e2] at hs
    exact ⟨m, rfl, fun h => absurd e2 h, h₂ ρ ((le_max_right _ _).trans hρ) _ _ _ _ hs hp m
      (by omega) hw ha⟩
  · obtain ⟨η₂, hη₂, h₂⟩ := exists_forall_hyperbolic hκ hg₁ K k M hc hl hk
    refine ⟨min η₁ η₂, by positivity, fun η hη ε hε => ?_⟩
    obtain ⟨ρ₁, h₁⟩ := h₁ η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ ε hε
    obtain ⟨ρ₂, h₂⟩ := h₂ η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ ε hε
    refine ⟨max (max ρ₁ ρ₂) (max 1 (|K| / ε)), fun ρ hρ s q α b hs hp m hm hw ha => ?_⟩
    simp only [max_le_iff] at hρ
    obtain ⟨⟨hρ₁, hρ₂⟩, hρ1, hρε⟩ := hρ
    have hρ0 : 0 < ρ := by linarith
    have h3 (t : ℝ) := h₁ ρ hρ₁ _ _ _ _ _ _ hs t m (hw t) (ha t)
    have e1 : ν = fun _ => k := funext fun t => (hν t).1
    have e2 : μ = fun t : ℝ => c * exp (2 * I * k * t) := funext fun t => (hν t).2
    have hs' := hs
    rw [e1, e2] at hs'
    obtain ⟨h4, h5⟩ := h₂ ρ hρ₂ _ _ _ _ hs' hp m hm hw ha
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      have := (h3 0).1
      omega
    · refine ⟨0, rfl, fun _ => zero_le_one, fun t z hz => ?_⟩
      have h6 := (h3 t).2.1 rfl z hz
      have h7 := hs.norm_first_sq_le t z hz
      have h8 : K / ρ ^ 2 ≤ ε := by
        rw [div_le_iff₀ hε] at hρε
        rw [div_le_iff₀ (by positivity)]
        linarith [le_abs_self K, mul_le_mul_of_nonneg_left hρ1 (by positivity : 0 ≤ ρ * ε)]
      have h9 : ‖α t z‖ ≤ 1 + ε := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
      rw [hg0, pow_zero, Real.exp_zero, mul_one, abs_le]
      constructor <;> linarith
    · refine ⟨1, rfl, fun _ => le_rfl, fun t z hz => ?_⟩
      have h6 := h5 rfl t z hz
      rwa [profileSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← hg1,
        ← pow_one ‖z‖] at h6

namespace LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

/-- The part `α` of the spinor in a tube. -/
theorem IsAdapted.alphaPath_eq (hT : T.IsAdapted he u v b) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < T.radius) (x : MonopoleFloer.Field Y) :
    alphaPath he u v (fun _ => x) 0 (T p) = ⟨0, 0, (x.2 (T p)).imJ, (x.2 (T p)).imK⟩ := by
  rw [alphaPath, alphaPart, hT.field_eq p hp, hT.direction_eq p hp]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A lower bound of the integral over a tube from one over its slices. -/
theorem period_mul_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → ℝ}
    (hf : Continuous f) {d a : ℝ} (hd : d ≤ T.radius) (h : ∀ t, a ≤ ∫ z in ball 0 d, f (T (t, z))) :
    T.period * a ≤ ∫ y in T.image d, f y ∂frameVolume e := by
  rw [T.integral_image he hf hd]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have h1 : IntegrableOn (fun p => f (T p)) (Ioc 0 T.period ×ˢ ball 0 d) := by
    refine IntegrableOn.of_bound ?_ (ContinuousOn.aestronglyMeasurable (fun p hp => ?_)
      (measurableSet_Ioc.prod measurableSet_ball)) C (ae_of_all _ fun p => hC _ (mem_univ _))
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
    · exact (hf.continuousAt.comp (contMDiffAt ((mem_ball_zero_iff.1 hp.2).trans_le
        hd)).continuousAt).continuousWithinAt
  have h2 : IntegrableOn (fun t => ∫ z in ball 0 d, f (T (t, z))) (Ioc 0 T.period) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    exact h1.integral_prod_left
  rw [intervalIntegral.integral_of_le T.period_pos.le]
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on (integrableOn_const (C := a) (by simp)) h2
    measurableSet_Ioc fun t _ => h t)
  simp [T.period_pos.le]

/-- **Solutions near a nondegenerate orbit** have a degree, the winding number of the spinor. -/
theorem IsAdapted.exists_forall_degree (hT : T.IsAdapted he u v b) (hκ : 0 < κ) {g : ℕ → ℂ → ℝ}
    (hg : ∀ d, ContDiff ℝ ∞ (g d))
    (h : ∀ d, IsVortex κ (realConnection (g d)) fun z => z ^ d * Real.exp (g d z))
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hν : (∃ k : ℝ, (∀ m : ℕ, 0 < m → exp (I * k * T.period * m) ≠ 1) ∧
      ∀ t, T.rotation t = k ∧ T.shear t = 0) ∨ ∃ k c : ℝ, 0 < c ∧ exp (2 * I * k * T.period) = 1 ∧
        ∀ t, T.rotation t = k ∧ T.shear t = c * exp (2 * I * k * t)) (K E : ℝ) :
    ∃ (N : ℕ) (η₀ : ℝ), 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ ε, 0 < ε → ∃ ρ₀, ∀ ρ r : ℝ, ρ₀ ≤ ρ →
      r = 2 * κ * ρ ^ 2 → ∀ x, IsBoundedSolution he u v b K r x →
        ∫ y, r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) ∂frameVolume e ≤ E →
        (∀ p : ℝ × ℂ, η ≤ ‖p.2‖ → ‖p.2‖ < T.radius →
          1 - ‖alphaPath he u v (fun _ => x) 0 (T p)‖ ^ 2 ≤ K / r) →
        ∃ d ≤ N, (T.shear ≠ 0 → d ≤ 1) ∧
          (∀ s ∈ Ico η T.radius, ∃ w, SmoothEulerStructure.HasTurns w d ∧ ∀ t : ℝ,
            alphaPath he u v (fun _ => x) 0 (T (0, s * exp (2 * Real.pi * t * I))) =
              orbitSpinor (w t)) ∧
          ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * η → |‖alphaPath he u v (fun _ => x) 0 (T p)‖ -
            (ρ * ‖p.2‖) ^ d * Real.exp (g d (ρ * p.2))| ≤ ε := by
  obtain ⟨K', hK'⟩ := hT.exists_isTubeSolution hκ hdir K
  set L := |K'| + |K| / (2 * κ)
  have hL : 0 ≤ L := by positivity
  obtain ⟨C, hC, hE⟩ := exists_energy_le hκ L
  set V := ∫ y, |K| ∂frameVolume e
  obtain ⟨M, hM⟩ := exists_int_gt (((E + V) / (2 * T.period) + C) / (2 * Real.pi))
  obtain ⟨η₁, hη₁, h₁⟩ := VortexLine.exists_forall_degree hκ hg h T.period_pos hν L M
  have hR := T.radius_pos
  refine ⟨M.toNat, min η₁ (min 1 (T.radius / 2)), by positivity, fun η hη ε hε => ?_⟩
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨ρ₁, h₁⟩ := h₁ η ⟨hη0, hη.1⟩ ε hε
  obtain ⟨ρ₃, h₃⟩ := hE η ⟨hη0, hη.2.1⟩
  refine ⟨max ρ₁ (max ρ₃ (L + 1)), fun ρ r hρ hr x hx hxE hxU => ?_⟩
  simp only [max_le_iff] at hρ
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsol₀ := hK' ρ r hρ1 hr x hx.isPath hx.norm_alpha_sq_le hx.norm_beta_sq_le
    hx.gradientNorm_alpha_sq_le hx.gradientNorm_beta_le
  have hηρ : 2 * η * ρ ≤ T.radius * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0.le
  have hsol := hsol₀.mono (K' := L) (d' := 2 * η * ρ) hρ0
    ((le_abs_self K').trans (le_add_of_nonneg_right (by positivity))) hL hηρ
  have hz {z : ℂ} {d : ℝ} (hz : ‖z‖ < d * ρ) : ‖z / ρ‖ < d := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, div_lt_iff₀ hρ0]
  have hsc (t : ℝ) {z : ℂ} (h : ‖z‖ < 2 * η) : ‖(ρ * z : ℂ)‖ < 2 * η * ρ ∧
      ‖alphaPath he u v (fun _ => x) 0 (T (t, z))‖ = ‖T.firstSection x ρ t (ρ * z)‖ := by
    have h1 : (ρ * z : ℂ) / ρ = z := mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ0.ne')
    have h2 : ‖(ρ * z : ℂ)‖ < 2 * η * ρ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, mul_comm]
      exact mul_lt_mul_of_pos_right h hρ0
    refine ⟨h2, ?_⟩
    rw [← (hT.norm_letters (x := x) hρ0 (h2.trans_le hηρ)).1, h1]
  have hann (t : ℝ) (z : ℂ) (h1 : η * ρ ≤ ‖z‖) (h2 : ‖z‖ < T.radius * ρ) :
      1 - ‖T.firstSection x ρ t z‖ ^ 2 ≤ L / ρ ^ 2 := by
    have h3 := hxU (t, z / ρ) (by
      rwa [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, le_div_iff₀ hρ0]) (hz h2)
    rw [(hT.norm_letters (x := x) hρ0 h2).1] at h3
    refine h3.trans ?_
    rw [hr, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ρ)
    exact (div_le_div_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (le_add_of_nonneg_left (abs_nonneg K'))
  have hann0 (t : ℝ) (z : ℂ) (h1 : η * ρ ≤ ‖z‖) (h2 : ‖z‖ < T.radius * ρ) :
      T.firstSection x ρ t z ≠ 0 := fun h3 => by
    have h4 := hann t z h1 h2
    rw [h3, norm_zero, le_div_iff₀ (by positivity)] at h4
    nlinarith [hρ.2.2]
  have hcont := hsol₀.contDiffOn_first.continuousOn
  obtain ⟨m, hm⟩ := exists_hasWinding (mul_pos hη0 hρ0) (hcont.mono fun p hp => hp.2) hann0
  have hmM : m ≤ M := by
    have hα : Continuous (alphaPath he u v (fun _ => x) 0) :=
      ((isSmoothFunctionFamily_alphaPath hdir hv hx.isPath.smooth).contMDiff 0).continuous
    set f : Y → ℝ := fun y => r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2)
    have hf : Continuous f := continuous_const.mul (continuous_const.sub (hα.norm.pow 2))
    have h4 (t : ℝ) : 2 * (2 * Real.pi * m - C * η) ≤ ∫ z in ball 0 (2 * η), f (T (t, z)) := by
      have h5 := (h₃ ρ hρ.2.1 _ _ _ _ _ _ hsol t m ((hm t).mono hηρ)
        (fun z h1 h2 => hann t z h1 (h2.trans_le hηρ)) _ measurableSet_ball subset_rfl).2
          (ball_subset_ball (by nlinarith))
      have h6 := Measure.setIntegral_comp_smul_of_pos volume
        (fun z => r * (1 - ‖T.firstSection x ρ t z‖ ^ 2)) (ball 0 (2 * η)) hρ0
      rw [_root_.smul_ball hρ0.ne', smul_zero, Real.norm_of_nonneg hρ0.le, mul_comm ρ,
        finrank_real_complex, integral_const_mul] at h6
      rw [integral_const_mul] at h5
      have h7 : ∫ z in ball 0 (2 * η), f (T (t, z)) =
          ∫ z in ball 0 (2 * η), r * (1 - ‖T.firstSection x ρ t (ρ • z)‖ ^ 2) :=
        setIntegral_congr_fun measurableSet_ball fun z hz =>
          congrArg (fun a => r * (1 - a ^ 2)) (hsc t (mem_ball_zero_iff.1 hz)).2
      rw [h7, integral_const_mul, h6, integral_const_mul, hr, smul_eq_mul]
      field_simp
      linarith
    have h5 := T.period_mul_le he hf (by linarith : 2 * η ≤ T.radius) h4
    have h6 : ∫ y in T.image (2 * η), f y ∂frameVolume e ≤ E + V := by
      have := isLocallyFiniteMeasure_frameVolume he
      have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
      have h7 (y : Y) : 0 ≤ f y + |K| := by
        have h8 := hx.norm_alpha_sq_le y
        rw [← sub_le_iff_le_add', le_div_iff₀ hr0] at h8
        simp only [f]
        linarith [le_abs_self K]
      have h9 : Integrable f (frameVolume e) :=
        hf.integrable_of_hasCompactSupport (.of_compactSpace f)
      have h8 := setIntegral_le_integral (s := T.image (2 * η)) (h9.add (integrable_const |K|))
        (ae_of_all _ h7)
      have h10 : 0 ≤ ∫ y in T.image (2 * η), |K| ∂frameVolume e := by positivity
      rw [integral_add' h9 (integrable_const |K|),
        integral_add' h9.integrableOn (integrable_const |K|).integrableOn] at h8
      linarith
    have h7 : (m : ℝ) < M := by
      refine lt_of_le_of_lt ?_ hM
      have hp := T.period_pos
      rw [le_div_iff₀ (by positivity), ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      have h8 : C * η ≤ C := mul_le_of_le_one_right hC hη.2.1
      nlinarith
    exact_mod_cast h7.le
  obtain ⟨d, rfl, hd, h4⟩ := h₁ ρ hρ.1 _ _ _ _ hsol (fun t z h5 => by
    have h6 := T.apply_add_int_mul (p := (t, z / ρ)) 1 ((hz h5).trans_le (by linarith))
    rw [Int.cast_one, one_mul] at h6
    simp only [firstSection, secondSection, h6, and_self]) m hmM (fun t => (hm t).mono hηρ)
      fun t z h1 h2 => hann t z h1 (h2.trans_le hηρ)
  refine ⟨d, by omega, hd, fun s hs => ⟨_, (hm 0).hasTurns (s := s * ρ) (mul_pos hη0 hρ0)
    (hcont.comp (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop) fun z hz => hz.2) (hann0 0)
    ⟨mul_le_mul_of_nonneg_right hs.1 hρ0.le, mul_lt_mul_of_pos_right hs.2 hρ0⟩, fun t => ?_⟩,
    fun p hp => ?_⟩
  · have h6 : ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ < T.radius := by
      have h7 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
      rw [norm_mul, h7, norm_real, Real.norm_of_nonneg (hη0.le.trans hs.1), mul_one]
      exact hs.2
    have h7 : ((s * ρ : ℝ) * exp (2 * Real.pi * t * I) / ρ : ℂ) =
        s * exp (2 * Real.pi * t * I) := by
      have := ofReal_ne_zero.2 hρ0.ne'
      push_cast
      field_simp
    rw [hT.alphaPath_eq (p := (0, _)) h6, firstSection, h7, orbitSpinor, neg_neg]
  · have h5 := h4 p.1 _ (hsc p.1 hp).1
    rwa [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, ← (hsc p.1 hp).2] at h5

end LinearTube

end SeibergWitten.VortexLine
