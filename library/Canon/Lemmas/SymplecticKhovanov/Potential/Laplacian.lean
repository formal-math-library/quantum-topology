import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Levi
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Powers of the modulus on the complex line

The smooth maximum of the power `|z| ^ β` and a small multiple of `(1 + |z| ^ 2) ^ (β / 2)` has a
positive Laplacian and is the power of the modulus far out, up to a constant.

## Main results

* `SymplecticKhovanov.levi_eq_laplacian`
* `SymplecticKhovanov.levi_norm_rpow`, `SymplecticKhovanov.levi_one_add_rpow`
* `SymplecticKhovanov.exists_smoothing`
-/

open Filter Set Topology SeidelSmith
open scoped ContDiff InnerProductSpace Laplacian

noncomputable section

namespace SymplecticKhovanov

/-- The differential of a power of the modulus. -/
theorem fderiv_norm_rpow' {β : ℝ} (hβ : 1 < β) (z w : ℂ) :
    fderiv ℝ (fun x : ℂ => ‖x‖ ^ β) z w = β * ‖z‖ ^ (β - 2) * ⟪z, w⟫_ℝ := by
  rw [fderiv_norm_rpow z hβ]
  simp

/-- The Levi form of a function of the square of the modulus. -/
theorem levi_radial {F F' : ℝ → ℝ} {F'' : ℝ} {z : ℂ}
    (h1 : ∀ᶠ s in 𝓝 (‖z‖ ^ 2), HasDerivAt F (F' s) s) (h2 : HasDerivAt F' F'' (‖z‖ ^ 2)) (w : ℂ) :
    levi (fun x : ℂ => F (‖x‖ ^ 2)) z w = 4 * (F' (‖z‖ ^ 2) + ‖z‖ ^ 2 * F'') * ‖w‖ ^ 2 := by
  have e : fderiv ℝ (fun x : ℂ => F (‖x‖ ^ 2)) =ᶠ[𝓝 z]
      fun x => (2 * F' (‖x‖ ^ 2)) • innerSL ℝ x := by
    have h0 : Tendsto (fun x : ℂ => ‖x‖ ^ 2) (𝓝 z) (𝓝 (‖z‖ ^ 2)) :=
      (by fun_prop : Continuous _).tendsto z
    filter_upwards [h0.eventually h1] with x hx
    have h : HasFDerivAt (fun x : ℂ => F (‖x‖ ^ 2)) _ x :=
      hx.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [h.fderiv]
    module
  have h3 : ∀ v, fderiv ℝ (fderiv ℝ fun x : ℂ => F (‖x‖ ^ 2)) z v v =
      2 * F' (‖z‖ ^ 2) * ‖v‖ ^ 2 + 4 * F'' * ⟪z, v⟫_ℝ ^ 2 := fun v => by
    have h : HasFDerivAt (fun x : ℂ => (2 * F' (‖x‖ ^ 2)) • innerSL ℝ x) _ z :=
      ((h2.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul 2).smul
        (innerSL ℝ (E := ℂ)).hasFDerivAt
    have h7 : innerSL ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have h8 : innerSL ℝ z v = ⟪z, v⟫_ℝ := rfl
    rw [e.fderiv_eq, h.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      nsmul_eq_mul, Function.comp_apply, h7, h8]
    ring
  have h5 : ⟪z, w⟫_ℝ ^ 2 + ⟪z, Complex.I • w⟫_ℝ ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.inner, Complex.normSq_apply]
    ring
  rw [levi, h3, h3, norm_smul, Complex.norm_I, one_mul]
  linear_combination 4 * F'' * h5

/-- A power of the modulus as one of its square. -/
theorem norm_rpow_eq (x : ℂ) (γ : ℝ) : ‖x‖ ^ (2 * γ) = (‖x‖ ^ 2) ^ γ := by
  rw [← Real.rpow_natCast_mul (norm_nonneg x)]
  norm_num

/-- The Levi form of a power of the modulus. -/
theorem levi_norm_rpow {β : ℝ} {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    levi (fun x : ℂ => ‖x‖ ^ β) z w = β ^ 2 * ‖z‖ ^ (β - 2) * ‖w‖ ^ 2 := by
  have hz' : ‖z‖ ^ 2 ≠ 0 := by positivity
  obtain ⟨γ, rfl⟩ : ∃ γ, β = 2 * γ := ⟨β / 2, by ring⟩
  simp only [norm_rpow_eq]
  rw [levi_radial ((eventually_ne_nhds hz').mono fun s hs => Real.hasDerivAt_rpow_const (Or.inl hs))
    ((Real.hasDerivAt_rpow_const (Or.inl hz')).const_mul γ), show 2 * γ - 2 = 2 * (γ - 1) by ring,
    norm_rpow_eq, Real.rpow_sub_one hz' (γ - 1)]
  field_simp
  ring

/-- On the complex line the Levi form is a multiple of the Laplacian. -/
theorem levi_eq_laplacian {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (z w : ℂ) :
    levi φ z w = ‖w‖ ^ 2 * Δ φ z := by
  have hs : IsSymmSndFDerivAt ℝ φ z := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, levi]
  obtain ⟨a, b⟩ := w
  have h1 : (⟨a, b⟩ : ℂ) = a • (1 : ℂ) + b • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : Complex.I • (⟨a, b⟩ : ℂ) = (-b) • (1 : ℂ) + a • Complex.I := by
    apply Complex.ext <;> simp
  rw [h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hs.eq Complex.I 1, ← h1, Complex.sq_norm, Complex.normSq_mk]
  ring

/-- The Levi form of a power of `1 + |z| ^ 2`. -/
theorem levi_one_add_rpow (γ : ℝ) (z w : ℂ) : levi (fun x : ℂ => (1 + ‖x‖ ^ 2) ^ γ) z w =
    4 * γ * (1 + γ * ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (γ - 2) * ‖w‖ ^ 2 := by
  have h0 : ∀ {s : ℝ} (δ : ℝ), -1 < s →
      HasDerivAt (fun s : ℝ => (1 + s) ^ δ) (δ * (1 + s) ^ (δ - 1)) s := fun δ hs => by
    simpa using ((hasDerivAt_id _).const_add 1).rpow_const (p := δ)
      (Or.inl (by simp only [id]; linarith))
  have hz : -1 < ‖z‖ ^ 2 := neg_one_lt_zero.trans_le (by positivity)
  have hz' : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [levi_radial (F := fun s => (1 + s) ^ γ) ((eventually_gt_nhds hz).mono fun s hs => h0 γ hs)
    ((h0 (γ - 1) hz).const_mul γ), show γ - 1 - 1 = γ - 2 by ring,
    show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one hz']
  ring

/-- **Powers of the modulus can be smoothed** near the origin so that the Laplacian is positive, by
functions of the modulus. -/
theorem exists_smoothing_norm {β : ℝ} (hβ : 0 < β) : ∃ φ : ℂ → ℝ, (∀ z, φ z = φ ‖z‖) ∧
    ContDiff ℝ ∞ φ ∧ HasCompactSupport (fun z => φ z - ‖z‖ ^ β) ∧ ∀ z, 0 < Δ φ z := by
  obtain ⟨γ, rfl⟩ : ∃ γ, β = 2 * γ := ⟨β / 2, by ring⟩
  have hγ : 0 < γ := by linarith
  let ε : ℝ := (2 ^ γ)⁻¹ / 2
  have hε : 0 < ε := by positivity
  let u : ℂ → ℝ := fun z => ε * (1 + ‖z‖ ^ 2) ^ γ + 1
  let w : ℂ → ℝ := fun z => Real.smoothTransition (2 * ‖z‖ ^ 2 - 1) * (‖z‖ ^ 2) ^ γ
  have hn : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have hg : ContDiff ℝ ∞ fun z : ℂ => (1 + ‖z‖ ^ 2) ^ γ :=
    (contDiff_const.add hn).rpow_const_of_ne fun z => by positivity
  have hu : ContDiff ℝ ∞ u := (contDiff_const.mul hg).add contDiff_const
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hn.continuous.continuousAt.eventually_lt (g := fun _ => 1 / 2)
        continuousAt_const (by simp)] with x hx
      exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul hn).sub contDiff_const)).contDiffAt.mul
          (hn.contDiffAt.rpow_const_of_ne (by positivity))
  -- far out the second function is the power
  have h1 : ∀ z : ℂ, 1 ≤ ‖z‖ → w z = ‖z‖ ^ (2 * γ) := fun z hz => by
    have : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
    simp only [w]
    rw [norm_rpow_eq, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have h2 : ∀ z : ℂ, u z < w z → 1 < ‖z‖ := fun z hz => by
    by_contra! h
    have h3 : w z ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _) (by positivity)
      (Real.rpow_le_one (by positivity) (pow_le_one₀ (norm_nonneg z) h) hγ.le)
    have h4 : 0 < ε * (1 + ‖z‖ ^ 2) ^ γ := by positivity
    have h5 : u z = ε * (1 + ‖z‖ ^ 2) ^ γ + 1 := rfl
    linarith
  have h3 : ∃ R, ∀ z : ℂ, R ≤ ‖z‖ → 1 ≤ ‖z‖ ∧ u z + 1 < w z := by
    obtain ⟨R, hR⟩ := eventually_atTop.1
      ((tendsto_rpow_atTop (by positivity : 0 < 2 * γ)).eventually_gt_atTop 4)
    refine ⟨max R 1, fun z hz => ?_⟩
    have h4 := (le_max_right _ _).trans hz
    have h5 := hR _ ((le_max_left _ _).trans hz)
    refine ⟨h4, ?_⟩
    have h6 : (1 + ‖z‖ ^ 2) ^ γ ≤ 2 ^ γ * ‖z‖ ^ (2 * γ) := by
      rw [norm_rpow_eq, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith [one_le_pow₀ (n := 2) h4]) hγ.le
    have h7 : ε * (1 + ‖z‖ ^ 2) ^ γ ≤ ‖z‖ ^ (2 * γ) / 2 :=
      (mul_le_mul_of_nonneg_left h6 hε.le).trans_eq (by simp only [ε]; field_simp)
    rw [h1 z h4]
    simp only [u]
    linarith
  obtain ⟨R, hR⟩ := h3
  have hφ : ContDiff ℝ ∞ fun z => softMax u w z - (ramp 1 - 1) :=
    (hu.add (contDiff_ramp.comp (hw.sub hu))).sub contDiff_const
  refine ⟨fun z => softMax u w z - (ramp 1 - 1), fun z => by simp [softMax, u, w], hφ,
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨h4, h5⟩ := hR z (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hz)).le)
    have h6 := (softMax_eventuallyEq_right hu.continuous hw.continuous h5).self_of_nhds
    simp only [h6, h1 z h4]
    ring
  · have h4 := levi_eq_laplacian (contDiff_infty.1 hφ 2) z 1
    rw [levi_sub_const, norm_one, one_pow, one_mul] at h4
    rw [← h4]
    refine levi_softMax_pos (contDiff_infty.1 hu 2) (contDiff_infty.1 hw 2) (fun _ => ?_)
      fun h => ?_
    · have h5 : levi u z 1 = ε * levi (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ γ) z 1 := by
        rw [← levi_const_mul (contDiff_infty.1 hg 2)]
        have := levi_sub_const (u := fun z => u z) (y := z) (v := 1) 1
        rw [← this]
        simp [u]
      rw [h5, levi_one_add_rpow, norm_one]
      positivity
    · have h5 := h2 z h
      have h6 : w =ᶠ[𝓝 z] fun x => ‖x‖ ^ (2 * γ) :=
        ((continuous_norm.tendsto z).eventually (lt_mem_nhds h5)).mono fun x hx => h1 x hx.le
      have h7 : 0 < ‖z‖ := one_pos.trans h5
      rw [levi_congr h6, levi_norm_rpow (norm_pos_iff.1 h7), norm_one]
      positivity

theorem exists_smoothing {β : ℝ} (hβ : 0 < β) : ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧
    HasCompactSupport (fun z => φ z - ‖z‖ ^ β) ∧ ∀ z, 0 < Δ φ z :=
  (exists_smoothing_norm hβ).imp fun _ h => h.2

end SymplecticKhovanov
