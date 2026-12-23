/-
The solutions along a line of zeros depend smoothly on the constant.
-/
import Canon.Lemmas.Analysis.SuperpositionOperator
import Canon.Lemmas.SeibergWitten.PlaneVortex.BarrierResolvent
import Canon.Lemmas.SeibergWitten.ZeroLine.Comparison
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smooth families of solutions along a line of zeros

Let `g` be the potential for a constant `c`, and `b` a barrier for the linearised equation.  The
potentials for nearby constants, moved by small vectors, are `g + b y` with small bounded functions
`y`.  The equation for `y` is a smooth equation in the Banach space of bounded functions, with an
invertible derivative at zero.  So `y` is a smooth function of the constant and the vector.

## Main results

* `SeibergWitten.ZeroLine.IsPotential.exists_family`: the potentials near a given one.
* `SeibergWitten.ZeroLine.contDiff_of_isPotential`: the potential is smooth in both variables.
* `SeibergWitten.ZeroLine.contDiff_potential`: so are the potentials for a smooth constant.
-/

open Filter InnerProductSpace Laplacian Real SeibergWitten.PlaneVortex Topology
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c : ℝ} {m : ℂ} {g : ℂ → ℝ}

/-- The function `(exp (2 b y) - 1) / b` of a bounded function `y`. -/
private theorem exists_exp_div {X : Type*} (b : lp (fun _ : X => ℝ) ∞) (hb : ∀ x, 0 < b x) :
    ∃ E : lp (fun _ : X => ℝ) ∞ → lp (fun _ : X => ℝ) ∞, ContDiff ℝ ∞ E ∧
      HasFDerivAt E ((2 : ℝ) • (1 : lp (fun _ : X => ℝ) ∞ →L[ℝ] lp (fun _ : X => ℝ) ∞)) 0 ∧
        ∀ y x, b x * E y x = exp (2 * (b x * y x)) - 1 := by
  let F (k : ℕ) (x : X) (t : ℝ) : ℝ := Nat.casesOn k ((exp (2 * (b x * t)) - 1) / b x)
    fun k => 2 * (2 * b x) ^ k * exp (2 * (b x * t))
  have he (x : X) (t : ℝ) :
      HasDerivAt (fun t => exp (2 * (b x * t))) (exp (2 * (b x * t)) * (2 * b x)) t := by
    simpa using (((hasDerivAt_id t).const_mul (b x)).const_mul 2).exp
  have hbn (x : X) : b x ≤ ‖b‖ := (le_abs_self _).trans (lp.norm_apply_le_norm (by simp) b x)
  have hle (x : X) {t R : ℝ} (ht : |t| ≤ R) : exp (2 * (b x * t)) ≤ exp (2 * (‖b‖ * R)) := by
    have h1 := hb x
    have h2 : b x * t ≤ ‖b‖ * R :=
      (mul_le_mul_of_nonneg_left ((le_abs_self t).trans ht) h1.le).trans
        (mul_le_mul_of_nonneg_right (hbn x) ((abs_nonneg t).trans ht))
    gcongr
  obtain ⟨N, hN, hNs, hN'⟩ := SuperpositionOperator.exists_contDiff (F := F)
    (fun k x t => by
      cases k with
      | zero =>
        refine (((he x t).sub_const 1).div_const (b x)).congr_deriv ?_
        simp only [F, pow_zero, mul_one]
        field_simp [(hb x).ne']
      | succ k =>
        refine ((he x t).const_mul (2 * (2 * b x) ^ k)).congr_deriv ?_
        simp only [F]
        ring)
    fun k R => by
      cases k with
      | zero =>
        refine ⟨2 * R * exp (2 * (‖b‖ * R)), fun x t ht => ?_⟩
        have h1 := hle x ht
        have h2 := hle x (abs_zero.trans_le ((abs_nonneg t).trans ht))
        have h3 : |2 * (b x * t)| ≤ 2 * (b x * R) := by
          rw [abs_mul, abs_mul, abs_two, abs_of_pos (hb x)]
          have := (hb x).le
          gcongr
        have h4 := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2 * (b x * t))))
          (exp_pos (2 * (b x * t))).le
        rw [← exp_add, neg_add_cancel, exp_zero] at h4
        have h5 := add_one_le_exp (2 * (b x * t))
        rw [mul_zero, mul_zero, exp_zero] at h2
        change |(exp (2 * (b x * t)) - 1) / b x| ≤ _
        rw [abs_div, abs_of_pos (hb x), div_le_iff₀ (hb x)]
        have h6 := abs_le.1 h3
        have h7 : 0 ≤ 2 * (b x * R) := (abs_nonneg _).trans h3
        refine abs_le.2 ⟨by nlinarith, ?_⟩
        have h8 := mul_le_mul h6.2 h1 (exp_pos _).le h7
        linarith
      | succ k =>
        refine ⟨2 * (2 * ‖b‖) ^ k * exp (2 * (‖b‖ * R)), fun x t ht => ?_⟩
        have h1 := hb x
        change |2 * (2 * b x) ^ k * exp (2 * (b x * t))| ≤ _
        rw [abs_of_pos (by positivity)]
        have h2 := hle x ht
        have h3 := hbn x
        gcongr
  refine ⟨N 0, hNs 0, (hN' 0 0).congr_fderiv ?_, fun y x => ?_⟩
  · ext f x
    change N 1 0 x * f x = 2 * f x
    rw [hN]
    simp [F]
  · rw [hN]
    exact mul_div_cancel₀ _ (hb x).ne'

/-- Small solutions of the equation for the change of the potential depend smoothly on the
parameters. -/
private theorem exists_implicit {Y : Type*} [NormedCommRing Y] [NormedAlgebra ℝ Y]
    [CompleteSpace Y] (T : Y →L[ℝ] Y) (A B b : Y) {E : Y → Y} (hE : ContDiff ℝ ∞ E) (hE0 : E 0 = 0)
    (hE' : HasFDerivAt E ((2 : ℝ) • (1 : Y →L[ℝ] Y)) 0) :
    ∃ φ : Y × Y → Y, ContDiffAt ℝ ∞ φ 0 ∧ ∀ᶠ p in 𝓝 (0 : (Y × Y) × Y),
      p.2 + T (A * (E p.2 - (2 : ℝ) • p.2) - B * (E (-p.2) + (2 : ℝ) • p.2) +
        p.1.1 * (1 + b * E p.2) - p.1.2) = 0 → φ p.1 = p.2 := by
  let F (p : (Y × Y) × Y) : Y := p.2 + T (A * (E p.2 - (2 : ℝ) • p.2) -
    B * (E (-p.2) + (2 : ℝ) • p.2) + p.1.1 * (1 + b * E p.2) - p.1.2)
  have hF : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ fun p : (Y × Y) × Y => E p.2 := hE.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : (Y × Y) × Y => E (-p.2) := hE.comp contDiff_snd.neg
    exact contDiff_snd.add (T.contDiff.comp (((((contDiff_const.mul
      (h1.sub (contDiff_snd.const_smul _))).sub (contDiff_const.mul
        (h2.add (contDiff_snd.const_smul _)))).add ((contDiff_fst.comp contDiff_fst).mul
          (contDiff_const.add (contDiff_const.mul h1)))).sub (contDiff_snd.comp contDiff_fst))))
  have hF0 : F 0 = 0 := by simp [F, hE0]
  have h2 : HasFDerivAt (fun v : Y => F (0, v)) (1 : Y →L[ℝ] Y) 0 := by
    have h1 : HasFDerivAt (fun v : Y => E v - (2 : ℝ) • v) (0 : Y →L[ℝ] Y) 0 := by
      refine (hE'.sub ((hasFDerivAt_id (𝕜 := ℝ) (0 : Y)).const_smul (2 : ℝ))).congr_fderiv ?_
      ext v
      simp
    have h2 : HasFDerivAt (fun v : Y => E (-v) + (2 : ℝ) • v) (0 : Y →L[ℝ] Y) 0 := by
      have h3 : HasFDerivAt E ((2 : ℝ) • (1 : Y →L[ℝ] Y)) (-0) := by rwa [neg_zero]
      refine ((h3.comp (0 : Y) (hasFDerivAt_id (𝕜 := ℝ) (0 : Y)).neg).add
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : Y)).const_smul (2 : ℝ))).congr_fderiv ?_
      ext v
      simp
    refine (((hasFDerivAt_id (𝕜 := ℝ) (0 : Y)).add (T.hasFDerivAt.comp (0 : Y)
      ((h1.const_mul A).sub (h2.const_mul B)))).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun v => ?_)
    · ext v
      simp
    · simp [F]
  have h3 : fderiv ℝ F 0 ∘L .inr ℝ (Y × Y) Y = (1 : Y →L[ℝ] Y) := by
    refine HasFDerivAt.unique ?_ h2
    exact (hF.differentiable (by simp) (0 : (Y × Y) × Y)).hasFDerivAt.comp (0 : Y)
      (ContinuousLinearMap.inr ℝ (Y × Y) Y).hasFDerivAt
  have h4 := hF.contDiffAt (x := (0 : (Y × Y) × Y))
  have h5 : (fderiv ℝ F 0 ∘L .inr ℝ (Y × Y) Y).IsInvertible := by
    rw [h3]
    exact .of_inverse (g := 1) rfl rfl
  refine ⟨h4.implicitFunction (by simp) h5, h4.contDiffAt_implicitFunction (by simp) _, ?_⟩
  filter_upwards [h4.eventually_apply_eq_iff_implicitFunction (by simp) h5] with p hp h
  exact hp.1 (by rw [hF0]; exact h)

/-- Bounded functions are members of the space of bounded functions. -/
private theorem memℓp_of_abs_le {X : Type*} {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : Memℓp f ∞ :=
  memℓp_infty ⟨C, by
    rintro _ ⟨x, rfl⟩
    exact h x⟩

/-- **All potentials near a given one**, up to small translations, come from one smooth function
with values in the bounded functions. -/
theorem IsPotential.exists_family (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) :
    ∃ (b : ℂ → ℝ) (C : ℝ) (Φ : ℝ × ℂ → lp (fun _ : ℂ => ℝ) ∞),
      (∀ z, 0 < b z ∧ (1 + ‖z‖) * b z ≤ C) ∧ ContDiffAt ℝ ∞ Φ (c, 0) ∧
        ∀ᶠ p in 𝓝 (c, (0 : ℂ)), ∀ g', IsPotential κ p.1 m g' →
          ∀ z, g' (z + p.2) = g z + b z * Φ p z := by
  obtain ⟨C, hC, hz⟩ := h.exists_bounds hm
  obtain ⟨b, hb, hb0, hlim, ⟨C', hC'⟩, hbar⟩ := h.exists_barrier hκ hm
  have hbC (z : ℂ) : b z ≤ C' :=
    (le_mul_of_one_le_left (hb0 z).le (by linarith [norm_nonneg z])).trans (hC' z)
  have hC0 : 0 < C' := (hb0 0).trans_le (hbC 0)
  let α (z : ℂ) : ℝ := ‖z‖ ^ 2 * exp (2 * g z)
  let β (z : ℂ) : ℝ := ‖m‖ ^ 2 * exp (-(2 * g z))
  have hα (z : ℂ) : 0 ≤ α z := by positivity
  have hβ (z : ℂ) : 0 ≤ β z := by positivity
  have hαb (z : ℂ) : κ * (α z * b z) + κ * (β z * b z) ≤ κ * (C * C') := by
    rw [← mul_add, ← add_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hz z).2.1 (hb0 z).le).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hC' z) hC.le))) hκ.le
  have hα' (z : ℂ) : 0 ≤ κ * (α z * b z) := mul_nonneg hκ.le (mul_nonneg (hα z) (hb0 z).le)
  have hβ' (z : ℂ) : 0 ≤ κ * (β z * b z) := mul_nonneg hκ.le (mul_nonneg (hβ z) (hb0 z).le)
  have hX {t : ℂ → ℝ} (ht : ∀ z, |t z| ≤ 1 + ‖z‖) (z : ℂ) : |t z * exp (2 * g z)| ≤ C := by
    rw [abs_mul, abs_exp]
    exact (mul_le_mul_of_nonneg_right (ht z) (exp_pos _).le).trans (hz z).1
  -- elements of the space of bounded functions
  let bY : lp (fun _ : ℂ => ℝ) ∞ :=
    ⟨b, memℓp_of_abs_le fun z => (abs_of_pos (hb0 z)).trans_le (hbC z)⟩
  let A : lp (fun _ : ℂ => ℝ) ∞ := ⟨fun z => κ * (α z * b z), memℓp_of_abs_le fun z =>
    (abs_of_nonneg (hα' z)).trans_le ((le_add_of_nonneg_right (hβ' z)).trans (hαb z))⟩
  let B : lp (fun _ : ℂ => ℝ) ∞ := ⟨fun z => κ * (β z * b z), memℓp_of_abs_le fun z =>
    (abs_of_nonneg (hβ' z)).trans_le ((le_add_of_nonneg_left (hα' z)).trans (hαb z))⟩
  let X₁ : lp (fun _ : ℂ => ℝ) ∞ := ⟨fun z => z.re * exp (2 * g z),
    memℓp_of_abs_le (hX fun z => (Complex.abs_re_le_norm z).trans (by linarith))⟩
  let X₂ : lp (fun _ : ℂ => ℝ) ∞ := ⟨fun z => z.im * exp (2 * g z),
    memℓp_of_abs_le (hX fun z => (Complex.abs_im_le_norm z).trans (by linarith))⟩
  let X₃ : lp (fun _ : ℂ => ℝ) ∞ := ⟨fun z => 1 * exp (2 * g z),
    memℓp_of_abs_le (hX fun z => abs_one.trans_le (by linarith [norm_nonneg z]))⟩
  let L (p : ℝ × ℂ) : lp (fun _ : ℂ => ℝ) ∞ × lp (fun _ : ℂ => ℝ) ∞ :=
    ((κ * (2 * p.2.re)) • X₁ + (κ * (2 * p.2.im)) • X₂ + (κ * ‖p.2‖ ^ 2) • X₃, (κ * (p.1 - c)) • 1)
  have hL : ContDiff ℝ ∞ L := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
    exact (((((contDiff_const.mul (contDiff_const.mul h1)).smul contDiff_const).add
      ((contDiff_const.mul (contDiff_const.mul h2)).smul contDiff_const)).add
        ((contDiff_const.mul h3).smul contDiff_const))).prodMk
          ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).smul contDiff_const)
  have hL0 : L (c, 0) = 0 := by simp [L]
  have hL1 (p : ℝ × ℂ) (z : ℂ) :
      (L p).1 z = κ * ((‖z + p.2‖ ^ 2 - ‖z‖ ^ 2) * exp (2 * g z)) := by
    have h1 : ‖z + p.2‖ ^ 2 - ‖z‖ ^ 2 = 2 * p.2.re * z.re + 2 * p.2.im * z.im + ‖p.2‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      ring
    change κ * (2 * p.2.re) * (z.re * exp (2 * g z)) + κ * (2 * p.2.im) * (z.im * exp (2 * g z)) +
      κ * ‖p.2‖ ^ 2 * (1 * exp (2 * g z)) = _
    rw [h1]
    ring
  have hL2 (p : ℝ × ℂ) (z : ℂ) : (L p).2 z = κ * (p.1 - c) := mul_one _
  obtain ⟨T, hT⟩ := exists_resolvent_of_barrier (P := fun z => 2 * κ * (α z + β z))
    (fun z => mul_nonneg (by positivity) (add_nonneg (hα z) (hβ z))) (contDiff_infty.1 hb 2) hb0
    hlim fun z => (hbar z).trans (by
      have h1 : κ * (α z + β z) * b z = κ * (α z * b z) + κ * (β z * b z) := by ring
      linarith [hα' z, hβ' z])
  obtain ⟨E, hE, hE', hEb⟩ := exists_exp_div bY hb0
  have hE0 : E 0 = 0 := Subtype.ext (funext fun z => by
    have h1 := hEb 0 z
    rw [lp.coeFn_zero, Pi.zero_apply, mul_zero, mul_zero, exp_zero, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hb0 z).ne')
  obtain ⟨φ, hφ, hφ'⟩ := exists_implicit T A B bY hE hE0 hE'
  refine ⟨b, C', fun p => φ (L p), fun z => ⟨hb0 z, hC' z⟩,
    ContDiffAt.comp (c, (0 : ℂ)) (by rwa [hL0]) hL.contDiffAt, ?_⟩
  obtain ⟨ε, hε, hεφ⟩ := Metric.eventually_nhds_iff.1 hφ'
  have h1 : ∀ᶠ p in 𝓝 (c, (0 : ℂ)), ‖L p‖ < min (ε / 3) (1 / (6 * C')) :=
    hL.continuous.continuousAt.norm.eventually_lt_const (by
      change ‖L (c, 0)‖ < _
      rw [hL0, norm_zero]
      positivity)
  filter_upwards [h1] with p hp g' h' z
  obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp
  have hdiv {t : ℝ} (ht : |κ * t| ≤ ‖L p‖) : |t| ≤ ‖L p‖ / κ := by
    rwa [abs_mul, abs_of_pos hκ, ← le_div_iff₀' hκ] at ht
  have hx (z : ℂ) : |(‖z + p.2‖ ^ 2 - ‖z‖ ^ 2) * exp (2 * g z)| ≤ ‖L p‖ / κ := hdiv (by
    rw [← hL1]
    exact (lp.norm_apply_le_norm (by simp) (L p).1 z).trans (norm_fst_le _))
  have hc : |p.1 - c| ≤ ‖L p‖ / κ := hdiv (by
    rw [← hL2 p 0]
    exact (lp.norm_apply_le_norm (by simp) (L p).2 0).trans (norm_snd_le _))
  have hb3 (z : ℂ) : 3 * κ * (‖L p‖ / κ) * b z = 3 * ‖L p‖ * b z := by field_simp
  have hv (z : ℂ) : |g' (z + p.2) - g z| ≤ 3 * ‖L p‖ * b z := by
    rw [← hb3]
    refine h.abs_sub_le hκ hm h' hx hc hb hb0 hlim hbar (fun z => ?_) z
    rw [hb3]
    rw [lt_div_iff₀ (by positivity)] at hp2
    nlinarith [mul_le_mul_of_nonneg_left (hbC z) (norm_nonneg (L p))]
  let y : lp (fun _ : ℂ => ℝ) ∞ := ⟨fun z => (g' (z + p.2) - g z) / b z,
    memℓp_of_abs_le (C := 3 * ‖L p‖) fun z => by
      rw [abs_div, abs_of_pos (hb0 z), div_le_iff₀ (hb0 z)]
      exact hv z⟩
  have hby (z : ℂ) : b z * y z = g' (z + p.2) - g z := mul_div_cancel₀ _ (hb0 z).ne'
  have hy : ‖y‖ ≤ 3 * ‖L p‖ := lp.norm_le_of_forall_le (by positivity) fun z => by
    change |(g' (z + p.2) - g z) / b z| ≤ _
    rw [abs_div, abs_of_pos (hb0 z), div_le_iff₀ (hb0 z)]
    exact hv z
  clear_value y
  have h2 : φ (L p) = y := by
    refine hεφ (y := (L p, y)) ?_ ?_
    · rw [dist_zero_right]
      exact max_lt (by linarith [norm_nonneg (L p)]) (by linarith)
    · set f : lp (fun _ : ℂ => ℝ) ∞ := A * (E y - (2 : ℝ) • y) - B * (E (-y) + (2 : ℝ) • y) +
        (L p).1 * (1 + bY * E y) - (L p).2
      have hg2 : ContDiff ℝ 2 g := contDiff_infty.1 h.contDiff 2
      have hg2' : ContDiff ℝ 2 fun z => g' (z + p.2) :=
        (contDiff_infty.1 h'.contDiff 2).comp (contDiff_id.add contDiff_const)
      have h3 := hT (-f) (fun z => g' (z + p.2) - g z) (hg2'.sub hg2) (h.tendsto_sub hm h' hx)
        fun z => ?_
      · refine Subtype.ext (funext fun z => ?_)
        have h4 := h3 z
        rw [← hby, map_neg] at h4
        have h5 : -T f z = y z := mul_left_cancel₀ (hb0 z).ne' h4
        change y z + T f z = 0
        rw [← h5, neg_add_cancel]
      · have h4 : Δ (fun z => g' (z + p.2) - g z) z = Δ g' (z + p.2) - Δ g z := by
          have h5 : Δ (fun z => g' (z + p.2)) z = Δ g' (z + p.2) := by
            simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_right]
          rw [← h5]
          exact hg2'.contDiffAt.laplacian_sub hg2.contDiffAt
        have h5 : b z * E y z = exp (2 * (g' (z + p.2) - g z)) - 1 := by
          rw [← hby]
          exact hEb y z
        have h6 : b z * E (-y) z = exp (-(2 * (g' (z + p.2) - g z))) - 1 := by
          rw [← hby, ← mul_neg, ← mul_neg]
          exact hEb (-y) z
        have h7 : exp (2 * g' (z + p.2)) = exp (2 * g z) * exp (2 * (g' (z + p.2) - g z)) := by
          rw [← exp_add]
          ring_nf
        have h8 : exp (-(2 * g' (z + p.2))) =
            exp (-(2 * g z)) * exp (-(2 * (g' (z + p.2) - g z))) := by
          rw [← exp_add]
          ring_nf
        rw [h4, h'.laplacian_eq, h.laplacian_eq, h7, h8]
        change -(κ * (α z * b z) * (E y z - 2 * y z) - κ * (β z * b z) * (E (-y) z + 2 * y z) +
          (L p).1 z * (1 + b z * E y z) - (L p).2 z) = _
        rw [hL1, hL2]
        simp only [α, β]
        linear_combination -κ * (‖z + p.2‖ ^ 2 * exp (2 * g z)) * h5 +
          κ * (‖m‖ ^ 2 * exp (-(2 * g z))) * h6 +
            2 * κ * (‖z‖ ^ 2 * exp (2 * g z) + ‖m‖ ^ 2 * exp (-(2 * g z))) * hby z
  rw [h2, hby]
  ring

/-- **The potential depends smoothly on the constant and on the point.** -/
theorem contDiff_of_isPotential (hκ : 0 < κ) (hm : m ≠ 0) {G : ℝ → ℂ → ℝ}
    (hG : ∀ c, IsPotential κ c m (G c)) : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨c, a⟩ => ?_
  obtain ⟨b, C, Φ, -, hΦ, h⟩ := (hG c).exists_family hκ hm
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, p.2 - a) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have h2 : (c, a - a) = (c, 0) := by rw [sub_self]
  have h3 : Tendsto (fun p : ℝ × ℂ => (p.1, p.2 - a)) (𝓝 (c, a)) (𝓝 (c, 0)) :=
    h2 ▸ h1.continuous.tendsto (c, a)
  have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => G c a + b a * Φ (p.1, p.2 - a) a) (c, a) := by
    refine contDiffAt_const.add (contDiffAt_const.mul ?_)
    exact (lp.evalCLM ℝ (fun _ : ℂ => ℝ) ∞ a).contDiff.contDiffAt.comp (c, a)
      (ContDiffAt.comp (c, a) (by rwa [h2]) h1.contDiffAt)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h3.eventually h] with p hp
  rw [← hp _ (hG p.1), add_sub_cancel]

/-- The potentials for a smooth constant are a smooth family. -/
theorem contDiff_potential {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {c : B → ℝ}
    {g : B → ℂ → ℝ} (hκ : 0 < κ) (hm : m ≠ 0) (hc : ContDiff ℝ ∞ c)
    (hg : ∀ b, IsPotential κ (c b) m (g b)) : ContDiff ℝ ∞ fun p : B × ℂ => g p.1 p.2 := by
  choose G hG using fun c => exists_isPotential hκ hm c
  obtain rfl : g = fun b => G (c b) := funext fun b => (hG (c b)).eq hκ hm (hg b)
  exact (contDiff_of_isPotential hκ hm hG).comp ((hc.comp contDiff_fst).prodMk contDiff_snd)

end SeibergWitten.ZeroLine
