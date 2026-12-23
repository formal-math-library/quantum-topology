/-
The fields of solutions near a multiple core of an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreComparison
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeForm

/-!
# The fields of solutions near a multiple core

In a linear tube at an end with many sheets we consider the connection and the spinor of a solution
of the curvature equation, near the core and at a distance from the sheets that do not lie on it. Up
to gauge they are close to the field of the vortex with its zeros on the core.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_field_sub_le`: with the factor of the other sheets.
* `SeibergWitten.VortexEnd.IsSheets.exists_norm_sub_core_le`: up to gauge.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S ς : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The product over some of the sheets, in a tube. -/
theorem IsSheets.differentiableAt_prod (ha : IsSheets τ φ S a) {ν ρ s : ℝ} {p : ℝ × ℂ}
    (hs : S < ς * s) (K : Finset (Fin m)) :
    DifferentiableAt ℂ (fun c : ℂ × ℂ => ∏ i ∈ K, (c.2 - ρ * a i (ς * c.1)))
      (flatPoint ν ρ s p) := by
  refine ((ha.contDiffAt_prod (x := ς * (flatPoint ν ρ s p).1) ?_ (flatPoint ν ρ s p).2 ρ
    K).differentiableAt two_ne_zero).comp (flatPoint ν ρ s p)
      (f := fun c : ℂ × ℂ => ((ς * c.1, c.2) : ℂ × ℂ))
        ((differentiableAt_fst.const_mul _).prodMk differentiableAt_snd)
  simpa [flatPoint] using hs

/-- **The field of a solution** near a multiple core, with the other sheets at a distance. -/
theorem IsSheets.exists_norm_field_sub_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) (hκ : 0 < κ)
    (hς : ς = 1 ∨ ς = -1) {J : Finset (Fin m)} (hJ : ∀ i ∈ J, ∀ b, S < b.re → a i b = 0) {d : ℝ}
    (hd : 0 < d) (ν k : ℝ) : ∃ C ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
      IsNearPotential κ ρ τ φ S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ s p, S + d < ς * s →
      (∀ i ∉ J, d ≤ ‖exp (-(ν * p.1 * I)) * p.2 - a i ⟨ς * s, ς * p.1⟩‖) →
        let H (c : ℂ × ℂ) : ℂ := ∏ i ∈ Jᶜ, (c.2 - ρ * a i (ς * c.1))
        let c := flatPoint ν ρ s p
        H c ≠ 0 ∧
        ‖tubeForm ν k ρ (fun b => g (ς * b)) s p - tubeForm ν k ρ (fun b w =>
          potential κ (X ^ J.card) w - Real.log ‖H (b, w)‖) s p‖ ≤ C / ρ ∧
        ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p -
          (ρ * √(2 * κ) / ‖H c‖) • orbitSpinor (exp (k * p.1 * I) * H c *
            (c.2 ^ J.card * Real.exp (potential κ (X ^ J.card) c.2)))‖ ≤ C / ρ := by
  obtain ⟨C, ρ₀, h0, h⟩ := ha.exists_abs_sub_core_le hτ hκ hJ hd
  refine ⟨max (4 * |C|) (2 * √(2 * κ) * |C|), max ρ₀ |C|, h0.trans (le_max_left _ _),
    fun ρ g hρ hg hgv s p hs hp => ?_⟩
  intro H c
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le (h0.trans hρ1)
  have hc1 : ς * c.1 = ⟨ς * s, ς * p.1⟩ := by
    refine Complex.ext ?_ ?_ <;> simp [c, flatPoint]
  have hc2 : c.2 = ρ * (exp (-(ν * p.1 * I)) * p.2) := mul_assoc _ _ _
  obtain ⟨h1, h2⟩ := h ρ g hρ1 hg hgv (ς * c.1) (exp (-(ν * p.1 * I)) * p.2) (by rw [hc1]; exact hs)
    (by rwa [hc1])
  have hH : H c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => by
    rw [hc2, ← mul_sub]
    refine mul_ne_zero (ofReal_ne_zero.2 hρ0.ne') (norm_pos_iff.1 (hd.trans_le ?_))
    rw [hc1]
    exact hp i (Finset.mem_compl.1 hi)
  rw [← hc2] at h1 h2
  refine ⟨hH, ?_, ?_⟩
  · have hS : S < (ς * c.1).re := by
      rw [hc1]
      show S < ς * s
      linarith
    let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
      (ς • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
      rw [one_mul]
      refine max_le ?_ (norm_snd_le c)
      show ‖ς • c.1‖ ≤ ‖c‖
      rw [norm_smul]
      obtain rfl | rfl := hς <;> simpa using norm_fst_le c
    have h3 : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (L c) :=
      ((contDiffOn_infty.1 hg.contDiffOn 1).contDiffAt (((isOpen_lt continuous_const
        continuous_re).preimage continuous_fst).mem_nhds hS)).differentiableAt one_ne_zero
    have h4 : DifferentiableAt ℝ (fun c : ℂ × ℂ => potential κ (X ^ J.card) c.2 -
        Real.log ‖∏ i ∈ Jᶜ, (c.2 - ρ * a i c.1)‖) (L c) := by
      refine DifferentiableAt.sub ?_ (DifferentiableAt.log (DifferentiableAt.norm ℝ ?_ hH)
        (norm_ne_zero_iff.2 hH))
      · exact ((potential_spec hκ (monic_X_pow (R := ℂ) J.card)).1.differentiable
          (by simp)).differentiableAt.comp _ differentiableAt_snd
      · exact (((ha.contDiffAt_prod hS c.2 ρ Jᶜ).restrict_scalars ℝ).differentiableAt two_ne_zero)
    refine (norm_tubeForm_sub_le (h0.trans hρ1) (h3.comp c L.differentiableAt)
      (h4.comp c L.differentiableAt)).trans ?_
    have h5 := (congrArg norm ((h3.fun_sub h4).hasFDerivAt.comp c L.hasFDerivAt).fderiv).trans_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h2 hL (norm_nonneg _)
        ((norm_nonneg _).trans h2)))
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    rw [le_div_iff₀ hρ0, mul_one]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (le_abs_self C) zero_le_four).trans
      (le_max_left _ _))
    field_simp
  · obtain ⟨D, hD⟩ : ∃ D, D = g (ς * c.1) c.2 - (potential κ (X ^ J.card) c.2 -
      Real.log ‖H c‖) := ⟨_, rfl⟩
    have h3 : |D| ≤ |C| / ρ ^ 2 :=
      hD ▸ h1.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
    have h4 : |D| ≤ 1 := h3.trans (div_le_one_of_le₀ ((hρ2.trans (le_self_pow₀ (h0.trans hρ1)
      two_ne_zero))) (by positivity))
    have hS : S < (ς * c.1).re := by
      rw [hc1]
      show S < ς * s
      linarith
    set P := potential κ (X ^ J.card) c.2
    obtain ⟨z, hz⟩ : ∃ z, z = exp (k * p.1 * I) * H c * (c.2 ^ J.card * Real.exp P) := ⟨_, rfl⟩
    have h5 : exp (k * p.1 * I) * endSection (fun b => sheetPolynomial ρ a (ς * b))
        (fun b => g (ς * b)) c.1 c.2 = (Real.exp D / ‖H c‖ : ℝ) * z := by
      have h6 : Real.exp (g (ς * c.1) c.2) = Real.exp D * Real.exp P / ‖H c‖ := by
        rw [← Real.exp_add, ← Real.exp_log (norm_pos_iff.2 hH), ← Real.exp_sub, hD]
        ring_nf
      rw [endSection, eval_sheetPolynomial_eq_mul fun i hi => hJ i hi _ hS, h6, hz]
      push_cast
      ring
    have h6 : ‖z‖ ≤ ‖H c‖ := by
      have h7 := (potential_spec hκ (monic_X_pow (R := ℂ) J.card)).2.norm_le_one c.2
      rw [eval_pow, eval_X] at h7
      rw [hz, norm_mul, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h7
    have h7 := norm_pos_iff.2 hH
    have h8 : ρ * √(2 * κ) * (Real.exp D / ‖H c‖) - ρ * √(2 * κ) / ‖H c‖ =
        ρ * √(2 * κ) * (Real.exp D - 1) / ‖H c‖ := by ring
    have h9 := (Real.abs_exp_sub_one_le h4).trans (mul_le_mul_of_nonneg_left h3 zero_le_two)
    rw [← hz, tubeSpinor, h5, orbitSpinor_ofReal_mul, smul_smul, ← sub_smul, norm_smul,
      norm_orbitSpinor, h8, norm_div, norm_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ρ * √(2 * κ))]
    calc _ ≤ ρ * √(2 * κ) * |Real.exp D - 1| / ‖H c‖ * ‖H c‖ := by gcongr
      _ = ρ * √(2 * κ) * |Real.exp D - 1| := div_mul_cancel₀ _ h7.ne'
      _ ≤ ρ * √(2 * κ) * (2 * (|C| / ρ ^ 2)) := by gcongr
      _ = 2 * √(2 * κ) * |C| / ρ := by field_simp
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}

/-- **The solutions in a tube** near a multiple core, with the other sheets at a distance. -/
theorem IsSheets.exists_norm_sub_core_le (hT : T.IsAdapted he u v b₀) (hκ : 0 < κ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1)
    (ha : IsSheets T.period (ς * ν * T.period) S a) (k k' : ℝ) {S₁ d : ℝ} (hd : 0 < d)
    {J : Finset (Fin m)} (hJ : ∀ i ∈ J, ∀ b, S < b.re → a i b = 0)
    (hJd : ∀ i ∉ J, ∀ b, S < b.re → b.re < S₁ → 2 * d ≤ ‖a i b‖) {Q : ℝ × ℝ × ℂ → ℂ}
    (hQ : Q = fun x => ∏ i ∈ Jᶜ, (exp (-(ν * x.2.1 * I)) * x.2.2 - a i ⟨ς * x.1, ς * x.2.1⟩)) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ) (θ : ℝ → Y → ℝ), ρ₀ ≤ ρ →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) →
      ∀ s p, S + d < ς * s → ς * s + d < S₁ → ‖p.2‖ < d → ‖p.2‖ < T.radius →
      (∀ᶠ x in 𝓝 (s, p), exp (θ x.1 (T x.2) * I) * exp (k' * x.2.1 * I) * ‖Q x‖ =
        exp (k * x.2.1 * I) * Q x) →
      ‖tubeForm ν k ρ (fun b => g (ς * b)) s p - (tubeForm ν k' ρ (fun _ =>
          potential κ (X ^ J.card)) s p - 2 * pathGradient e θ s (T p))‖ ≤ C / ρ ∧
        ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p -
          spinorSMul (direction he u (T p)) (exp (θ s (T p) * I)) (tubeSpinor κ ν k' ρ
            (fun _ => X ^ J.card) (fun _ => potential κ (X ^ J.card)) s p)‖ ≤ C / ρ := by
  obtain ⟨C, ρ₀, h0, h⟩ := ha.exists_norm_field_sub_le T.period_pos hκ hς hJ hd ν k
  refine ⟨C, ρ₀, fun ρ g θ hρ hg hgv hθ s p hs hs₁ hp hpT hQθ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le (h0.trans hρ)
  obtain ⟨h1, h2, h3⟩ := h ρ g hρ hg hgv s p hs fun i hi => by
    have h4 := hJd i hi ⟨ς * s, ς * p.1⟩ (by show S < ς * s; linarith)
      (by show ς * s < S₁; linarith)
    have h5 : ‖exp (-(ν * p.1 * I)) * p.2‖ < d := by
      rwa [norm_mul, ← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
    have h6 := norm_sub_norm_le (a i ⟨ς * s, ς * p.1⟩) (exp (-(ν * p.1 * I)) * p.2)
    rw [norm_sub_rev]
    linarith
  -- the factor in the flat coordinates
  have h4 (x : ℝ × ℝ × ℂ) : ∏ i ∈ Jᶜ, ((flatPoint ν ρ x.1 x.2).2 -
      ρ * a i (ς * (flatPoint ν ρ x.1 x.2).1)) = (ρ ^ (Jᶜ).card : ℝ) * Q x := by
    rw [hQ, ofReal_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h5 : ς * (flatPoint ν ρ x.1 x.2).1 = ⟨ς * x.1, ς * x.2.1⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [flatPoint]
    rw [h5, mul_sub, ← mul_assoc]
    rfl
  have h5 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), exp (θ x.1 (T x.2) * I) * exp (k' * x.2.1 * I) *
      ‖∏ i ∈ Jᶜ, ((flatPoint ν ρ x.1 x.2).2 - ρ * a i (ς * (flatPoint ν ρ x.1 x.2).1))‖ =
        exp (k * x.2.1 * I) * ∏ i ∈ Jᶜ, ((flatPoint ν ρ x.1 x.2).2 -
          ρ * a i (ς * (flatPoint ν ρ x.1 x.2).1)) := hQθ.mono fun x hx => by
    rw [h4, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ofReal_mul, mul_left_comm, hx,
      mul_left_comm]
  constructor
  · rw [← tubeForm_sub_log_norm hν hpT he (ha.differentiableAt_prod (K := Jᶜ) (by linarith)) h1 ?_
      ?_ h5]
    · exact h2
    · exact ((potential_spec hκ (monic_X_pow (R := ℂ) J.card)).1.differentiable
        (by simp)).differentiableAt.comp _ differentiableAt_snd
    · have h6 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun q : ℝ × ℝ × ℂ => (q.1, T q.2)) (s, p) :=
        contDiff_fst.contMDiff.contMDiffAt.prodMk
          ((LinearTube.contMDiffAt hpT).comp (s, p) contDiff_snd.contMDiff.contMDiffAt)
      exact ((hθ _).comp (s, p) h6).contDiffAt.differentiableAt (by simp)
  · have h6 : tubeSpinor κ ν k' ρ (fun _ => X ^ J.card) (fun _ => potential κ (X ^ J.card)) s p =
        orbitSpinor ((ρ * √(2 * κ) : ℝ) * (exp (k' * p.1 * I) * ((flatPoint ν ρ s p).2 ^ J.card *
          Real.exp (potential κ (X ^ J.card) (flatPoint ν ρ s p).2)))) := by
      rw [tubeSpinor, orbitSpinor_ofReal_mul, endSection, eval_pow, eval_X]
    rw [hT.direction_eq p hpT, h6, spinorSMul_orbitSpinor]
    refine le_trans (le_of_eq (congrArg (fun x => ‖_ - x‖) ?_)) h3
    rw [← h5.self_of_nhds, ← orbitSpinor_ofReal_mul]
    have h7 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1)
    congr 1
    push_cast
    field_simp

end SeibergWitten.VortexEnd
