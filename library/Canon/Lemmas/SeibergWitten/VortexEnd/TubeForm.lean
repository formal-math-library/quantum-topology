/-
The one-form of the field of a section in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.Vacuum

/-!
# The one-form of a section in a linear tube

In a linear tube the connection of a section `P exp g` depends on the derivative of `g` alone. A
holomorphic factor of the section without zeros changes it by a gauge transformation and the
derivative of the logarithm of the norm of the factor. Without a zero the holomorphic section of
constant norm has the connection of the vacuum.

## Main results

* `SeibergWitten.VortexEnd.norm_tubeForm_sub_le`: the dependence on `g`.
* `SeibergWitten.VortexEnd.tubeForm_sub_log_norm`: holomorphic factors.
* `SeibergWitten.VortexEnd.vacuumForm_eq_tubeForm`: the vacuum.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The logarithm of the norm of a holomorphic function. -/
private theorem hasFDerivAt_log_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : E → ℂ} {x : E} (hh : DifferentiableAt ℂ h x) (h0 : h x ≠ 0) :
    HasFDerivAt (fun x => Real.log ‖h x‖)
      (reCLM ∘L ((h x)⁻¹ • (fderiv ℂ h x)).restrictScalars ℝ) x := by
  have h1 : HasFDerivAt (fun y => h y / h x) ((h x)⁻¹ • fderiv ℂ h x) x := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hh.hasFDerivAt.const_mul (h x)⁻¹
  have h2 := h1.clog (by rw [div_self h0]; exact one_mem_slitPlane)
  rw [div_self h0, inv_one, one_smul] at h2
  have h3 := (reCLM.hasFDerivAt.comp x (h2.restrictScalars ℝ)).add_const (Real.log ‖h x‖)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hh.continuousAt.eventually_ne h0] with y hy
  show _ = (log (h y / h x)).re + _
  rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 h0),
    sub_add_cancel]

/-- A linear map in two variables. -/
private theorem exists_mul_apply (c : ℂ) (L : ℂ × ℂ →L[ℂ] ℂ) :
    ∃ A B : ℂ, ∀ v w : ℂ, c * L (v, w) = v * A + w * B := by
  refine ⟨c * L (1, 0), c * L (0, 1), fun v w => ?_⟩
  have h : (v, w) = v • ((1, 0) : ℂ × ℂ) + w • (0, 1) := by simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

section Plane

variable {ν k ρ s : ℝ} {p : ℝ × ℂ} {g g' : ℂ → ℂ → ℝ}

/-- The one-form of `P exp g` in terms of the derivative of `g`. -/
theorem tubeForm_eq (hg : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)) :
    let L := fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)
    let z := exp (ν * p.1 * I) * (L (0, I) - I * L (0, 1))
    tubeForm ν k ρ g s p =
      ⟨-(2 * L (I, 0)), 2 * L (1, 0) - (2 * k + ν), -(2 * ρ * z.re), -(2 * ρ * z.im)⟩ := by
  intro L z
  obtain ⟨h1, h2⟩ := realConnection_eq_fderiv hg
  simp only [tubeForm, h1, h2]
  ext <;> simp [L, z]
  ring

/-- **The one-form** of `P exp g` depends on the derivative of `g`. -/
theorem norm_tubeForm_sub_le (hρ : 1 ≤ ρ)
    (hg : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p))
    (hg' : DifferentiableAt ℝ (fun c : ℂ × ℂ => g' c.1 c.2) (flatPoint ν ρ s p)) :
    ‖tubeForm ν k ρ g s p - tubeForm ν k ρ g' s p‖ ≤
      4 * ρ * ‖fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2 - g' c.1 c.2) (flatPoint ν ρ s p)‖ := by
  have h1 := tubeForm_eq (k := k) hg
  have h2 := tubeForm_eq (k := k) hg'
  rw [fderiv_fun_sub hg hg']
  set L := fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)
  set L' := fderiv ℝ (fun c : ℂ × ℂ => g' c.1 c.2) (flatPoint ν ρ s p)
  have h3 (v w : ℂ) (h : ‖v‖ ⊔ ‖w‖ = 1) : (L (v, w) - L' (v, w)) ^ 2 ≤ ‖L - L'‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    refine pow_le_pow_left₀ (norm_nonneg _) (((L - L').le_opNorm (v, w)).trans_eq ?_) 2
    rw [Prod.norm_def, h, mul_one]
  have h4 : (exp (ν * p.1 * I)).re ^ 2 + (exp (ν * p.1 * I)).im ^ 2 = 1 := by
    rw [← ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, h1, h2]
  have h5 := h3 I 0 (by simp)
  have h6 := h3 1 0 (by simp)
  have h7 := mul_le_mul_of_nonneg_left (h3 0 I (by simp)) (sq_nonneg ρ)
  have h8 := mul_le_mul_of_nonneg_left (h3 0 1 (by simp)) (sq_nonneg ρ)
  have h9 := mul_le_mul_of_nonneg_right (one_le_pow₀ hρ : 1 ≤ ρ ^ 2) (sq_nonneg ‖L - L'‖)
  refine le_trans (le_of_eq ?_) (by linarith : 4 * ((L (I, 0) - L' (I, 0)) ^ 2 +
    (L (1, 0) - L' (1, 0)) ^ 2 + ρ ^ 2 * (L (0, I) - L' (0, I)) ^ 2 +
      ρ ^ 2 * (L (0, 1) - L' (0, 1)) ^ 2) ≤ _)
  simp
  linear_combination 4 * ρ ^ 2 * ((L (0, I) - L' (0, I)) ^ 2 + (L (0, 1) - L' (0, 1)) ^ 2) * h4

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {T : LinearTube e}
  {ν k k' ρ s : ℝ} {p : ℝ × ℂ}

/-- The derivative of an angle. -/
private theorem fderiv_phase {θ : ℝ × ℝ × ℂ → ℝ} (hθ : DifferentiableAt ℝ θ (s, p))
    {H : ℂ × ℂ → ℂ} (hH : DifferentiableAt ℂ H (flatPoint ν ρ s p))
    (h0 : H (flatPoint ν ρ s p) ≠ 0) (h : ∀ᶠ q in 𝓝 (s, p),
      exp (θ q * I) * exp (k' * q.2.1 * I) * ‖H (flatPoint ν ρ q.1 q.2)‖ =
        exp (k * q.2.1 * I) * H (flatPoint ν ρ q.1 q.2)) (d : ℝ × ℝ × ℂ) :
    fderiv ℝ θ (s, p) d = ((H (flatPoint ν ρ s p))⁻¹ * fderiv ℂ H (flatPoint ν ρ s p)
      (⟨d.1, d.2.1⟩, ρ * exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2))).im +
        (k - k') * d.2.1 := by
  set A : ℝ × ℝ × ℂ →L[ℝ] ℂ := ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℂ ∘L
    ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)
  have h1 : HasFDerivAt (fun c => (Real.log ‖H c‖ : ℂ)) _ (flatPoint ν ρ s p) :=
    ofRealCLM.hasFDerivAt.comp _ (hasFDerivAt_log_norm hH h0)
  have h2 : HasFDerivAt (fun q => (θ q : ℂ)) _ (s, p) :=
    ofRealCLM.hasFDerivAt.comp (s, p) hθ.hasFDerivAt
  obtain ⟨h3, h4⟩ := fderiv_comp_flatPoint h1.differentiableAt
  have h5 := (((h2.mul_const I).fun_add ((A.hasFDerivAt.const_mul (k' : ℂ)).mul_const I)).fun_add
    h3.hasFDerivAt).cexp.congr_of_eventuallyEq (f₁ := fun q : ℝ × ℝ × ℂ =>
      exp (k * q.2.1 * I) * H (flatPoint ν ρ q.1 q.2)) (by
        filter_upwards [h, (fderiv_comp_flatPoint
          (hH.restrictScalars ℝ)).1.continuousAt.eventually_ne h0] with q hq hq0
        rw [exp_add, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 hq0)]
        exact hq.symm)
  have h6 := ((fderiv_phase_mul k (hH.restrictScalars ℝ)).2 d).symm.trans
    (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℂ => L d) h5.fderiv)
  have h7 : exp (θ (s, p) * I + k' * A (s, p) * I + Real.log ‖H (flatPoint ν ρ s p)‖) =
      exp (k * p.1 * I) * H (flatPoint ν ρ s p) := by
    rw [exp_add, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 h0)]
    exact h.self_of_nhds
  simp only [smul_apply, add_apply, h4, h1.fderiv, hH.fderiv_restrictScalars ℝ, h7] at h6
  set D := fderiv ℂ H (flatPoint ν ρ s p)
    (⟨d.1, d.2.1⟩, ρ * exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2))
  set z := H (flatPoint ν ρ s p)
  change exp (k * p.1 * I) * (k * d.2.1 * I * z + D) = exp (k * p.1 * I) * z *
    (I * (fderiv ℝ θ (s, p) d : ℝ) + I * (k' * d.2.1) + ((z⁻¹ * D).re : ℝ)) at h6
  have h8 := mul_left_cancel₀ (exp_ne_zero _) (h6.trans (mul_assoc _ _ _))
  have h9 : D = z * (z⁻¹ * D) := (mul_inv_cancel_left₀ h0 D).symm
  have h10 : k * d.2.1 * I + z⁻¹ * D =
      I * (fderiv ℝ θ (s, p) d : ℝ) + I * (k' * d.2.1) + ((z⁻¹ * D).re : ℝ) := by
    refine mul_left_cancel₀ h0 (Eq.trans ?_ h8)
    linear_combination -h9
  have h11 := congrArg im h10
  simp at h11
  simp
  linarith

/-- The conjugate of a phase. -/
private theorem exp_neg_eq (ν t : ℝ) : exp (-(ν * t * I)) = conj (exp (ν * t * I)) := by
  rw [← exp_conj]
  simp

variable (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius)

include hν hp

/-- **A holomorphic factor** of a section changes its connection by the derivative of the angle of
the factor. -/
theorem tubeForm_sub_log_norm
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {H : ℂ × ℂ → ℂ}
    (hH : DifferentiableAt ℂ H (flatPoint ν ρ s p)) (h0 : H (flatPoint ν ρ s p) ≠ 0)
    {f : ℂ → ℂ → ℝ} (hf : DifferentiableAt ℝ (fun c : ℂ × ℂ => f c.1 c.2) (flatPoint ν ρ s p))
    {θ : ℝ → Y → ℝ} (hθ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => θ q.1 (T q.2)) (s, p))
    (h : ∀ᶠ q in 𝓝 (s, p), exp (θ q.1 (T q.2) * I) * exp (k' * q.2.1 * I) *
      ‖H (flatPoint ν ρ q.1 q.2)‖ = exp (k * q.2.1 * I) * H (flatPoint ν ρ q.1 q.2)) :
    tubeForm ν k ρ (fun b w => f b w - Real.log ‖H (b, w)‖) s p =
      tubeForm ν k' ρ f s p - 2 * pathGradient e θ s (T p) := by
  have h1 := hasFDerivAt_log_norm hH h0
  have h2 := fderiv_phase hθ hH h0 h
  obtain ⟨A, B, h3⟩ := exists_mul_apply (H (flatPoint ν ρ s p))⁻¹ (fderiv ℂ H (flatPoint ν ρ s p))
  have h4 : HasFDerivAt (fun c : ℂ × ℂ => f c.1 c.2 - Real.log ‖H (c.1, c.2)‖) _
    (flatPoint ν ρ s p) := hf.hasFDerivAt.fun_sub h1
  have h5 : pathGradient e θ s (T p) = ⟨A.im, A.re + (k - k'),
      (ρ * exp (-(ν * p.1 * I)) * B).im, (ρ * exp (-(ν * p.1 * I)) * B).re⟩ := by
    rw [pathGradient_eq, deriv_eq_fderiv hθ]
    simp only [frameDeriv_eq_fderiv he hp hθ, h2, h3, LinearTube.field, hν, flow]
    ext
    · simp [imQ_re]
    · simp [imQ_imI]
    · simp [imQ_imJ]
    · simp [imQ_imK]
      ring
  have h6 (v w : ℂ) : (fderiv ℝ (fun c : ℂ × ℂ => f c.1 c.2) (flatPoint ν ρ s p) - reCLM ∘L
      ((H (flatPoint ν ρ s p))⁻¹ • fderiv ℂ H (flatPoint ν ρ s p)).restrictScalars ℝ) (v, w) =
        fderiv ℝ (fun c : ℂ × ℂ => f c.1 c.2) (flatPoint ν ρ s p) (v, w) - (v * A + w * B).re := by
    rw [← h3]
    rfl
  have h7 := tubeForm_eq (k := k) (g := fun b w => f b w - Real.log ‖H (b, w)‖) h4.differentiableAt
  simp only [h4.fderiv, h6] at h7
  rw [two_mul]
  ext <;> simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add] <;>
    rw [tubeForm_eq hf, h5, exp_neg_eq, h7] <;> simp <;> ring

/-- **The vacuum** as the connection of a holomorphic section of constant norm. -/
theorem vacuumForm_eq_tubeForm {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}
    (hT : T.IsAdapted he u v b₀) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hρ : 0 < ρ) {P : ℂ → ℂ[X]}
    (hP : DifferentiableAt ℂ (fun c : ℂ × ℂ => (P c.1).eval c.2) (flatPoint ν ρ s p))
    (h0 : (P (flatPoint ν ρ s p).1).eval (flatPoint ν ρ s p).2 ≠ 0) {r : ℝ} (hr : 0 < r)
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ᶠ q in 𝓝 (s, p), σ q.1 (T q.2) = r • orbitSpinor
      (exp (k * q.2.1 * I) * (P (flatPoint ν ρ q.1 q.2).1).eval (flatPoint ν ρ q.1 q.2).2)) :
    vacuumForm he u (fun _ => v) σ s (T p) =
      tubeForm ν k ρ (fun b w => -Real.log ‖(P b).eval w‖) s p := by
  have h1 := hasFDerivAt_log_norm hP h0
  obtain ⟨A, B, h2⟩ := exists_mul_apply ((P (flatPoint ν ρ s p).1).eval (flatPoint ν ρ s p).2)⁻¹
    (fderiv ℂ (fun c : ℂ × ℂ => (P c.1).eval c.2) (flatPoint ν ρ s p))
  obtain ⟨h3, h4⟩ := fderiv_comp_flatPoint h1.differentiableAt
  have h5 : (fun q : ℝ × ℝ × ℂ => ‖σ q.1 (T q.2)‖ ^ 2) =ᶠ[𝓝 (s, p)] fun q => r ^ 2 * Real.exp
      (2 * Real.log ‖(P (flatPoint ν ρ q.1 q.2).1).eval (flatPoint ν ρ q.1 q.2).2‖) := by
    filter_upwards [hσ, (fderiv_comp_flatPoint
      (hP.restrictScalars ℝ)).1.continuousAt.eventually_ne h0] with q hq hq0
    rw [hq, norm_smul, norm_orbitSpinor, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul,
      two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 hq0), Real.norm_of_nonneg hr.le]
    ring
  have h6 := (((h3.hasFDerivAt.const_mul 2).exp).const_mul (r ^ 2)).congr_of_eventuallyEq h5
  obtain ⟨N, hN⟩ : ∃ N, N = ‖σ s (T p)‖ ^ 2 := ⟨_, rfl⟩
  have h7 (d : ℝ × ℝ × ℂ) : fderiv ℝ (fun q : ℝ × ℝ × ℂ => ‖σ q.1 (T q.2)‖ ^ 2) (s, p) d =
      N * (2 * ((⟨d.1, d.2.1⟩ : ℂ) * A +
        ρ * exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2) * B).re) := by
    rw [h6.fderiv, ← h2, hN.trans h5.self_of_nhds, mul_assoc]
    simp only [smul_apply, smul_eq_mul, h4, h1.fderiv]
    rfl
  obtain ⟨G, g0, g1, g2, g3⟩ : ∃ G : ℍ[ℝ], G.re = 2 * A.re ∧ G.imI = -(2 * A.im) ∧
    G.imJ = 2 * (ρ * exp (-(ν * p.1 * I)) * B).re ∧
      G.imK = -(2 * (ρ * exp (-(ν * p.1 * I)) * B).im) := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have h8 : pathGradient e (fun s z => ‖σ s z‖ ^ 2) s (T p) = N • G := by
    rw [pathGradient_eq, deriv_eq_fderiv (f := fun s z => ‖σ s z‖ ^ 2) h6.differentiableAt]
    simp only [frameDeriv_eq_fderiv he (f := fun s z => ‖σ s z‖ ^ 2) hp h6.differentiableAt, h7,
      LinearTube.field, hν, flow]
    ext
    · simp [imQ_re, g0]
    · simp [imQ_imI, g1]
    · simp [imQ_imJ, g2]
    · simp [imQ_imK, g3]
      ring
  -- the connection for which the holomorphic section solves the Dirac equation
  obtain ⟨X, x0, x1, x2, x3⟩ : ∃ X : ℍ[ℝ], X.re = 0 ∧ X.imI = -(2 * k + ν) ∧ X.imJ = 0 ∧
    X.imK = 0 := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have h9 (s : ℝ) (p : ℝ × ℂ) : X = tubeForm ν k ρ (fun _ _ => 0) s p := by
    rw [tubeForm_eq (differentiableAt_const _)]
    ext <;> simp [x0, x1, x2, x3]
  have h10 : pathDirac he u (fun _ _ => X) σ s (T p) = 0 := by
    refine (pathDirac_tube (v := v) (κ := (r / ρ) ^ 2 / 2) hT hn (fun t => (hν t).1)
      (fun t => (hν t).2) (by positivity) hp (.of_forall fun q => h9 q.1 q.2)
      (hσ.mono fun q hq => hq.trans ?_) hP contDiffAt_const).1
    rw [tubeSpinor, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (by positivity),
      mul_div_cancel₀ _ hρ.ne', endSection, Real.exp_zero, ofReal_one, mul_one]
  have h11 : σ s (T p) ≠ 0 := by
    rw [hσ.self_of_nhds, ← norm_ne_zero_iff, norm_smul, norm_orbitSpinor, norm_mul, ← ofReal_mul,
      norm_exp_ofReal_mul_I, one_mul]
    exact mul_ne_zero (norm_ne_zero_iff.2 hr.ne') (norm_ne_zero_iff.2 h0)
  have h12 := vacuumForm_sub (v := fun _ => v) (fun _ _ => X) h11 (hn1 (T p))
  rw [h10, h8, zero_mul, zero_mul, mul_zero, sub_zero, ← hN, hT.field_eq p hp, star_mul, star_star,
    star_imQ, mul_smul_comm, inv_smul_smul₀ (hN ▸ pow_ne_zero 2 (norm_ne_zero_iff.2 h11)),
    sub_eq_iff_eq_add] at h12
  have h13 (v w : ℂ) : fderiv ℝ (fun c : ℂ × ℂ => -Real.log ‖(P c.1).eval c.2‖)
      (flatPoint ν ρ s p) (v, w) = -(v * A + w * B).re := by
    rw [← h2, h1.fun_neg.fderiv]
    rfl
  have h14 := tubeForm_eq (k := k) (g := fun b w => -Real.log ‖(P b).eval w‖)
    h1.fun_neg.differentiableAt
  simp only [h13] at h14
  rw [h12, h14]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, x0, x1, x2, x3, g0, g1, g2, g3, exp_neg_eq]
  all_goals ring

end SeibergWitten.VortexEnd
