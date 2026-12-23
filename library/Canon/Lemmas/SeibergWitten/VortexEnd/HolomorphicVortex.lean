/-
The explicit field of a holomorphic section in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus

/-!
# The explicit field of a holomorphic section

The vortex along the zeros of a section `σ` is given by an explicit formula. In a linear tube that
turns with a constant speed, let `σ` be a holomorphic section up to a positive factor and a phase.
Then the vortex is the field of `P exp g`, with the same phase.

## Main results

* `SeibergWitten.VortexEnd.tubeForm_eq_pathGradient`: the connection of `P exp g`.
* `SeibergWitten.VortexEnd.eq_of_pathDirac_eq_zero`: the connection of a holomorphic section.
* `SeibergWitten.VortexEnd.vortexForm_eq_tubeForm`: the explicit field.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν k ρ s : ℝ} {p : ℝ × ℂ}

/-- The gradient of a function in the coordinates of a tube. -/
theorem pathGradient_tube (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hp : ‖p.2‖ < T.radius) {f : ℝ → Y → ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p)) :
    let D := fderiv ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p)
    (pathGradient e f s (T p)).re = D (1, 0) ∧
      (pathGradient e f s (T p)).imI = D (0, T.field 0 p) ∧
      (pathGradient e f s (T p)).imJ = D (0, T.field 1 p) ∧
      (pathGradient e f s (T p)).imK = D (0, T.field 2 p) := by
  rw [pathGradient_eq, deriv_eq_fderiv hf]
  simp [frameDeriv_eq_fderiv he hp hf, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The connection of `P exp g` and the gradient of `g`. -/
theorem tubeForm_eq_pathGradient (hT : T.IsAdapted he u v b₀)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius) {g : ℂ → ℂ → ℝ}
    (hg : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)) {f : ℝ → Y → ℝ}
    (hf : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p),
      f q.1 (T q.2) = g (flatPoint ν ρ q.1 q.2).1 (flatPoint ν ρ q.1 q.2).2) :
    tubeForm ν k ρ g s p =
      2 * (imQ (v (T p)) * pathGradient e f s (T p)) - imQ ![2 * k + ν, 0, 0] := by
  obtain ⟨h1, h2⟩ := fderiv_comp_flatPoint (h := fun c => (g c.1 c.2 : ℂ))
    (ofRealCLM.differentiableAt.comp _ hg)
  have h3 := (reCLM.hasFDerivAt.comp (s, p) h1.hasFDerivAt).congr_of_eventuallyEq hf
  have h4 (d : ℂ × ℂ) : fderiv ℝ (fun c : ℂ × ℂ => (g c.1 c.2 : ℂ)) (flatPoint ν ρ s p) d =
      fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p) d :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L d)
      (ofRealCLM.hasFDerivAt.comp (flatPoint ν ρ s p) hg.hasFDerivAt).fderiv
  have h5 (d : ℝ × ℝ × ℂ) := congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℝ => L d) h3.fderiv
  simp only [ContinuousLinearMap.comp_apply, h2, h4, reCLM_apply, ofReal_re] at h5
  obtain ⟨h6, h7⟩ := realConnection_eq_fderiv hg
  obtain ⟨g0, g1, g2, g3⟩ := pathGradient_tube he hp h3.differentiableAt
  rw [two_mul (_ * _), hT.field_eq p hp]
  generalize pathGradient e f s (T p) = q at *
  simp only [h5] at g0 g1 g2 g3
  simp only [tubeForm, h6, h7]
  set L := fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)
  have h8 (w : ℂ) : L (0, w) = w.re * L (0, 1) + w.im * L (0, I) := by
    have h9 : ((0, w) : ℂ × ℂ) = w.re • ((0, 1) : ℂ × ℂ) + w.im • ((0, I) : ℂ × ℂ) :=
      Prod.ext (by simp) (by simp)
    rw [h9, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h9 : exp (-(ν * p.1 * I)) = conj (exp (ν * p.1 * I)) := by
    rw [← exp_conj]
    simp
  have h10 : (⟨1, 0⟩ : ℂ) = 1 ∧ (⟨0, 1⟩ : ℂ) = I ∧ (⟨0, 0⟩ : ℂ) = 0 := ⟨rfl, rfl, rfl⟩
  have h11 : I * ν * p.2 - ν * I * p.2 = 0 := by ring
  simp [LinearTube.field, hν, flow, h9, h10, h11] at g0 g1 g2 g3
  rw [h8] at g2 g3
  simp at g2 g3
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, g0, g1, g2, g3]
  all_goals ring

/-- **The connection of a holomorphic section** in a tube, from the Dirac equation. -/
theorem eq_of_pathDirac_eq_zero (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hp : ‖p.2‖ < T.radius) {θ l : ℝ → Y → ℝ}
    (hθ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => θ q.1 (T q.2)) (s, p))
    (hl : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => l q.1 (T q.2)) (s, p)) {R : ℂ × ℂ → ℂ}
    (hR : DifferentiableAt ℂ R (flatPoint ν ρ s p)) (hR0 : R (flatPoint ν ρ s p) ≠ 0)
    {σ P : ℝ → Y → ℍ[ℝ]} (hσ : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), σ q.1 (T q.2) = orbitSpinor
      (exp (l q.1 (T q.2) + θ q.1 (T q.2) * I) * (exp (k * q.2.1 * I) * R (flatPoint ν ρ q.1 q.2))))
    (h0 : pathDirac he u P σ s (T p) = 0) :
    P s (T p) = 2 * (imQ (v (T p)) * pathGradient e l s (T p)) - 2 * pathGradient e θ s (T p) -
      imQ ![2 * k + ν, 0, 0] := by
  obtain ⟨h1, h2⟩ := fderiv_phase_mul k (hR.restrictScalars ℝ)
  have h3 (d : ℂ × ℂ) : fderiv ℝ R (flatPoint ν ρ s p) (I • d) =
      I * fderiv ℝ R (flatPoint ν ρ s p) d := by
    rw [hR.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ R (flatPoint ν ρ s p)) I d
  have h4 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => (l q.1 (T q.2) + θ q.1 (T q.2) * I : ℂ)) _ (s, p) :=
    (ofRealCLM.hasFDerivAt.comp (s, p) hl.hasFDerivAt).add
      ((ofRealCLM.hasFDerivAt.comp (s, p) hθ.hasFDerivAt).mul_const I)
  have h5 := h4.cexp.mul h1.hasFDerivAt
  have h6 {z w : ℂ} (h : (pairValue !₂[0, z] !₂[0, w]).snd = 0) : z = 0 ∧ w = 0 := by
    have h7 (q : ℍ[ℝ]) (hq : q = 0) : q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
      subst hq
      simp
    have h8 := h7 _ h
    simp [pairValue_components] at h8
    exact ⟨Complex.ext h8.2.2.1 h8.2.2.2, Complex.ext h8.1 h8.2.1⟩
  obtain ⟨h7, h8⟩ := h6 ((pathDirac_orbitSpinor hT hn hp h5.differentiableAt hσ).symm.trans h0)
  rw [h5.fderiv] at h7 h8
  clear h5 h4 h0 hσ
  obtain ⟨l0, l1, l2, l3⟩ := pathGradient_tube he hp hl
  obtain ⟨t0, t1, t2, t3⟩ := pathGradient_tube he hp hθ
  have h9 : (⟨1, 0⟩ : ℂ) = 1 ∧ (⟨0, 1⟩ : ℂ) = I ∧ (⟨0, 0⟩ : ℂ) = 0 := ⟨rfl, rfl, rfl⟩
  have h10 : I * ν * p.2 - ν * I * p.2 = 0 := by ring
  have h11 := h3 (1, 0)
  have h12 := h3 (0, ρ * exp (-(ν * p.1 * I)))
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h11 h12
  rw [mul_comm I] at h12
  simp [h2, LinearTube.field, hν, flow, h9, h10, h11, h12] at h7 h8 l0 l1 l2 l3 t0 t1 t2 t3
  rw [← l0, ← l1, ← t0, ← t1] at h7
  rw [← l2, ← l3, ← t2, ← t3] at h8
  rw [two_mul (_ * _), two_mul (pathGradient _ _ _ _), hT.field_eq p hp]
  generalize pathGradient e l s (T p) = L at *
  generalize pathGradient e θ s (T p) = Θ at *
  generalize P s (T p) = Q at *
  have h13 := exp_ne_zero (k * p.1 * I)
  have h14 := exp_ne_zero (l s (T p) + θ s (T p) * I)
  generalize exp (k * p.1 * I) = E at *
  generalize exp (l s (T p) + θ s (T p) * I) = F at *
  generalize fderiv ℝ R (flatPoint ν ρ s p) (1, 0) = X at *
  generalize fderiv ℝ R (flatPoint ν ρ s p) (0, ρ * exp (-(ν * p.1 * I))) = Z at *
  generalize R (flatPoint ν ρ s p) = r at *
  have h15 : E * F * r ≠ 0 := mul_ne_zero (mul_ne_zero h13 h14) hR0
  have h16 : L.re + I * Θ.re + I * (L.imI + I * Θ.imI) - k - ν / 2 + I / 2 * (Q.re + Q.imI * I) =
      0 := by
    refine (mul_eq_zero.1 (.trans ?_ h7)).resolve_left h15
    linear_combination -(E * F * (r * k + X)) * I_sq
  have h17 : L.imJ + I * Θ.imJ + I * (L.imK + I * Θ.imK) + I / 2 * (Q.imJ + Q.imK * I) = 0 := by
    refine (mul_eq_zero.1 (.trans ?_ h8)).resolve_left h15
    linear_combination -(E * F * Z) * I_sq
  rw [Complex.ext_iff] at h16 h17
  simp at h16 h17
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · linear_combination 2 * h16.2
  · linear_combination -2 * h16.1
  · linear_combination 2 * h17.2
  · linear_combination -2 * h17.1

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Smooth paths of functions in the coordinates of a tube. -/
theorem contDiffAt_comp_tube {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hp : ‖p.2‖ < T.radius) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × ℝ × ℂ => (q.1, T q.2)) (s, p) := contDiffAt_fst.contMDiffAt.prodMk
    ((LinearTube.contMDiffAt hp).comp (s, p) contDiffAt_snd.contMDiffAt)
  exact contMDiffAt_iff_contDiffAt.1 ((hf (s, T p)).comp (s, p) h1)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem differentiableAt_comp_tube {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hp : ‖p.2‖ < T.radius) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p) :=
  (contDiffAt_comp_tube hf hp).differentiableAt (by simp)

/-- Monic polynomials in the flat coordinates do not vanish near a point. -/
theorem frequently_eval_flatPoint_ne_zero {R : ℂ → ℂ[X]} (hR : ∀ b, (R b).Monic) (hρ : ρ ≠ 0) :
    ∃ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p),
      (R (flatPoint ν ρ q.1 q.2).1).eval (flatPoint ν ρ q.1 q.2).2 ≠ 0 := by
  intro h
  have h1 : Continuous fun z : ℂ => (s, (p.1, z)) := by fun_prop
  have h2 := (h1.tendsto p.2).eventually h
  have h3 : Function.Injective fun z : ℂ => (flatPoint ν ρ s (p.1, z)).2 := fun z w h =>
    mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 hρ) (exp_ne_zero (-(ν * p.1 * I)))) h
  refine (hR ⟨s, p.1⟩).ne_zero (eq_zero_of_infinite_isRoot _ (((infinite_of_mem_nhds p.2 h2).image
    h3.injOn).mono ?_))
  rintro _ ⟨z, hz, rfl⟩
  exact not_not.1 hz

/-- **The explicit field of a holomorphic section** in a flat tube is `P exp g`, up to gauge. -/
theorem vortexForm_eq_tubeForm (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {f : ℂ → ℝ}
    (hf : IsProfile κ f) (hρ : 0 < ρ) {σ P B : ℝ → Y → ℍ[ℝ]} {θ h : ℝ → Y → ℝ}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => h p.1 p.2)
    (hh0 : ∀ t y, 0 < h t y) {R : ℂ → ℂ[X]} {m : ℕ} (hR : ∀ b, (R b).Monic)
    (hp : ‖p.2‖ < T.radius) (hσR : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p),
      let c := flatPoint ν ρ x.1 x.2
      DifferentiableAt ℂ (fun c : ℂ × ℂ => (R c.1).eval c.2) c ∧
      σ x.1 (T x.2) = spinorSMul (direction he u (T x.2)) (exp (θ x.1 (T x.2) * I))
        ((h x.1 (T x.2) / ρ ^ m) • orbitSpinor (exp (k * x.2.1 * I) * (R c.1).eval c.2)) ∧
      pathDirac he u P σ x.1 (T x.2) = 0 ∧ B x.1 (T x.2) = 0)
    {g : ℂ → ℂ → ℝ} (hg : g = fun b w =>
      let y := T (b.im, exp (ν * b.im * I) * w / ρ)
      (1 - m) * Real.log ρ + Real.log (h b.re y) + f (ρ * ‖σ b.re y‖ : ℝ)) :
    vortexForm he u (fun _ => v) f ρ P σ s (T p) =
        tubeForm ν k ρ g s p - 2 * pathGradient e θ s (T p) ∧
      vortexSpinor κ f ρ σ B s (T p) = spinorSMul (direction he u (T p))
        (exp (θ s (T p) * I)) (tubeSpinor κ ν k ρ R g s p) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hrad : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖x.2.2‖ < T.radius :=
    (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hp
  -- the section
  set l : ℝ → Y → ℝ := fun t y => (1 - m) * Real.log ρ + Real.log (h t y) with hl
  have hl1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => l p.1 p.2 :=
    contMDiff_const.add fun q => ContDiffAt.comp_contMDiffAt (f := fun q : ℝ × Y => h q.1 q.2)
      (Real.contDiffAt_log.2 (hh0 q.1 q.2).ne') (hh q)
  have hl2 (t : ℝ) (y : Y) : Real.exp (l t y) = ρ * (h t y / ρ ^ m) := by
    rw [hl, Real.exp_add, Real.exp_log (hh0 t y), sub_mul, one_mul, Real.exp_sub, Real.exp_log hρ,
      ← Real.log_pow, Real.exp_log (by positivity)]
    ring
  set β : ℝ × ℝ × ℂ → ℂ := fun q => exp (l q.1 (T q.2) + θ q.1 (T q.2) * I) *
    (exp (k * q.2.1 * I) *
      ((ρ : ℂ)⁻¹ * (R (flatPoint ν ρ q.1 q.2).1).eval (flatPoint ν ρ q.1 q.2).2)) with hβ
  have h1 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), σ q.1 (T q.2) = orbitSpinor (β q) := by
    filter_upwards [hrad, hσR] with q hq h2
    rw [h2.2.1, hT.direction_eq q.2 hq, smul_orbitSpinor, spinorSMul_orbitSpinor, hβ]
    beta_reduce
    rw [exp_add, ← ofReal_exp, hl2]
    congr 1
    push_cast
    field_simp
  have hσs := hσR.self_of_nhds
  have hβ1 : DifferentiableAt ℝ β (s, p) :=
    ((ofRealCLM.differentiableAt.comp _ (differentiableAt_comp_tube hl1 hp)).add
      ((ofRealCLM.differentiableAt.comp _ (differentiableAt_comp_tube hθ hp)).mul_const I)).cexp.mul
      (fderiv_phase_mul k (h := fun c : ℂ × ℂ => (ρ : ℂ)⁻¹ * (R c.1).eval c.2)
        ((hσs.1.restrictScalars ℝ).const_mul (ρ : ℂ)⁻¹)).1
  -- the given connection
  have h2 : P s (T p) = 2 * (imQ (v (T p)) * pathGradient e l s (T p)) -
      2 * pathGradient e θ s (T p) - imQ ![2 * k + ν, 0, 0] := by
    have h3 : ∃ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), P q.1 (T q.2) -
        (2 * (imQ ![1, 0, 0] * pathGradient e l q.1 (T q.2)) - 2 * pathGradient e θ q.1 (T q.2) -
          imQ ![2 * k + ν, 0, 0]) = 0 := by
      refine ((frequently_eval_flatPoint_ne_zero (ν := ν) hR hρ.ne').and_eventually
        (hrad.and (hσR.and h1.eventually_nhds))).mono fun q ⟨h3, h4, h5, h6⟩ => sub_eq_zero.2 ?_
      rw [← hT.field_eq q.2 h4]
      exact eq_of_pathDirac_eq_zero hn hT hν h4 (differentiableAt_comp_tube hθ h4)
        (differentiableAt_comp_tube hl1 h4) (R := fun c => (ρ : ℂ)⁻¹ * (R c.1).eval c.2)
        (h5.1.const_mul (ρ : ℂ)⁻¹) (mul_ne_zero (inv_ne_zero hρ0) h3) h6 h5.2.2.1
    have h4 {f : ℝ → Y → ℝ}
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2) :=
      (differentiableAt_comp_tube (s := s) (contMDiff_pathGradient he hf) hp).continuousAt
    rw [hT.field_eq p hp]
    exact sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto h3
      ((differentiableAt_comp_tube (s := s) hP hp).continuousAt.sub (((continuousAt_const.mul
        (continuousAt_const.mul (h4 hl1))).sub (continuousAt_const.mul (h4 hθ))).sub
          continuousAt_const)))
  -- the profile
  set F : ℝ → Y → ℝ := fun t y => f (ρ * ‖σ t y‖ : ℝ) with hF
  have h3 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => F q.1 (T q.2)) (s, p) := by
    refine ((hf.contDiff.differentiable (by simp) (ρ • β (s, p))).comp (s, p)
      (hβ1.const_smul ρ)).congr_of_eventuallyEq ?_
    filter_upwards [h1] with q hq
    refine hf.eq_of_norm_eq _ _ ?_
    simp [hq, norm_orbitSpinor]
  have h4 : pathGradient e (fun t y => l t y + F t y) s (T p) =
      pathGradient e l s (T p) + pathGradient e F s (T p) := by
    have h5 := differentiableAt_comp_tube (s := s) hl1 hp
    obtain ⟨a0, a1, a2, a3⟩ := pathGradient_tube he hp h5
    obtain ⟨b0, b1, b2, b3⟩ := pathGradient_tube he hp h3
    obtain ⟨c0, c1, c2, c3⟩ := pathGradient_tube (f := fun t y => l t y + F t y) he hp (h5.add h3)
    rw [fderiv_fun_add h5 h3] at c0 c1 c2 c3
    ext <;> simp [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3]
  have h5 (q : ℝ × ℝ × ℂ) :
      exp (ν * q.2.1 * I) * (ρ * exp (-(ν * q.2.1 * I)) * q.2.2) / ρ = q.2.2 := by
    rw [exp_neg]
    field_simp
  have h6 : ∀ q : ℝ × ℝ × ℂ, l q.1 (T q.2) + F q.1 (T q.2) =
      g (flatPoint ν ρ q.1 q.2).1 (flatPoint ν ρ q.1 q.2).2 := fun q => by
    rw [hg]
    simp only [flatPoint, h5]
    rfl
  have h7 : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p) := by
    have h8 : DifferentiableAt ℝ (fun c : ℂ × ℂ =>
        (c.1.re, c.1.im, exp (ν * c.1.im * I) * c.2 / ρ)) (flatPoint ν ρ s p) := by
      have h9 : DifferentiableAt ℝ (fun c : ℂ × ℂ => (c.1.im : ℂ)) (flatPoint ν ρ s p) :=
        ofRealCLM.differentiableAt.comp _ (imCLM.differentiableAt.comp _ differentiableAt_fst)
      exact (reCLM.differentiableAt.comp _ differentiableAt_fst).prodMk
        ((imCLM.differentiableAt.comp _ differentiableAt_fst).prodMk
          ((((h9.const_mul (ν : ℂ)).mul_const I).cexp.mul differentiableAt_snd).mul_const
            (ρ : ℂ)⁻¹))
    have h9 := (differentiableAt_comp_tube (s := s) hl1 hp).add h3
    rw [hg]
    refine DifferentiableAt.comp (flatPoint ν ρ s p)
      (g := fun q : ℝ × ℝ × ℂ => l q.1 (T q.2) + F q.1 (T q.2)) ?_ h8
    simp only [flatPoint, h5 (s, p)]
    exact h9
  have h8 := tubeForm_eq_pathGradient (k := k) (f := fun t y => l t y + F t y) hT hν hp h7
    (.of_forall h6)
  constructor
  · rw [h8, h4, vortexForm, hσs.2.2.1, h2]
    simp only [star_zero, mul_zero, smul_zero, sub_zero, mul_add]
    abel
  · have h9 : Real.exp (g (flatPoint ν ρ s p).1 (flatPoint ν ρ s p).2) =
        ρ * (h s (T p) / ρ ^ m) * Real.exp (F s (T p)) := by
      rw [← hl2, ← Real.exp_add]
      exact congrArg Real.exp (h6 (s, p)).symm
    have h10 (c : ℝ) (z w : ℂ) : orbitSpinor (z * (w * c)) = c • orbitSpinor (z * w) := by
      rw [← orbitSpinor_ofReal_mul]
      congr 1
      ring
    rw [vortexSpinor, hσs.2.2.2, smul_zero, add_zero, tubeSpinor, endSection, h9, h10,
      spinorSMul_smul, spinorSMul_smul]
    refine (congrArg _ hσs.2.1).trans ?_
    rw [spinorSMul_smul, smul_smul, smul_smul]
    congr 1
    ring

end SeibergWitten.VortexEnd
