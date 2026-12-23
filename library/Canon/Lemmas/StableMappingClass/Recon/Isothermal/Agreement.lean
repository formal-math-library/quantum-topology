/-
Conformal maps through Riemann surfaces, and their rigidity.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Invariance

/-!
# Conformal maps through Riemann surfaces

Two metrics with a common isothermal function at a point are proportional there.  So maps of
surfaces with metrics onto Riemann surfaces in whose coordinates the metrics are isothermal turn
biholomorphisms of the Riemann surfaces into conformal homeomorphisms.  On a connected surface
two conformal homeomorphisms which agree near a point are equal.

## Main results

* `StableMappingClass.Recon.IsIsothermalAt.exists_eq_smul`: proportionality.
* `StableMappingClass.Recon.isConformal_of_comp_eq`: the conformal homeomorphism.
* `StableMappingClass.Recon.IsConformal.eq_of_eventuallyEq`: rigidity.
-/

open Complex Set Filter Topology Function
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  {o : Manifold.Orientation (𝓡 2) X} {g : MetricField X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold (𝓡 2) ∞ Y]
  {o' : Manifold.Orientation (𝓡 2) Y} {g' : MetricField Y}
  {R R' : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R]
  [TopologicalSpace R'] [ChartedSpace ℂ R'] [RiemannSurface R']

/-- **Metrics with a common isothermal function are proportional.** -/
theorem IsIsothermalAt.exists_eq_smul {g₁ : MetricField X} {F : X → ℂ} {x : X}
    (h₁ : IsIsothermalAt o g₁ F x) (h : IsIsothermalAt o g F x) :
    ∃ c > (0 : ℝ), g₁ x = c • g x := by
  obtain ⟨-, -, c₁, hc₁, hf₁⟩ := h₁
  obtain ⟨-, -, c, hc, hf⟩ := h
  refine ⟨c₁ / c, div_pos hc₁ hc, ?_⟩
  ext u v
  set τ := orientedModel o x
  have key : ∀ g₂ : MetricField X, g₂ x u v = orientedForm o g₂ x (τ u) (τ v) := fun g₂ => by
    change g₂ x u v = g₂ x (τ.symm (τ u)) (τ.symm (τ v))
    rw [τ.symm_apply_apply, τ.symm_apply_apply]
  change g₁ x u v = c₁ / c * g x u v
  rw [key g₁, key g, hf₁, hf, ← mul_assoc, div_mul_cancel₀ _ hc.ne']

/-- The determinant of multiplication by a complex number is its squared norm. -/
theorem det_mulCLM (a : ℂ) : (ContinuousLinearMap.mul ℝ ℂ a).det = Complex.normSq a := by
  change LinearMap.det (LinearMap.mul ℝ ℂ a) = _
  rw [show LinearMap.mul ℝ ℂ a = Algebra.lmul ℝ ℂ a from rfl, ← Algebra.norm_apply,
    Algebra.norm_complex_apply]

omit [RiemannSurface R] [RiemannSurface R'] in
/-- Coordinates stay isothermal under holomorphic maps with nonzero differential. -/
theorem IsIsothermalAt.chart_comp {f : X → R} {x : X}
    (hf : IsIsothermalAt o g (chartAt ℂ (f x) ∘ f) x) (hfc : ContinuousAt f x) {e : R → R'}
    (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (f x)) (hne : curveDeriv e (f x) ≠ 0) :
    IsIsothermalAt o g (chartAt ℂ (e (f x)) ∘ (e ∘ f)) x := by
  obtain ⟨hF, hdet, c, hc, hform⟩ := hf
  set c₁ := chartAt ℂ (f x)
  set c₂ := chartAt ℂ (e (f x))
  have hT : DifferentiableAt ℂ (c₂ ∘ e ∘ c₁.symm) (c₁ (f x)) := by
    simpa [c₁, c₂, comp_def, differentiableWithinAt_univ] using
      ((mdifferentiableAt_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) _ _).1 he).2
  obtain ⟨a, ha⟩ : ∃ a, a = deriv (c₂ ∘ e ∘ c₁.symm) (c₁ (f x)) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := fun h0 => hne (by
    have hL : curveDeriv e (f x) = fderiv ℂ (c₂ ∘ e ∘ c₁.symm) (c₁ (f x)) := by
      rw [curveDeriv, he.mfderiv]
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hL, fderiv_eq_smul_deriv, ← ha, h0, smul_zero]
    rfl)
  have hev : (c₂ ∘ (e ∘ f)) =ᶠ[𝓝 x] (c₂ ∘ e ∘ c₁.symm) ∘ (c₁ ∘ f) := by
    filter_upwards [hfc.preimage_mem_nhds (c₁.open_source.mem_nhds (mem_chart_source ℂ _))]
      with z hz
    simp [c₁.left_inv hz]
  have hTR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c₂ ∘ e ∘ c₁.symm) ((c₁ ∘ f) x) :=
    (hT.restrictScalars ℝ).mdifferentiableAt
  have hD : ∀ v, coordDeriv o (c₂ ∘ (e ∘ f)) x v = a * coordDeriv o (c₁ ∘ f) x v := fun v => by
    have h1 : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c₂ ∘ (e ∘ f)) x : Plane →L[ℝ] ℂ) =
        ((fderiv ℂ (c₂ ∘ e ∘ c₁.symm) (c₁ (f x))).restrictScalars ℝ).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c₁ ∘ f) x : Plane →L[ℝ] ℂ) := by
      rw [hev.mfderiv_eq, mfderiv_comp x hTR hF, mfderiv_eq_fderiv]
      exact congrArg (fun A : ℂ →L[ℝ] ℂ => A.comp
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c₁ ∘ f) x : Plane →L[ℝ] ℂ)) (hT.fderiv_restrictScalars ℝ)
    refine (DFunLike.congr_fun h1 ((orientedModel o x).symm v)).trans ?_
    exact (fderiv_eq_smul_deriv (𝕜 := ℂ) (f := c₂ ∘ e ∘ c₁.symm) (x := c₁ (f x))
      (coordDeriv o (c₁ ∘ f) x v)).trans (by rw [smul_eq_mul, mul_comm, ha])
  refine ⟨(hTR.comp x hF).congr_of_eventuallyEq hev, ?_, c / Complex.normSq a,
    div_pos hc (Complex.normSq_pos.2 ha0), fun u v => ?_⟩
  · rw [show coordDeriv o (c₂ ∘ (e ∘ f)) x = (ContinuousLinearMap.mul ℝ ℂ a).comp
      (coordDeriv o (c₁ ∘ f) x) from ContinuousLinearMap.ext hD]
    exact lt_of_lt_of_eq (mul_pos (lt_of_lt_of_eq (Complex.normSq_pos.2 ha0) (det_mulCLM a).symm)
      hdet) (LinearMap.det_comp _ _).symm
  · rw [hD, hD, hform, map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.re_ofReal_mul]
    field_simp [(Complex.normSq_pos.2 ha0).ne']

/-- A differential that is positive in the oriented models preserves orientation. -/
theorem preservesAt_of_chartSign_mul_det_pos {f : X → Y} {x : X}
    (h : 0 < chartSign o' (f x) * chartSign o x * (planeDeriv f x).det) :
    o.PreservesAt o' f x := by
  classical
  set w₀ : _root_.Orientation ℝ Plane (Fin (Module.finrank ℝ Plane)) :=
    (Manifold.Orientation.euclidean 2).toFun (0 : Plane)
  refine (Manifold.carriesOrientation_iff_sign_det (E := Plane) w₀ (o.toFun x) (o'.toFun (f x))
    (planeDeriv f x)).2 ?_
  have hdet : (planeDeriv f x).det = LinearMap.det (planeDeriv f x : Plane →ₗ[ℝ] Plane) := rfl
  rw [hdet] at h
  change 0 < o'.sign w₀ (f x) * o.sign w₀ x * LinearMap.det _ at h
  rw [Manifold.Orientation.sign, Manifold.Orientation.sign] at h
  rcases lt_trichotomy (LinearMap.det (planeDeriv f x : Plane →ₗ[ℝ] Plane)) 0 with hd | hd | hd
  · rw [sign_neg hd]
    split_ifs at h ⊢ <;> first | rfl | linarith
  · rw [hd, mul_zero] at h
    exact absurd h (lt_irrefl _)
  · rw [sign_pos hd]
    split_ifs at h ⊢ <;> first | rfl | linarith

/-- **A biholomorphism read between surfaces with metrics is conformal.** -/
theorem isConformal_of_comp_eq {f : X → R} (hf : Continuous f)
    (hiso : ∀ x, IsIsothermalAt o g (chartAt ℂ (f x) ∘ f) x) {f' : Y → R'}
    (hiso' : ∀ y, IsIsothermalAt o' g' (chartAt ℂ (f' y) ∘ f') y) (h : X ≃ₜ Y)
    (hh : ContMDiff (𝓡 2) (𝓡 2) 1 h) (e : RiemannSurface.Biholomorph R R')
    (hcomm : ∀ x, f' (h x) = e.toEquiv (f x)) : IsConformal o o' g g' h := by
  have hline : ∀ p : R, curveDeriv e.toEquiv p ≠ 0 := fun p h0 => by
    have hc := curveDeriv_comp (x := p) e.mdifferentiable_invFun e.mdifferentiable_toFun
    replace h0 : curveDeriv e.toFun p = 0 := h0
    rw [show (e.invFun ∘ e.toFun : R → R) = id from funext e.toEquiv.symm_apply_apply,
      curveDeriv_id, h0, ContinuousLinearMap.comp_zero] at hc
    exact one_ne_zero (DFunLike.congr_fun hc 1)
  have key : ∀ x, IsIsothermalAt o g (chartAt ℂ (f' (h x)) ∘ f' ∘ h) x := fun x => by
    rw [show (f' ∘ h : X → R') = e.toEquiv ∘ f from funext hcomm, hcomm x]
    exact (hiso x).chart_comp hf.continuousAt (e.mdifferentiable_toFun _) (hline _)
  have hpre : o.Preserves o' h := fun x => by
    obtain ⟨hF, hdet', -, -, -⟩ := hiso' (h x)
    obtain ⟨-, hdet, -, -, -⟩ := key x
    set τ := orientedModel o x
    set τ' := orientedModel o' (h x)
    set T : ℂ →L[ℝ] ℂ :=
      ((τ' : Plane →L[ℝ] ℂ).comp (planeDeriv h x)).comp (τ.symm : ℂ →L[ℝ] Plane)
    have e' : coordDeriv o (chartAt ℂ (f' (h x)) ∘ f' ∘ h) x =
        (coordDeriv o' (chartAt ℂ (f' (h x)) ∘ f') (h x)).comp T := by
      have hc : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ((chartAt ℂ (f' (h x)) ∘ f') ∘ h) x : Plane →L[ℝ] ℂ) =
          (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f' (h x)) ∘ f') (h x) : Plane →L[ℝ] ℂ).comp
            (planeDeriv h x) := mfderiv_comp x hF ((hh x).mdifferentiableAt one_ne_zero)
      ext1 v
      change (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f' (h x)) ∘ f' ∘ h) x : Plane →L[ℝ] ℂ)
          (τ.symm v) = (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f' (h x)) ∘ f') (h x) : Plane →L[ℝ] ℂ)
        (τ'.symm (τ' (planeDeriv h x (τ.symm v))))
      rw [τ'.symm_apply_apply]
      exact DFunLike.congr_fun hc (τ.symm v)
    rw [e', show ((coordDeriv o' (chartAt ℂ (f' (h x)) ∘ f') (h x)).comp T).det =
      (coordDeriv o' (chartAt ℂ (f' (h x)) ∘ f') (h x)).det * T.det from
      LinearMap.det_comp _ _] at hdet
    have hT : 0 < T.det := (pos_iff_pos_of_mul_pos hdet).1 hdet'
    simp only [T, τ, τ', det_model_comp] at hT
    exact preservesAt_of_chartSign_mul_det_pos hT
  refine ⟨hh, hpre, fun x => ?_⟩
  exact (key x).exists_eq_smul
    ((hiso' (h x)).comp ((hh x).mdifferentiableAt one_ne_zero) (hpre x))

/-- **Conformal homeomorphisms of a connected surface agreeing near a point are equal.** -/
theorem IsConformal.eq_of_eventuallyEq [T2Space X] [PreconnectedSpace X] [T2Space Y] {f f' : X ≃ₜ Y}
    (hf : IsConformal o o' g g' f) (hf' : IsConformal o o' g g' f') (hg : IsMetric g)
    (hg' : IsMetric g') {x₀ : X} (h : (f : X → Y) =ᶠ[𝓝 x₀] f') (x : X) : f x = f' x := by
  have hconn : PreconnectedSpace (IsothermalSurface o hg) := ‹PreconnectedSpace X›
  have ht2 : T2Space (IsothermalSurface o' hg') := ‹T2Space Y›
  exact congrArg (toIsothermal o' hg').symm (Moduli.apply_eq_of_eventuallyEq
    (hf.mdifferentiable (hg := hg) (hg' := hg')) (hf'.mdifferentiable (hg := hg) (hg' := hg'))
    (x₀ := toIsothermal o hg x₀)
    (h.mono fun y hy => congrArg (toIsothermal o' hg') hy) (x := toIsothermal o hg x)
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))

end StableMappingClass.Recon
