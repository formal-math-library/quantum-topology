import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.BarycentreDefect
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CouplingAtoms
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.SmoothPoint
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The natural map

Sending a point to the barycentre of its measure on the target sphere gives an equivariant map
whose lift to the cone of forms is continuously differentiable, by the implicit function theorem.
Differentiating the equation of the barycentres gives the equation of its derivative.

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.exists_barycentreMap`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.contDiffOn_coneLift`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.fderiv_coneLift_spec`
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- Each point's measure has a barycentre, and the barycentres move as the homomorphism says. -/
theorem IsBoundaryCoupling.exists_barycentreMap (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x)) :
    ∃ F : UpperHalfSpace3 → UpperHalfSpace3, (∀ x, IsBarycentre (targetMeasure P x) (F x)) ∧
      ∀ (γ : Γ) x, F (γ.1 x) = φ γ (F x) := by
  have hu : ∀ x, ∃! y, IsBarycentre (targetMeasure P x) y := fun x => by
    have := hP.isProbabilityMeasure_targetMeasure x
    have := hat x
    exact existsUnique_isBarycentre _
  refine ⟨fun x => (hu x).exists.choose, fun x => (hu x).exists.choose_spec, fun γ x =>
    (hu _).unique (hu _).exists.choose_spec ?_⟩
  rw [hP.targetMeasure_smul]
  exact (hu x).exists.choose_spec.map_smul _

variable {F : UpperHalfSpace3 → UpperHalfSpace3}

/-- Over the form of a point the one timelike zero of the defect is the form of the barycentre
of that point's measure. -/
theorem IsBoundaryCoupling.barycentreDefect_eq_zero_iff (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x))
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) {t u : Fin 4 → ℝ} (ht : t ∈ timelike)
    (hu : u ∈ timelike) :
    barycentreDefect P (t, u) = 0 ↔ u = lorentzPoint (F (rayPoint t)) := by
  have := hP.isProbabilityMeasure
  have := hP.isProbabilityMeasure_targetMeasure (rayPoint t)
  have := hat (rayPoint t)
  rw [barycentreDefect_eq ht hu, sub_eq_zero]
  refine ⟨fun h => ?_, fun h => h ▸ hF _⟩
  have hd : ∀ η : IdealSphere, formInner u η.1 ≠ 0 := fun η => (formInner_pos hu η.isConeForm).ne'
  have h1 : formInner u u = 1 := by
    have h2 := congrArg (formCLM u) h
    rw [← (formCLM u).integral_comp_comm ((show Continuous fun η : IdealSphere =>
      (formInner u η.1)⁻¹ • η.1 by fun_prop (disch := exact hd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))] at h2
    calc formInner u u
        = ∫ η, formCLM u ((formInner u η.1)⁻¹ • η.1) ∂targetMeasure P (rayPoint t) := h2.symm
      _ = ∫ _, (1 : ℝ) ∂targetMeasure P (rayPoint t) :=
        integral_congr_ae (Eventually.of_forall fun η => by
          show formCLM u _ = 1
          rw [_root_.map_smul, formCLM_apply, smul_eq_mul, inv_mul_cancel₀ (hd η)])
      _ = 1 := by simp
  have hu' : u = lorentzPoint (rayPoint u) := by
    conv_lhs => rw [eq_smul_lorentzPoint hu, h1, Real.sqrt_one, one_smul]
  have hb : IsBarycentre (targetMeasure P (rayPoint t)) (rayPoint u) := by
    unfold IsBarycentre
    rw [← hu']
    exact h
  rw [hu', (existsUnique_isBarycentre (targetMeasure P (rayPoint t))).unique hb (hF _)]

/-- The derivative of the defect in the barycentre is invertible. -/
theorem IsBoundaryCoupling.isInvertible_fderiv_barycentreDefect (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x))
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) {t : Fin 4 → ℝ} (ht : t ∈ timelike) :
    (fderiv ℝ (barycentreDefect P) (t, lorentzPoint (F (rayPoint t))) ∘L
      ContinuousLinearMap.inr ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)).IsInvertible := by
  have := hP.isProbabilityMeasure
  have := hP.isProbabilityMeasure_targetMeasure (rayPoint t)
  have := hat (rayPoint t)
  set Y := lorentzPoint (F (rayPoint t))
  have hq : (t, Y) ∈ timelike ×ˢ timelike := ⟨ht, lorentzPoint_timelike _⟩
  set L := fderiv ℝ (barycentreDefect P) (t, Y) ∘L
    ContinuousLinearMap.inr ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)
  have hd : ∀ η : IdealSphere, formInner Y η.1 ^ 2 ≠ 0 := fun η =>
    pow_ne_zero 2 (η.formInner_pos _).ne'
  have hL : ∀ v, L v =
      -(∫ η, (formInner v η.1 / formInner Y η.1 ^ 2) • η.1 ∂targetMeasure P (rayPoint t) + v) := by
    intro v
    show fderiv ℝ (barycentreDefect P) (t, Y) (0, v) = _
    rw [(hasFDerivAt_barycentreDefect hq).fderiv, sub_apply,
      ContinuousLinearMap.integral_apply (integrable_defectKernelDeriv hq),
      integral_targetMeasure _ (by fun_prop (disch := exact hd)), neg_add, ← sub_eq_add_neg,
      ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h0 : formInner t (0 : Fin 4 → ℝ) = 0 ∧ formInner z.1.1 (0 : Fin 4 → ℝ) = 0 := by
      simp [formInner]
    simp only [defectKernelDeriv_apply, h0.1, h0.2, mul_zero, sub_zero, zero_sub,
      poisson_rayPoint ht, smul_smul, neg_smul, neg_inj, formInner_comm z.2.1 v]
    congr 1
    have := (formInner_pos ht z.1.isConeForm).ne'
    have := hd z.2
    field_simp
  have hinj : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h : L v = 0 := hv
    rw [hL, neg_eq_zero] at h
    exact (hF _).eq_zero_of_linearised h
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,
    by ext v : 1; rfl⟩

/-- The form of the barycentre is continuously differentiable in the form of the point. -/
theorem IsBoundaryCoupling.contDiffOn_lorentzPoint_barycentre (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x))
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) :
    ContDiffOn ℝ 1 (fun t => lorentzPoint (F (rayPoint t))) timelike := by
  have := hP.isProbabilityMeasure
  intro t ht
  have hY := lorentzPoint_timelike (F (rayPoint t))
  set q : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (t, lorentzPoint (F (rayPoint t)))
  have hG : ContDiffAt ℝ 1 (barycentreDefect P) q :=
    contDiffOn_barycentreDefect.contDiffAt
      ((isOpen_timelike.prod isOpen_timelike).mem_nhds ⟨ht, hY⟩)
  have hi := hP.isInvertible_fderiv_barycentreDefect hat hF ht
  have hψ := hG.contDiffAt_implicitFunction one_ne_zero hi
  refine (hψ.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hG.eventually_apply_implicitFunction one_ne_zero hi, isOpen_timelike.mem_nhds ht,
    hψ.continuousAt.preimage_mem_nhds (isOpen_timelike.mem_nhds
      (by rw [hG.implicitFunction_apply_self one_ne_zero hi]; exact hY))] with s hs hst hsu
  refine ((hP.barycentreDefect_eq_zero_iff hat hF hst hsu).1 ?_).symm
  rw [hs]
  exact (hP.barycentreDefect_eq_zero_iff hat hF ht hY).2 rfl

/-- The natural map lifts to a continuously differentiable map of the cone. -/
theorem IsBoundaryCoupling.contDiffOn_coneLift (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x))
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) :
    ContDiffOn ℝ 1 (coneLift F) timelike :=
  (contDiffOn_sqrt_formInner.of_le (by simp)).smul (hP.contDiffOn_lorentzPoint_barycentre hat hF)

/-- The derivative of the lift of the natural map carries the form of a point to that of its image
and its orthogonal forms to the orthogonal forms of the image, as the differentiated equation of
the barycentres says. -/
theorem IsBoundaryCoupling.fderiv_coneLift_spec (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x))
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) (x : UpperHalfSpace3) :
    fderiv ℝ (coneLift F) (lorentzPoint x) (lorentzPoint x) = lorentzPoint (F x) ∧
    ∀ a, formInner (lorentzPoint x) a = 0 →
      formInner (lorentzPoint (F x)) (fderiv ℝ (coneLift F) (lorentzPoint x) a) = 0 ∧
      ∀ w, formInner (lorentzPoint (F x)) w = 0 →
        -formInner (fderiv ℝ (coneLift F) (lorentzPoint x) a) w -
          ∫ η, formInner (fderiv ℝ (coneLift F) (lorentzPoint x) a) η.1 * formInner w η.1 /
            formInner (lorentzPoint (F x)) η.1 ^ 2 ∂targetMeasure P x =
        2 * ∫ z, poisson x z.1 * (formInner a z.1.1 / formInner (lorentzPoint x) z.1.1 *
          (formInner w z.2.1 / formInner (lorentzPoint (F x)) z.2.1)) ∂P := by
  have := hP.isProbabilityMeasure
  set X := lorentzPoint x with hXdef
  set Y := lorentzPoint (F x) with hYdef
  have hX := lorentzPoint_timelike x
  have hY := lorentzPoint_timelike (F x)
  have hray : rayPoint X = x := by simpa using rayPoint_smul_lorentzPoint one_pos x
  have hXX : formInner X X = 1 := by rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]
  have hdl : HasFDerivAt (coneLift F) (fderiv ℝ (coneLift F) X) X :=
    (((hP.contDiffOn_coneLift hat hF).differentiableOn one_ne_zero).differentiableAt
      (isOpen_timelike.mem_nhds hX)).hasFDerivAt
  obtain ⟨D, hD⟩ : ∃ D, HasFDerivAt (fun t => lorentzPoint (F (rayPoint t))) D X :=
    ⟨_, (((hP.contDiffOn_lorentzPoint_barycentre hat hF).differentiableOn one_ne_zero
      ).differentiableAt (isOpen_timelike.mem_nhds hX)).hasFDerivAt⟩
  refine ⟨?_, fun a ha => ?_⟩
  · -- the lift is homogeneous
    have h1 : HasDerivAt (fun s : ℝ => coneLift F (s • X)) (fderiv ℝ (coneLift F) X X) 1 := by
      have hs : HasDerivAt (fun s : ℝ => s • X) X 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const X
      exact hdl.comp_hasDerivAt_of_eq (1 : ℝ) hs (one_smul ℝ X).symm
    refine h1.unique (HasDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem
      (Ioi_mem_nhds one_pos) fun s hs => coneLift_smul_lorentzPoint F hs x))
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const Y
  -- the derivative of the lift at an orthogonal form is that of the barycentre
  have hDa : fderiv ℝ (coneLift F) X a = D a := by
    have hself : HasFDerivAt (fun t => formCLM t t)
        ((formCLM X).comp (ContinuousLinearMap.id ℝ _) + formCLM.flip X) X :=
      formCLM.hasFDerivAt.clm_apply (hasFDerivAt_id X)
    have h := ((hself.sqrt (by simp [hXX])).smul hD).unique hdl
    rw [← h]
    simp [hXX, ha, formInner_comm a X, hray]
  rw [hDa]
  refine ⟨?_, fun w hw => ?_⟩
  · have h := ((formCLM.hasFDerivAt.comp X hD).clm_apply hD).unique
      ((hasFDerivAt_const (1 : ℝ) X).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [formInner_lorentzPoint]))
    have := DFunLike.congr_fun h a
    simp [hray, formInner_comm (D a)] at this
    linarith
  -- differentiate the equation
  have hq : (X, Y) ∈ timelike ×ˢ timelike := ⟨hX, hY⟩
  have hpair : HasFDerivAt (fun t => (t, lorentzPoint (F (rayPoint t))))
      ((ContinuousLinearMap.id ℝ _).prod D) X := (hasFDerivAt_id X).prodMk hD
  have h := (HasFDerivAt.comp X (g := barycentreDefect P)
    (g' := ∫ z, defectKernelDeriv (X, Y) z ∂P -
      ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))
    (by rw [hray]; exact hasFDerivAt_barycentreDefect hq) hpair).unique
    ((hasFDerivAt_const (0 : Fin 4 → ℝ) X).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_timelike.mem_nhds hX) fun t ht =>
        ((hP.barycentreDefect_eq_zero_iff hat hF ht (lorentzPoint_timelike _)).2 rfl)))
  have h' := congrArg (formCLM w) (DFunLike.congr_fun h a)
  have hint := integrable_defectKernelDeriv (P := P) hq
  rw [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.integral_apply hint,
    map_sub, ← (formCLM w).integral_comp_comm (hint.apply_continuousLinearMap _), zero_apply,
    map_zero] at h'
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_snd', defectKernelDeriv_apply, _root_.map_smul, formCLM_apply,
    smul_eq_mul]
    at h'
  have hTne : ∀ z : IdealSphere × IdealSphere, formInner X z.1.1 ≠ 0 := fun z =>
    (z.1.formInner_pos x).ne'
  have hUne : ∀ z : IdealSphere × IdealSphere, formInner Y z.2.1 ≠ 0 := fun z =>
    (z.2.formInner_pos (F x)).ne'
  have hUne' : ∀ η : IdealSphere, formInner Y η.1 ^ 2 ≠ 0 := fun η =>
    pow_ne_zero 2 (η.formInner_pos (F x)).ne'
  rw [integral_targetMeasure x (by fun_prop (disch := exact hUne'))]
  have hI1 : Integrable (fun z : IdealSphere × IdealSphere => poisson x z.1 *
      (formInner a z.1.1 / formInner X z.1.1 * (formInner w z.2.1 / formInner Y z.2.1))) P :=
    (show Continuous _ by fun_prop (disch := first | exact hTne | exact hUne)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI2 : Integrable (fun z : IdealSphere × IdealSphere => poisson x z.1 •
      (formInner (D a) z.2.1 * formInner w z.2.1 / formInner Y z.2.1 ^ 2)) P :=
    (show Continuous _ by
      fun_prop (disch := exact fun z => pow_ne_zero 2 (hUne z))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have e : (fun z : IdealSphere × IdealSphere =>
      (2 / (formInner X z.1.1 ^ 2 * formInner Y z.2.1) * formInner X a -
        2 * formInner X X / (formInner X z.1.1 ^ 3 * formInner Y z.2.1) * formInner z.1.1 a -
        formInner X X / (formInner X z.1.1 ^ 2 * formInner Y z.2.1 ^ 2) * formInner z.2.1 (D a)) *
        formInner w z.2.1) = fun z =>
      -2 * (poisson x z.1 * (formInner a z.1.1 / formInner X z.1.1 *
        (formInner w z.2.1 / formInner Y z.2.1))) -
      poisson x z.1 • (formInner (D a) z.2.1 * formInner w z.2.1 / formInner Y z.2.1 ^ 2) := by
    funext z
    have := hTne z
    have := hUne z
    rw [poisson, ← hXdef, ha, hXX, formInner_comm z.1.1 a, formInner_comm z.2.1 (D a), smul_eq_mul]
    field_simp
    ring
  rw [e, integral_sub (hI1.const_mul _) hI2, integral_const_mul, formInner_comm w (D a)] at h'
  linarith

end Canon.UpperHalfSpace3

end
