/-
Solutions of the monopole equations on the cylinder and paths against the gradient on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombDerivative
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.BlownUp.VelocityBound
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.MonopoleFloer.Moduli.Cylinder
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.MonopoleFloer.Reducible.RadialEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.WeightedContinuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TemporalGauge

/-!
# Monopoles on the cylinder as paths

The spinor of a solution on the cylinder is zero in no slice, by unique continuation.  So the
solution restricts to a path on the blow-up.  In temporal gauge this path moves against the gradient
on the blow-up, and every such path belongs to a solution.

## Main results

* `MonopoleFloer.IsCylinderMonopole.exists_time_eq_zero`: the temporal gauge.
* `MonopoleFloer.IsCylinderMonopole.spinor_ne_zero`: unique continuation.
* `MonopoleFloer.IsCylinderMonopole.isTrajectoryOn_slice`,
  `MonopoleFloer.IsTrajectoryOn.exists_isCylinderMonopole`: **solutions and paths.**
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open SeibergWitten
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The spinor part of the gradient is homogeneous. -/
theorem spinorGradient_smul_spinor {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    spinorGradient he u q ⟨a, s, r • φ⟩ = r • spinorGradient he u q ⟨a, s * r, φ⟩ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, spinorGradient_reducible, spinorGradient_reducible,
      reducibleDirac_smul hu hu0 hq ha hφ]
  · funext y
    have h1 : s * r ≠ 0 := mul_ne_zero hs hr
    simp only [spinorGradient, blownPerturbation, BlownUp.radius_mk, BlownUp.form_mk,
      BlownUp.spinor_mk, if_pos hs, if_pos h1, Pi.smul_apply, BlownUp.blowDown, smul_add,
      diracOperator_smul a r hφ, smul_smul]
    congr 2
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hr, mul_one]

/-- The perturbation on the blow-up is bounded by the spinor, along a path for a short time. -/
private theorem exists_integral_blownPerturbation_le {w : ℝ → Field Y} (hw : IsSmoothFamily w)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : ∃ C : ℝ, ∀ᶠ r in 𝓝 t,
      ∫ y, ‖blownPerturbation q ⟨(w r).1, s, (w r).2⟩ y‖ ^ 2 ∂frameVolume e ≤
        C * ∫ y, ‖(w r).2 y‖ ^ 2 ∂frameVolume e := by
  suffices h : ∃ C : ℝ, ∀ᶠ r in 𝓝 t, ∀ σ ∈ Icc 0 s,
      fieldNorm e 0 (fieldDerivative q ![(0, (w r).2)] ((w r).1, σ • (w r).2)) ≤
        C * fieldNorm e 0 (0, (w r).2) by
    obtain ⟨C, hC⟩ := h
    refine ⟨C ^ 2, hC.mono fun r hr => ?_⟩
    obtain ⟨σ, hσ, h1⟩ := exists_fieldNorm_blownPerturbation_le hu hu0 hq
      (c := ⟨(w r).1, s, (w r).2⟩) (isSmoothField_slice hw r) hs
    have h2 := h1.trans (hr σ hσ)
    rw [fieldNorm_spinor, fieldNorm_spinor] at h2
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h3
  have hfam : IsSmoothFamily fun p : ℝ × ℝ => (((w p.1).1, p.2 • (w p.1).2) : Field Y) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (ℝ × ℝ) × Y => (p.1.1, p.2) :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ⟨hw.1.comp h1, (contDiff_snd.contMDiff.comp contMDiff_fst).smul (hw.2.comp h1)⟩
  refine isCompact_Icc.induction_on (p := fun K => ∃ C : ℝ, ∀ᶠ r in 𝓝 t, ∀ σ ∈ K,
    fieldNorm e 0 (fieldDerivative q ![(0, (w r).2)] ((w r).1, σ • (w r).2)) ≤
      C * fieldNorm e 0 (0, (w r).2)) ⟨0, by simp⟩ ?_ ?_ fun σ₀ hσ₀ => ?_
  · rintro K K' h ⟨C, hC⟩
    exact ⟨C, hC.mono fun r hr σ hσ => hr σ (h hσ)⟩
  · rintro K K' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨max C C', (hC.and hC').mono fun r hr σ hσ => ?_⟩
    have h0 : 0 ≤ fieldNorm e 0 (0, (w r).2) := Real.sqrt_nonneg _
    exact hσ.elim (fun h => (hr.1 σ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
      fun h => (hr.2 σ h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  · have hs (r σ : ℝ) : IsSmoothField (((w r).1, σ • (w r).2) : Field Y) :=
      ⟨(isSmoothField_slice hw r).1,
        (σ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (isSmoothField_slice hw r).2⟩
    have hx := hs t σ₀
    obtain ⟨ε, hε, C, hC⟩ := exists_le_of_extendsContinuously he hq.smooth
      (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le 2) 0) hx
    have h1 : Continuous fun p : ℝ × ℝ => fieldNorm e 2 ((((w p.1).1, p.2 • (w p.1).2) : Field Y) -
        ((w t).1, σ₀ • (w t).2)) := continuous_fieldNorm_family he
          ⟨hfam.1.sub (isSmoothFamily_const hx).1, hfam.2.sub (isSmoothFamily_const hx).2⟩ 2
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, σ₀), fieldNorm e 2 ((((w p.1).1, p.2 • (w p.1).2) : Field Y) -
        ((w t).1, σ₀ • (w t).2)) ≤ ε := by
      refine (h1.tendsto (t, σ₀)).eventually_le_const ?_
      rwa [sub_self, ← zero_smul ℝ, fieldNorm_smul he 2 hx, abs_zero, zero_mul]
    rw [nhds_prod_eq] at h2
    obtain ⟨pa, hpa, pb, hpb, h3⟩ := eventually_prod_iff.1 h2
    refine ⟨{σ | pb σ}, mem_nhdsWithin_of_mem_nhds hpb, C, hpa.mono fun r hr σ hσ => ?_⟩
    have h4 := hC _ (hs r σ) (h3 hr hσ) ![(0, (w r).2)] fun i =>
      (Subsingleton.elim (α := Fin 1) 0 i) ▸ ⟨contMDiff_const, (isSmoothField_slice hw r).2⟩
    simpa [pathNormNat_const] using h4

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] hu hu0 hq in
/-- The velocity for a connection without a time component. -/
theorem gaugeVelocity_zero (w : ℝ → Field Y) (t : ℝ) :
    gaugeVelocity he u 0 w t = timeDeriv 1 w t := by
  have h1 : (fun y => (0 : ℝ → Y → ℝ) t y / 2) = 0 := funext fun _ => zero_div _
  rw [gaugeVelocity, h1, orbitDirection_zero, add_zero]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] hu hu0 hq in
/-- The equations in temporal gauge. -/
theorem IsCylinderMonopole.timeDeriv_eq {P : CylinderField Y} (hP : IsCylinderMonopole he u q P)
    (h0 : P.time = 0) (t : ℝ) :
    timeDeriv 1 P.fields t = -rayGradient he u q P.scale (P.fields t) := by
  rw [← hP.gaugeVelocity_eq, h0, gaugeVelocity_zero]

/-- **Unique continuation**: the spinor of a solution in temporal gauge is zero in no slice. -/
theorem IsCylinderMonopole.spinor_ne_zero {P : CylinderField Y} (hP : IsCylinderMonopole he u q P)
    (h0 : P.time = 0) (t : ℝ) : (P.fields t).2 ≠ 0 := by
  obtain ⟨t₁, ht₁⟩ := hP.exists_ne_zero
  refine fun ht => ht₁ (spinor_eq_zero_of_integral_le he hu hu0 hP.isSmoothFamily ordConnected_univ
    (fun t _ => ?_) (mem_univ t) ht (mem_univ t₁))
  set w := P.fields
  have hw := hP.isSmoothFamily
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC⟩ := exists_integral_blownPerturbation_le hu hu0 hq hw hP.scale_nonneg t
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn
      (f := fun p : ℝ × Y => imQCLM ((w p.1).1 p.2))
      (imQCLM.continuous.comp hw.1.continuous).continuousOn
  refine ⟨K ^ 2 / 2 + 2 * C, ?_⟩
  filter_upwards [hC, Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with r hr hrt
  set p := blownPerturbation q ⟨(w r).1, P.scale, (w r).2⟩
  have h4 (y : Y) : ‖(timeDeriv 1 w r).2 y + diracOperator he u 0 (w r).2 y‖ ^ 2 ≤
      K ^ 2 / 2 * ‖(w r).2 y‖ ^ 2 + 2 * ‖p y‖ ^ 2 := by
    set S := spinorSMul (direction he u y) Complex.I
      (SeibergWitten.clifford ((w r).1 y) ((w r).2 y))
    have h5 : (timeDeriv 1 w r).2 y + diracOperator he u 0 (w r).2 y = (1 / 2 : ℝ) • S - p y := by
      rw [show timeDeriv 1 w r = _ from hP.timeDeriv_eq h0 r]
      simp only [Prod.snd_neg, Pi.neg_apply, rayGradient, spinorGradient, diracOperator,
        Pi.zero_apply, BlownUp.form_mk, BlownUp.spinor_mk]
      rw [dirac_eq_add he u y ((w r).1 y)]
      abel
    have h6 : ‖S‖ ≤ K * ‖(w r).2 y‖ := by
      rw [norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (by simp),
        SeibergWitten.clifford, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK (r, y) ⟨hrt, mem_univ y⟩) (norm_nonneg _)
    have h7 : ‖(1 / 2 : ℝ) • S - p y‖ ≤ ‖S‖ / 2 + ‖p y‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg one_half_pos.le, one_div_mul_eq_div]
    rw [h5]
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    nlinarith [sq_nonneg (‖S‖ / 2 - ‖p y‖)]
  have hwr := isSmoothField_slice hw r
  have i1 : Integrable (fun y => ‖(timeDeriv 1 w r).2 y + diracOperator he u 0 (w r).2 y‖ ^ 2)
      (frameVolume e) := by
    have h5 := isSmoothField_gradient he hn (x := (0, (w r).2)) ⟨contMDiff_const, hwr.2⟩
    refine integrable_frameVolume he
      (((isSmoothField_slice (isSmoothFamily_timeDeriv hw 1) r).2.continuous.add ?_).norm.fun_pow 2)
    simpa [gradient] using h5.2.continuous
  have i2 : Integrable (fun y => ‖(w r).2 y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hwr.2.continuous.norm.fun_pow 2)
  have i3 : Integrable (fun y => ‖p y‖ ^ 2) (frameVolume e) := by
    have h5 := (contMDiff_spinorGradient_of_isTame hu hu0 hq
      (c := ⟨(w r).1, P.scale, (w r).2⟩) hwr).continuous.sub
        (isSmoothField_gradient he hn hwr).2.continuous
    refine integrable_frameVolume he ((h5.congr fun y => ?_).norm.fun_pow 2)
    simp only [Pi.sub_apply, spinorGradient, gradient, Prod.snd_zero, Pi.zero_apply, add_zero]
    exact add_sub_cancel_left _ _
  have h5 := integral_mono i1 ((i2.const_mul _).add (i3.const_mul _)) h4
  simp only [Pi.add_apply] at h5
  rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul] at h5
  linarith

/-- The gradient at a solution in temporal gauge and its component along the spinor. -/
private theorem IsCylinderMonopole.integral_inner_eq {P : CylinderField Y}
    (hP : IsCylinderMonopole he u q P) (h0 : P.time = 0) (t : ℝ) :
    spinorGradient he u q ⟨(P.fields t).1, P.scale, (P.fields t).2⟩ =
      (blowUp e (P.fields t)).radius • spinorGradient he u q (P.slice e t) ∧
    ∫ y, ⟪(blowUp e (P.fields t)).spinor y, -(spinorGradient he u q
      ⟨(P.fields t).1, P.scale, (P.fields t).2⟩ y)⟫ ∂frameVolume e =
        -((blowUp e (P.fields t)).radius * rate he u q (P.slice e t)) := by
  have hs := isSmoothField_slice hP.isSmoothFamily t
  have h1 := hP.spinor_ne_zero hu hu0 hq h0 t
  have hc := isConfiguration_blowUp he hs h1
  have h4 : spinorGradient he u q ⟨(P.fields t).1, P.scale, (P.fields t).2⟩ =
      (blowUp e (P.fields t)).radius • spinorGradient he u q (P.slice e t) := by
    rw [← congrArg Prod.snd (blowDown_blowUp he hs h1)]
    exact spinorGradient_smul_spinor hu hu0 hq hs.1 hc.1.1.2 P.scale hc.2.ne'
  refine ⟨h4, ?_⟩
  rw [h4]
  simp only [Pi.smul_apply, inner_neg_right, real_inner_smul_right, integral_neg,
    integral_const_mul]
  rfl

/-- **The norm of the spinor** of a solution in temporal gauge satisfies the radial equation. -/
theorem IsCylinderMonopole.hasDerivAt_radius {P : CylinderField Y}
    (hP : IsCylinderMonopole he u q P) (h0 : P.time = 0) (t : ℝ) :
    HasDerivAt (fun s => (blowUp e (P.fields s)).radius)
      (-rate he u q (P.slice e t) * (blowUp e (P.fields t)).radius) t := by
  have hw := hP.isSmoothFamily
  have h1 := hP.spinor_ne_zero hu hu0 hq h0
  have h2 := tangentTimeDeriv_blowUp he hw h1 t
  rw [hP.timeDeriv_eq h0] at h2
  refine ((isSmoothTangentPath_blowUp he hw h1).2.differentiable (by simp) t).hasDerivAt.congr_deriv
    ((congrArg (fun v : Tangent Y => v.2.1) h2).trans
      ((hP.integral_inner_eq hu hu0 hq h0 t).2.trans ?_))
  ring

/-- **The restrictions to the slices** of a solution in temporal gauge move against the gradient on
the blow-up. -/
theorem IsCylinderMonopole.isTrajectoryOn_slice {P : CylinderField Y}
    (hP : IsCylinderMonopole he u q P) (h0 : P.time = 0) :
    IsTrajectoryOn he u (fun _ => q) univ (P.slice e) := by
  have hw := hP.isSmoothFamily
  have h1 := hP.spinor_ne_zero hu hu0 hq h0
  have hs := isSmoothField_slice hw
  have hc (t : ℝ) := isConfiguration_blowUp he (hs t) (h1 t)
  have hγ := isSmoothTangentPath_blowUp he hw h1
  refine ⟨⟨hγ.1, contDiff_const.mul hγ.2⟩, fun t => ⟨(hc t).1.1, mul_nonneg hP.scale_nonneg
    (hc t).2.le, (hc t).1.2.2⟩, fun t _ => ?_⟩
  have h2 := tangentTimeDeriv_blowUp he hw h1 t
  rw [hP.timeDeriv_eq h0] at h2
  obtain ⟨h4, h5⟩ := hP.integral_inner_eq hu hu0 hq h0 t
  set c := blowUp e (P.fields t)
  have h3 : (P.fields t).2 = c.radius • c.spinor :=
    (congrArg Prod.snd (blowDown_blowUp he (hs t) (h1 t))).symm
  have h6 : ((P.slice e t).blowDown : Field Y) = ((P.fields t).1, P.scale • (P.fields t).2) := by
    rw [h3, smul_smul]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine (congrArg Prod.fst h2).trans ?_
    rw [blownGradient, h6]
    rfl
  · refine ((hP.hasDerivAt_radius hu hu0 hq h0 t).const_mul P.scale).deriv.trans ?_
    show _ = -(rate he u q (P.slice e t) * (P.scale * c.radius))
    ring
  · refine (congrArg (fun v : Tangent Y => v.2.2) h2).trans (funext fun y => ?_)
    show c.radius⁻¹ • (-(spinorGradient he u q ⟨(P.fields t).1, P.scale, (P.fields t).2⟩ y) -
      (∫ y, ⟪c.spinor y, -(spinorGradient he u q
        ⟨(P.fields t).1, P.scale, (P.fields t).2⟩ y)⟫ ∂frameVolume e) • c.spinor y) =
          -(spinorGradient he u q (P.slice e t) y - rate he u q (P.slice e t) • c.spinor y)
    rw [h5, h4, Pi.smul_apply, neg_smul, sub_neg_eq_add, mul_smul, ← smul_neg, ← smul_add,
      inv_smul_smul₀ (hc t).2.ne']
    abel

/-- The gradient is gauge equivariant. -/
theorem rayGradient_gaugeField {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (s : ℝ) {x : Field Y}
    (hx : IsSmoothField x) : rayGradient he u q s (gaugeField he u g x) =
      turnField he u g (rayGradient he u q s x) := by
  have h1 := gradient_gaugeField hq hu0 (contMDiff_direction he u hu hu0) hg (x := (x.1, s • x.2))
    ⟨hx.1, (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩
  rw [CylinderField.gaugeField_smul] at h1
  exact Prod.ext (congrArg Prod.fst h1 :) (funext fun y =>
    spinorGradient_gauge hu hu0 hq hg (c := ⟨x.1, s, x.2⟩) hx y)

/-- **The temporal gauge**: every solution is equivalent to one without a time component. -/
theorem IsCylinderMonopole.exists_time_eq_zero {P : CylinderField Y}
    (hP : IsCylinderMonopole he u q P) :
    ∃ P₀ : CylinderField Y, IsCylinderMonopole he u q P₀ ∧ P₀.time = 0 ∧
      P₀.IsEquivalent he u P := by
  have hn := contMDiff_direction he u hu hu0
  -- the perturbation with the same gradient on the ray
  let p (_ : ℝ) (x : Field Y) : Field Y :=
    rayGradient he u q P.scale x + -gradient he u (fun _ => 0) x
  have hp (t : ℝ) (x : Field Y) : gradient he u (p t) x = rayGradient he u q P.scale x := by
    rw [gradient_eq_add]
    simp [p]
  obtain ⟨θ, z, hθ, hz, hθc, hzw⟩ := exists_isFlowOn_of_gaugeVelocity he hu hu0 (p := p)
    (fun t g hg x hx => by
      simp only [p]
      rw [turnField_add, turnField_neg, rayGradient_gaugeField hu hu0 hq hg _ hx,
        gradient_gaugeField_of_equivariant hu0 hn hg hx (by simp [turnField, spinorSMul]; rfl)])
    (J := univ) hP.contMDiff_time hP.isSmoothFamily fun t _ => by
      rw [hP.gaugeVelocity_eq, hp t]
  have h1 : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  have hg (t : ℝ) := phaseTurn_mem_gaugeGroup hθ h1 t
  refine ⟨⟨0, z, P.scale⟩, ⟨contMDiff_const, hz.1, hP.scale_nonneg, ?_, fun t => ?_⟩, rfl,
    phaseTurn θ 1, 1, ?_, fun t => (hg t).2, one_pos, CylinderField.ext ?_ ?_ ?_⟩
  · obtain ⟨t, ht⟩ := hP.exists_ne_zero
    refine ⟨t, fun h => ht ?_⟩
    have h2 : (z t).2 = 0 := h
    rw [← hzw]
    funext y
    simp [turnPath, gaugeField, spinorSMul, h2]
  · exact (gaugeVelocity_zero z t).trans ((hz.2 t (mem_univ t)).trans (congrArg _ (hp t _)))
  · exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) ((show ContDiff ℝ ∞ fun t : ℝ =>
      Complex.exp ((t / 2 : ℝ) * Complex.I) from ((Complex.ofRealCLM.contDiff.comp
        (contDiff_id.div_const 2)).mul contDiff_const).cexp).comp_contMDiff hθ) contMDiff_const
  · rw [← hθc]
    funext t y
    have h2 := (hθ.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff.differentiable
      (by simp) t
    have h3 : HasDerivAt (fun s => phaseTurn θ 1 s y)
        (phaseTurn θ 1 t y * ((deriv (fun s => θ s y) t / 2 : ℝ) * Complex.I)) t :=
      (((h2.hasDerivAt.div_const 2).ofReal_comp.mul_const Complex.I).cexp.mul_const 1).congr_deriv
        (by simp [phaseTurn, Function.comp_def])
    simp only [CylinderField.gauge, h3.deriv, inv_mul_cancel_left₀ (norm_ne_zero_iff.1
      (((hg t).2 y).trans_ne one_ne_zero)), Complex.im_ofReal_mul, Complex.I_im, phaseTime]
    simp
    ring
  · rw [← hzw]
    funext t
    simp [CylinderField.gauge, turnPath]
  · simp [CylinderField.gauge]

/-- **Every path against the gradient** on the blow-up consists of the restrictions of a solution in
temporal gauge. -/
theorem IsTrajectoryOn.exists_isCylinderMonopole {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectoryOn he u (fun _ => q) univ γ) :
    ∃ P : CylinderField Y, IsCylinderMonopole he u q P ∧ P.time = 0 ∧ P.slice e = γ := by
  have hs := hγ.isSmoothTangentPath
  have hΛ := contDiff_rate hu hu0 hq hs
  set N := radialSolution fun t => rate he u q (γ t) with hN
  have hN0 (t : ℝ) : 0 < N t := Real.exp_pos _
  have hNs : ContDiff ℝ ∞ N := contDiff_radialSolution hΛ
  have hr (t : ℝ) : (γ t).radius = (γ 0).radius * N t := by
    refine eq_mul_radialSolution hΛ.continuous (r := fun t => (γ t).radius) (fun t => ?_) t
    have h1 := congrArg (fun v : Tangent Y => v.2.1) (hγ.tangentTimeDeriv_eq t (mem_univ t))
    exact (hs.2.differentiable (by simp) t).hasDerivAt.congr_deriv (h1.trans (neg_mul _ _).symm)
  have hw : IsSmoothFamily fun t => (((γ t).form, N t • (γ t).spinor) : Field Y) :=
    ⟨hs.1.1, (hNs.contMDiff.comp contMDiff_fst).smul hs.1.2⟩
  have hb (t : ℝ) : blowUp e (((γ t).form, N t • (γ t).spinor) : Field Y) =
      ⟨(γ t).form, N t, (γ t).spinor⟩ :=
    blowUp_blowDown (c := ⟨(γ t).form, N t, (γ t).spinor⟩)
      ⟨(hγ.isConfiguration t).1, (hN0 t).le, (hγ.isConfiguration t).2.2⟩ (hN0 t).ne'
  refine ⟨⟨0, fun t => ((γ t).form, N t • (γ t).spinor), (γ 0).radius⟩, ⟨contMDiff_const, hw,
    (hγ.isConfiguration 0).2.1,
    ⟨0, smul_ne_zero (hN0 0).ne' (spinor_ne_zero (hγ.isConfiguration 0))⟩,
    fun t => (gaugeVelocity_zero _ t).trans ?_⟩, rfl, funext fun t => ?_⟩
  · have h1 := hγ.tangentTimeDeriv_eq t (mem_univ t)
    have hd (y : Y) := contDiff_of_isSmoothFamily hs.1 y
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · refine (deriv_pi fun k => (contDiff_pi.1 (hd y).1 k).differentiable (by simp) t).trans ?_
      have h2 : (γ t).blowDown = ((γ t).form, (γ 0).radius • N t • (γ t).spinor) := by
        rw [smul_smul, ← hr]
        rfl
      refine (congrFun (congrArg Prod.fst h1) y).trans ?_
      rw [blownGradient, h2]
      rfl
    · refine ((hasDerivAt_radialSolution hΛ.continuous t).smul
        ((hd y).2.differentiable (by simp) t).hasDerivAt).deriv.trans ?_
      have h2 : deriv (fun s => (γ s).spinor y) t =
          -(spinorGradient he u q (γ t) y - rate he u q (γ t) • (γ t).spinor y) :=
        congrFun (congrArg (fun v : Tangent Y => v.2.2) h1) y
      have h3 := spinorGradient_smul_spinor hu hu0 hq (hγ.isConfiguration t).1.1
        (hγ.isConfiguration t).1.2 (γ 0).radius (hN0 t).ne'
      rw [← hr] at h3
      show _ = -(spinorGradient he u q ⟨(γ t).form, (γ 0).radius, N t • (γ t).spinor⟩ y)
      rw [h3]
      show N t • deriv (fun s => (γ s).spinor y) t + (-rate he u q (γ t) * N t) • (γ t).spinor y =
        -(N t • spinorGradient he u q (γ t) y)
      rw [h2]
      module
  · simp only [CylinderField.slice, hb, BlownUp.radius_mk, ← hr]

end MonopoleFloer
