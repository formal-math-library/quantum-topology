/-
Solutions of the linearised flow equation that vanish at one time.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.BlownUp.VelocityBound
import Canon.Lemmas.MonopoleFloer.Reducible.Dimension
import Canon.Lemmas.MonopoleFloer.Stable.BoundedDerivatives
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FlowUnique
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LinearUnique

/-!
# Unique continuation for the linearised flow equation

A variation of a trajectory on the blow-up that solves the linearised flow equation and vanishes at
one time is zero.  For a path of pairs the derivative of the gradient is a symmetric operator of
first order plus a term of order zero.  Off the boundary the blow-up has the same variations as the
pairs below.  On the boundary the one-form solves an equation of its own, then the component normal
to the boundary does, and then the spinor.

## Main results

* `MonopoleFloer.eq_zero_of_fieldNorm_pairFlow_le`: paths of pairs.
* `MonopoleFloer.IsTrajectory.eq_zero_of_apply_eq_zero`: variations of trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (isLocalFrameOn_cylinderFrame)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The derivatives of a tame perturbation along a smooth path are bounded, with one constant for a
short time. -/
private theorem exists_fieldNorm_fieldDerivative_path_le (hq : IsTame he u q) {z : ℝ → Field Y}
    (hz : IsSmoothFamily z) (t : ℝ) : ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ∀ v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative q ![v] (z s)) ≤ C * fieldNorm e 0 v := by
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × Y => ((z p.1).1 p.2, (z p.1).2 p.2) := hz.1.prodMk_space hz.2
  have h1 := supSize_lt_top (isLocalFrameOn_cylinderFrame he) (k := 3)
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (t - 1) (t + 1) ×ˢ (univ : Set Y))) hf
  obtain ⟨C, hC⟩ := exists_fieldNorm_fieldDerivative_le_of_supSize hq (ENNReal.toNNReal _)
  refine ⟨C, ?_⟩
  filter_upwards [Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with s hs
  refine hC (z s) (isSmoothField_slice hz s) ?_
  rw [ENNReal.coe_toNNReal h1.ne]
  exact (supSize_slice_le he hf s 3).trans
    (supSize_mono (prod_mono (singleton_subset_iff.2 hs) le_rfl))

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Unique continuation** for paths of pairs that nearly solve the linearised flow equation. -/
theorem eq_zero_of_fieldNorm_pairFlow_le {z w : ℝ → Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) (h : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t,
      fieldNorm e 0 (pairFlow he u q z w s) ≤ C * fieldNorm e 0 (w s)) {t₀ : ℝ} (h0 : w t₀ = 0) :
    w = 0 := by
  have hn := contMDiff_direction he u hu hu0
  refine eq_zero_of_fieldNorm_timeDeriv_le (he := he) hu hu0 hw (fun t => ?_) h0
  have h00 : IsSmoothFamily fun _ : ℝ => (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨C₁, h1⟩ := h t
  obtain ⟨C₂, h2⟩ := exists_fieldNorm_fieldDerivative_path_le hq hz t
  obtain ⟨C₃, h3⟩ := exists_fieldNorm_quadraticPart_sub_le (he := he) hu hu0
    (z := fun s => z s + w s) ⟨hz.1.add hw.1, hz.2.add hw.2⟩ hz t
  obtain ⟨C₄, h4⟩ := exists_fieldNorm_quadraticPart_sub_le (he := he) hu hu0 hw h00 t
  refine ⟨4 * (C₁ ^ 2 + C₂ ^ 2 + C₃ + C₄), ?_⟩
  filter_upwards [h1, h2, h3, h4] with s h1 h2 h3 h4
  have hzs := isSmoothField_slice hz s
  have hws := isSmoothField_slice hw s
  have hzw : IsSmoothField (z s + w s) := ⟨hzs.1.add hws.1, hzs.2.add hws.2⟩
  have h5 : quadraticPart he u 0 = 0 := Prod.ext (funext fun y => funext fun k => by
    simp [quadraticPart]) (funext fun y => by simp [quadraticPart])
  set P := pairFlow he u q z w s with hP
  set R := fieldDerivative q ![w s] (z s) with hR
  set Q := quadraticPart he u (z s + w s) - quadraticPart he u (z s) with hQ
  have h6 : timeDeriv 1 w s + fieldDerivative (gradient he u fun _ => 0) ![w s] 0 =
      P - R - (Q - quadraticPart he u (w s)) := by
    have h7 := gradient_sub (he := he) (u := u) hzw hzs
    rw [add_sub_cancel_left] at h7
    rw [hP, hQ, hR, pairFlow, fieldDerivative_gradient_eq_add hn hq.smooth hzs hws,
      fieldDerivative_gradient_eq_sub hzs hws, h7]
    abel
  have hsub {x y : Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y) :
      fieldNorm e 0 (x - y) ≤ fieldNorm e 0 x + fieldNorm e 0 y := by
    have h0 := isSmoothField_slice h00 0
    have h7 := fieldNorm_sub_le he hx h0 hy 0
    rwa [sub_zero, fieldNorm_sub_comm he h0 hy, sub_zero] at h7
  have hRs : IsSmoothField R := isSmoothField_fieldDerivative hq.smooth hzs hws
  have hPs : IsSmoothField P :=
    have h7 := isSmoothField_slice (isSmoothFamily_timeDeriv hw 1) s
    have h8 := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hzs hws
    ⟨h7.1.add h8.1, h7.2.add h8.2⟩
  have hq1 := isSmoothField_quadraticPart he u hu hu0 hzw
  have hq2 := isSmoothField_quadraticPart he u hu hu0 hzs
  have hq3 := isSmoothField_quadraticPart he u hu hu0 hws
  have hQs : IsSmoothField Q := ⟨hq1.1.sub hq2.1, hq1.2.sub hq2.2⟩
  rw [h6]
  have h7 := hsub (x := P - R) (y := Q - quadraticPart he u (w s))
    ⟨hPs.1.sub hRs.1, hPs.2.sub hRs.2⟩ ⟨hQs.1.sub hq3.1, hQs.2.sub hq3.2⟩
  have h8 := hsub hPs hRs
  have h9 := hsub hQs hq3
  have h10 := h2 _ hws
  rw [add_sub_cancel_left] at h3
  rw [h5, sub_zero, sub_zero] at h4
  have hnn (x : Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  have h11 := pow_le_pow_left₀ (hnn _) h1 2
  have h12 := pow_le_pow_left₀ (hnn _) h10 2
  rw [mul_pow] at h11 h12
  refine (pow_le_pow_left₀ (hnn _) (h7.trans (add_le_add h8 h9)) 2).trans (add_sq_le.trans ?_)
  linarith [add_sq_le (a := fieldNorm e 0 P) (b := fieldNorm e 0 R),
    add_sq_le (a := fieldNorm e 0 Q) (b := fieldNorm e 0 (quadraticPart he u (w s)))]

section Boundary

variable {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
  (hr : ∀ t, (γ t).radius = 0) {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v)
  (h0 : linearisedFlow he u q γ v = 0) {t₀ : ℝ} (h : v t₀ = 0)

include hγ hr hv h0

/-- The velocity of a solution along a path on the boundary. -/
private theorem tangentTimeDeriv_eq (t : ℝ) : tangentTimeDeriv v t =
    -((fieldDerivative (gradient he u q) ![(((v t).1, 0) : Field Y)] ((γ t).form, 0)).1,
      rate he u q (γ t) * (v t).2.1, fun y => diracVariation he u q (γ t).form (v t).1
        (γ t).spinor y + reducibleDirac he u q (γ t).form (v t).2.2 y - rate he u q (γ t) •
          (v t).2.2 y - (∫ y, ⟪(γ t).spinor y, diracVariation he u q (γ t).form (v t).1
            (γ t).spinor y⟫ ∂frameVolume e + 2 * ∫ y, ⟪reducibleDirac he u q (γ t).form
              (γ t).spinor y, (v t).2.2 y⟫ ∂frameVolume e) • (γ t).spinor y) := by
  have h1 : IsSmoothField ((γ t).form, (γ t).spinor) := isSmoothField_slice hγ.1 t
  have h2 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (hr t) rfl
  have h3 := hessian_boundary hu hu0 hq h1.1 (hv.2 t).1.1 h1.2 (hv.2 t).1.2 (v t).2.1
  rw [← h2] at h3
  exact eq_neg_of_add_eq_zero_left
    ((congrArg (tangentTimeDeriv v t + ·) h3.symm).trans (congrFun h0 t))

include h

/-- The one-forms of a solution that vanishes at one time are zero. -/
private theorem fst_eq_zero (t : ℝ) : (v t).1 = 0 := by
  have h1 := eq_zero_of_fieldNorm_pairFlow_le hu hu0 hq (he := he)
    (z := fun t => (((γ t).form, 0) : Field Y)) (w := fun t => (((v t).1, 0) : Field Y))
    ⟨hγ.1.1, contMDiff_const⟩ ⟨hv.1.1.1, contMDiff_const⟩ (fun t => ⟨0, .of_forall fun s => ?_⟩)
      (t₀ := t₀) (by rw [h]; rfl)
  · exact congrArg Prod.fst (congrFun h1 t)
  suffices h2 : pairFlow he u q (fun t => (((γ t).form, 0) : Field Y))
      (fun t => (((v t).1, 0) : Field Y)) s = 0 by
    rw [h2, zero_mul, fieldNorm_zero_field he]
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (γ s).form := (isSmoothField_slice hγ.1 s).1
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (v s).1 := (hv.2 s).1.1
  have h5 := reducibleDirac_smul hu hu0 hq h3 (hv.2 s).1.2 0
  rw [zero_smul, zero_smul] at h5
  have h6 := congrArg Prod.fst (tangentTimeDeriv_eq hu hu0 hq hγ hr hv h0 s)
  rw [pairFlow, timeDeriv_one, fieldDerivative_reducible hu hu0 hq h3 h4 (φ := 0) contMDiff_const,
    h5]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · refine (congrArg (· + _) ((deriv_pi fun k => ((contDiff_pi.1
      (contDiff_of_isSmoothFamily hv.1.1 y).1 k).differentiable (by simp) s)).trans
        (congrFun h6 y))).trans ?_
    simp
  · simp

/-- The components normal to the boundary of a solution that vanishes at one time are zero. -/
private theorem normal_eq_zero (t : ℝ) : (v t).2.1 = 0 := by
  have h1 := isSplitAlong_of_isTame hu hu0 hq hγ hr
  have h2 := eq_mul_radialSolution h1.contDiff_rate.continuous
    ((h1.linearisedFlow_eq_zero_iff hv).1 h0).2
  have h3 := h2 t₀
  rw [h, eq_comm] at h3
  rw [h2, (mul_eq_zero.1 h3).resolve_right (Real.exp_pos _).ne', zero_mul]

/-- The spinors of a solution that vanishes at one time are zero. -/
private theorem snd_eq_zero (hc : ∀ t, IsConfiguration e (γ t)) (t : ℝ) : (v t).2.2 = 0 := by
  have hK : IsSmoothFamily fun t => ((0, spinorGradient he u q (γ t)) : Field Y) :=
    ⟨contMDiff_const, contMDiff_spinorGradient_family hu hu0 hq hγ.1 hγ.2⟩
  let B : ℝ → ℝ := fun t => |rate he u q (γ t)| +
    2 * fieldNorm e 0 ((0, spinorGradient he u q (γ t)) : Field Y)
  have hB : Continuous B := (contDiff_rate hu hu0 hq hγ).continuous.abs.add
      (continuous_const.mul (continuous_fieldNorm_family he hK 0))
  have h1 := eq_zero_of_fieldNorm_pairFlow_le hu hu0 hq (he := he)
    (z := fun t => (((γ t).form, 0) : Field Y)) (w := fun t => ((0, (v t).2.2) : Field Y))
    ⟨hγ.1.1, contMDiff_const⟩ ⟨contMDiff_const, hv.1.1.2⟩ (fun t => ⟨B t + 1,
      (hB.continuousAt.eventually_le_const (lt_add_one (B t))).mono fun s hs => ?_⟩)
      (t₀ := t₀) (by rw [h]; rfl)
  · exact congrArg Prod.snd (congrFun h1 t)
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (γ s).form := (isSmoothField_slice hγ.1 s).1
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v s).2.2 := (hv.2 s).1.2
  have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (γ s).spinor := (isSmoothField_slice hγ.1 s).2
  have h6 := congrArg (fun w : Tangent Y => w.2.2) (tangentTimeDeriv_eq hu hu0 hq hγ hr hv h0 s)
  have h7 : pairFlow he u q (fun t => (((γ t).form, 0) : Field Y))
      (fun t => ((0, (v t).2.2) : Field Y)) s = rate he u q (γ s) • (0, (v s).2.2) +
        (2 * fieldInner e (0, spinorGradient he u q (γ s)) (0, (v s).2.2)) • (0, (γ s).spinor) := by
    rw [pairFlow, timeDeriv_one, fieldDerivative_reducible_spinor hu hu0 hq h3 h4]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp
    · refine (congrArg (· + reducibleDirac he u q (γ s).form (v s).2.2 y) (congrFun h6 y)).trans ?_
      have h8 : spinorGradient he u q (γ s) = reducibleDirac he u q (γ s).form (γ s).spinor := by
        rw [← spinorGradient_reducible]
        exact congrArg _ (BlownUp.ext rfl (hr s) rfl)
      simp [fst_eq_zero hu hu0 hq hγ hr hv h0 h s, diracVariation, fieldInner, h8]
      abel
  have h8 : IsSmoothField ((0, (v s).2.2) : Field Y) := ⟨contMDiff_const, h4⟩
  have h9 : IsSmoothField ((0, (γ s).spinor) : Field Y) := ⟨contMDiff_const, h5⟩
  have h10 := abs_fieldInner_le he (isSmoothField_slice hK s) h8
  rw [h7]
  refine (fieldNorm_add_le he 0 (isSmoothField_smul h8 _) (isSmoothField_smul h9 _)).trans ?_
  rw [fieldNorm_smul he 0 h8, fieldNorm_smul he 0 h9, fieldNorm_spinor (γ s).spinor, (hc s).2.2,
    Real.sqrt_one, mul_one, abs_mul, abs_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  linarith

end Boundary

/-- **Unique continuation** for variations of trajectories. -/
theorem IsTrajectory.eq_zero_of_apply_eq_zero {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v)
    (h0 : linearisedFlow he u q γ v = 0) {t₀ : ℝ} (h : v t₀ = 0) : v = 0 := by
  by_cases hr : ∃ t, 0 < (γ t).radius
  · have hn := contMDiff_direction he u hu hu0
    have hr (t : ℝ) := hγ.radius_pos hu hu0 hq hr.choose_spec t
    have h1 := eq_zero_of_fieldNorm_pairFlow_le hu hu0 hq (he := he) (z := fun t => (γ t).blowDown)
      ⟨hγ.1.1.1, (hγ.1.2.contMDiff.comp contMDiff_fst).smul hγ.1.1.2⟩
      (isSmoothFamily_pushTangent hγ.1 hv.1) (fun t => ⟨0, .of_forall fun s => ?_⟩) (t₀ := t₀)
        (by rw [h]; simp [pushTangent])
    · refine funext fun t => ?_
      rw [← liftTangent_pushTangent he (hγ.2.1 t) (hr t).ne' (hv.2 t).1.2.continuous (hv.2 t).2,
        congrFun h1 t]
      simp [liftTangent]
    · have h2 : pushTangent (γ s) 0 = 0 := Prod.ext rfl (by simp [pushTangent])
      rw [← pushTangent_linearisedFlow he hγ.1 hγ.2.1 (fun t => (hr t).ne') hn hq.smooth
        hγ.2.2.1 hv, h0, Pi.zero_apply, h2, fieldNorm_zero_field he, zero_mul]
  · simp only [not_exists, not_lt] at hr
    have hr (t : ℝ) : (γ t).radius = 0 := (hr t).antisymm (hγ.2.1 t).2.1
    exact funext fun t => Prod.ext (fst_eq_zero hu hu0 hq hγ.1 hr hv h0 h t)
      (Prod.ext (normal_eq_zero hu hu0 hq hγ.1 hr hv h0 h t)
        (snd_eq_zero hu hu0 hq hγ.1 hr hv h0 h hγ.2.1 t))

end MonopoleFloer
