/-
The velocity of a trajectory of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.Signs.Kernel
import Canon.Lemmas.MonopoleFloer.Signs.ZeroDirection
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.BlownUp.SpinorRotation
import Canon.Lemmas.MonopoleFloer.Signs.GaugeDirectionZero
import Canon.Lemmas.MonopoleFloer.Signs.NegativeGaugeFixing
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator

/-!
# The velocity of a trajectory

The gradient on the blow-up is orthogonal to the gauge orbits, also on the boundary, where this is
the symmetry of the Dirac operator.  So the velocity of a trajectory solves the linearised flow
equation with gauge fixing.  It is bounded, as trajectories converge with all derivatives, and so it
decays.

## Main results

* `MonopoleFloer.integral_inner_spinorGradient`, `MonopoleFloer.gaugeFixing_blownGradient`: the
  gradient is orthogonal to the gauge orbits.
* `MonopoleFloer.eq_of_velocity_eq_zero`: paths with velocity zero rest.
* `MonopoleFloer.pathOperator_velocity`: **the equation**.
* `MonopoleFloer.velocity_mem_weightedPaths`: the velocity decays.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm)
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul spinorSMul_smul contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

/-- Paths of sections with bounded derivatives in every order are bounded at every point with their
velocity. -/
theorem FurtherProofs.MonopoleKnot.IsJetScale.exists_norm_deriv_le {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] {T : Module.End ℝ (FrameFields e.isFrame P)}
    {hT : SolvableOperator T}
    (hJ : IsJetScale hT) {p : ℝ → FrameFields e.isFrame P}
    (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t)) (hb : IsBddFieldPath hT p) :
    ∃ C, ∀ t y, ‖p t y‖ ≤ C ∧ ‖deriv (fun s => p s y) t‖ ≤ C := by
  obtain ⟨A, hA0, hA⟩ := FarTopology.InstantonClosed.exists_norm_le_jetNorm (V := P) e.isFrame
    (by simp)
  obtain ⟨B, hB⟩ := hJ.exists_jetNorm_le 2
  obtain ⟨⟨C, hC⟩, w, hw, -, D, hD⟩ := hb 2 1
  have hd := FarTopology.InstantonClosed.contMDiff_timeDeriv hp
  have key (v : FrameFields e.isFrame P) (y : Y) : ‖v y‖ ≤ A * (|B| * ‖hT.embed 2 v‖) :=
    (hA _ v.contMDiff y).trans (mul_le_mul_of_nonneg_left ((hB v).trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))) hA0)
  have h1 (t : ℝ) : hT.embed 2 (.mk e.isFrame _
      (FarTopology.InstantonClosed.contMDiff_slice hd t)) = w t :=
    (hJ.hasDerivAt_embed hp (fun y => FarTopology.InstantonClosed.hasDerivAt_timePartial hp t y)
      2).unique (hw t)
  refine ⟨A * (|B| * max C D), fun t y => ⟨(key _ y).trans ?_, (key (.mk e.isFrame _
      (FarTopology.InstantonClosed.contMDiff_slice hd t)) y).trans ?_⟩⟩
  · gcongr
    exact (hC t).trans (le_max_left _ _)
  · rw [h1]
    gcongr
    exact (hD t).trans (le_max_right _ _)

namespace MonopoleFloer

section Gradient

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))

include hu hu0 hq hc

/-- The spinor part of the gradient of pairs, in the coordinates of the blow-up. -/
theorem gradient_blowDown_snd :
    (gradient he u q c.blowDown).2 = c.radius • spinorGradient he u q c := by
  rw [← pushTangent_blownGradient_of_isTame hu hu0 hq hc]
  funext y
  simp only [pushTangent, blownGradient, Pi.add_apply, Pi.smul_apply]
  module

/-- **The spinor part of the gradient is orthogonal to the constant gauge transformations.** -/
theorem integral_inner_spinorGradient :
    ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), spinorGradient he u q c y⟫
      ∂frameVolume e = 0 := by
  have hn := contMDiff_direction he u hu hu0
  by_cases hr : c.radius = 0
  · obtain ⟨a, r, φ⟩ := c
    obtain rfl : r = 0 := hr
    have h1 := integral_inner_reducibleDirac hu hu0 hq hc.1
      (contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hc.2) hc.2
    have h2 (y : Y) := inner_spinorSMul_I (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
      (reducibleDirac he u q a φ y) (φ y)
    rw [reducibleDirac_spinorSMul hu hu0 hq hc.1 hc.2] at h1
    simp only [h2, integral_neg] at h1
    rw [spinorGradient_reducible]
    simp only [real_inner_comm] at h1 ⊢
    exact self_eq_neg.1 h1.symm
  · have h1 := fieldInner_orbitDirection (he := he) hn (isSmoothField_blowDown hc)
      (isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) (isSmoothField_blowDown hc))
      (contMDiff_const (c := (1 : ℝ)))
    rw [orbitAdjoint_gradient hu hu0 hq (isSmoothField_blowDown hc)] at h1
    simp only [fieldInner, gradient_blowDown_snd hu hu0 hq hc] at h1
    have h2 (k : Fin 3) (y : Y) : frameDeriv e k (fun _ => (1 : ℝ)) y = 0 :=
      DFunLike.congr_fun mfderiv_const _
    simpa [orbitDirection, h2, BlownUp.blowDown, spinorSMul_smul, real_inner_smul_left,
      real_inner_smul_right, integral_const_mul, hr] using h1

/-- **The gradient is fixed by the gauge fixing**, also on the boundary of the blow-up. -/
theorem gaugeFixing_blownGradient :
    gaugeFixing he u c ((blownGradient he u q c).1, fun y => (blownGradient he u q c).2.2 y +
      (blownGradient he u q c).2.1 • c.spinor y) = 0 := by
  have h0 (y : Y) : ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), c.spinor y⟫ = 0 := by
    rw [real_inner_comm, FurtherProofs.MonopoleKnot.inner_spinorSMul_I]
  funext y
  have h1 := congrFun (orbitAdjoint_gradient hu hu0 hq (isSmoothField_blowDown hc)) y
  rw [orbitAdjoint, gradient_blowDown_snd hu hu0 hq hc] at h1
  simp only [BlownUp.blowDown, Pi.smul_apply, spinorSMul_smul, real_inner_smul_left,
    real_inner_smul_right] at h1
  simp only [gaugeFixing, blownGradient, inner_add_right, inner_sub_right, real_inner_smul_right,
    h0, mul_zero, add_zero, sub_zero, integral_inner_spinorGradient hu hu0 hq hc, BlownUp.blowDown]
  rw [← mul_assoc, ← sq] at h1
  exact h1

end Gradient

section Velocity

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
  (hc : ∀ t, IsConfiguration e (γ t))
  (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))

/-- The velocity is a smooth path of tangent vectors. -/
theorem isSmoothTangentPath_tangentTimeDeriv {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) :
    IsSmoothTangentPath (tangentTimeDeriv (coordinates γ)) := by
  have h := MonopoleFloer.isSmoothFamily_timeDeriv hγ.1 1
  rw [funext (timeDeriv_one _)] at h
  refine ⟨⟨h.1.congr fun p => ?_, h.2⟩, (contDiff_infty_iff_deriv.1 hγ.2).2⟩
  exact (deriv_pi fun k => ((contDiff_pi.1 (contDiff_of_isSmoothFamily hγ.1 p.2).1
    k).differentiable (by simp) p.1)).symm

omit [T2Space Y] in
/-- A path with velocity zero rests. -/
theorem eq_of_velocity_eq_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
    (h : velocity γ = 0) (t : ℝ) : γ t = γ 0 := by
  have h1 (t : ℝ) : tangentTimeDeriv (coordinates γ) t = 0 := by
    rw [← toTangent_of_isTangent he (hc t) (isTangent_tangentTimeDeriv he hγ hc t)]
    have h2 : (velocity γ t).2 = 0 := by rw [h]; rfl
    refine (congrArg (toTangent e (γ t)) h2).trans ?_
    exact Prod.ext rfl (Prod.ext (by simp [toTangent]) (funext fun y => by simp [toTangent]))
  have h2 (y : Y) := contDiff_of_isSmoothFamily hγ.1 y
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V} (hf : ContDiff ℝ ∞ f)
      (h : ∀ t, deriv f t = 0) : f t = f 0 :=
    is_const_of_deriv_eq_zero (hf.differentiable (by simp)) h t 0
  refine BlownUp.ext (funext fun y => funext fun k => key (contDiff_pi.1 (h2 y).1 k) fun t => ?_)
    (key hγ.2 fun t => ?_) (funext fun y => key (h2 y).2 fun t => ?_)
  · exact congrFun (congrFun (congrArg Prod.fst (h1 t)) y) k
  · exact congrArg (fun v => v.2.1) (h1 t)
  · exact congrFun (congrArg (fun v => v.2.2) (h1 t)) y

include hu hu0 hq hγ hc hf

/-- **The velocity of a flow line** of the blow-up solves the linearised equation with gauge
fixing. -/
theorem pathOperator_velocity : pathOperator he u q γ (fun _ => 0) (velocity γ) = 0 := by
  have hv := isSmoothTangentPath_tangentTimeDeriv hγ
  have ht := isTangent_tangentTimeDeriv he hγ hc
  have hw : IsSmoothFamily fun t => (velocity γ t).2 :=
    ⟨hv.1.1, hv.1.2.add ((hv.2.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩
  have h0 (t : ℝ) : toTangent e (γ t) (velocity γ t).2 = tangentTimeDeriv (coordinates γ) t :=
    toTangent_of_isTangent he (hc t) (ht t)
  funext t
  have h2 : (velocity γ t).2 = -((blownGradient he u q (γ t)).1, fun y =>
      (blownGradient he u q (γ t)).2.2 y + (blownGradient he u q (γ t)).2.1 • (γ t).spinor y) := by
    simp only [velocity, hf t]
    refine Prod.ext rfl (funext fun y => ?_)
    simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply]
    module
  rw [pathOperator_apply he hγ hc hw hf]
  simp only [h0, linearisedFlow_velocity hu hu0 hq hγ hf, h2, gaugeFixing_neg,
    gaugeFixing_blownGradient hu hu0 hq (hc t).1]
  rw [show (velocity γ t).1 = 0 from rfl, gaugeDirection_zero]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (add_zero _) (funext fun y => ?_))
  · simp [velocity]
  · simp

end Velocity

section Trajectories

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **The velocity of a trajectory is bounded.** -/
theorem exists_norm_velocity_le : ∃ C, ∀ t y, |(velocity γ t).1 y| + ‖(velocity γ t).2.1 y‖ +
    ‖(velocity γ t).2.2 y‖ ≤ C := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨hp, hr⟩ := isConvergingPath_blownUp (hT := hT) hu hu0 hq hγ hc.1 hc'.1 h₀ h₁
  obtain ⟨-, r', hr', -, A, hA⟩ := hr 1
  obtain ⟨C, hC⟩ := (isJetScale_freeOperator hu hu0 hn hT).exists_norm_deriv_le
    (isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hγ.1.1⟩) hp.isBddFieldPath
  let Φ : (ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) →L[ℝ] SpinorPair := extendedValue
  let Ψ : SpinorPair →L[ℝ] (ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) := extendedValue.symm
  set B := ‖Ψ‖ * C
  have hB (w : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) (h : ‖extendedValue w‖ ≤ C) : ‖w.2.1‖ ≤ B ∧ ‖w.2.2‖ ≤ B := by
    have h1 : ‖w‖ ≤ B := by
      have h2 := (Ψ.le_opNorm (extendedValue w)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
      rwa [show Ψ (extendedValue w) = w from extendedValue.symm_apply_apply w] at h2
    exact ⟨((norm_fst_le _).trans (norm_snd_le _)).trans h1,
      ((norm_snd_le _).trans (norm_snd_le _)).trans h1⟩
  refine ⟨B + (B + A * B), fun t y => ?_⟩
  set v := tangentTimeDeriv (coordinates γ) t
  have h2 := contDiff_of_isSmoothFamily hγ.1.1 y
  have h3 : HasDerivAt (fun s => (γ s).form y) (v.1 y) t := hasDerivAt_pi.2 fun k =>
    ((contDiff_pi.1 h2.1 k).differentiable (by simp) t).hasDerivAt
  have h4 := ((Φ.hasFDerivAt (x := (0, (γ t).form y, (γ t).spinor y))).comp_hasDerivAt t
    ((hasDerivAt_const t (0 : ℝ)).prodMk
      (h3.prodMk (h2.2.differentiable (by simp) t).hasDerivAt))).deriv
  obtain ⟨h5, h6⟩ := hC t y
  have h7 := hB (0, (γ t).form y, (γ t).spinor y) h5
  have h8 := hB (0, v.1 y, v.2.2 y) ((congrArg norm h4).symm.trans_le h6)
  have h9 : ‖v.2.1 • (γ t).spinor y‖ ≤ A * B := by
    rw [norm_smul]
    refine mul_le_mul ?_ h7.2 (norm_nonneg _) ((norm_nonneg _).trans (hA t))
    exact (congrArg norm (hr' t).deriv).trans_le (hA t)
  have h10 : |(velocity γ t).1 y| = 0 := abs_zero
  rw [h10, zero_add]
  exact add_le_add h8.1 ((norm_add_le _ _).trans (add_le_add h8.2 h9))

/-- **The velocity of a trajectory decays.** -/
theorem velocity_mem_weightedPaths : velocity γ ∈ weightedPaths Y := by
  have hv := isSmoothTangentPath_tangentTimeDeriv hγ.1
  obtain ⟨C, hC⟩ := exists_norm_velocity_le hu hu0 hq hγ hc hc' h₀ h₁
  refine mem_weightedPaths_of_pathOperator hu hu0 hq hγ hc hc' h₀ h₁ contMDiff_const
    ⟨hv.1.1, hv.1.2.add ((hv.2.contMDiff.comp contMDiff_fst).smul hγ.1.1.2)⟩
      (fun η hη => ⟨C, fun t y => (hC t y).trans (le_mul_of_one_le_right ?_ ?_)⟩)
        (pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1)
  · exact le_trans (by positivity) (hC t y)
  · exact Real.one_le_exp (by positivity)

end Trajectories

end MonopoleFloer
