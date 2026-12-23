/-
Trajectories in Coulomb gauge are lines over lines for the gradient.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.SpinorGrowth
import Canon.Lemmas.MonopoleFloer.Push.PairLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField

/-!
# Trajectories as lines with bounds

A trajectory on the blow-up is a line in Coulomb gauge, and it lies over a line for the gradient.
The spinor of the line below grows slowly.  So the line has bounds as soon as the function and the
form have.

## Main results

* `MonopoleFloer.IsTrajectoryOn.exists_isLineOver`: trajectories as lines.
* `MonopoleFloer.IsTrajectoryOn.exists_isFiniteLine`: the bounds.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The perturbation along a line for the gradient is smooth. -/
theorem IsSmoothLine.exists_isSmoothFamily {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {q : ℝ → Field Y → Field Y}
    {I : Set ℝ} {w : ℝ → FrameFields e.isFrame SpinorPair}
    (h : IsSmoothLine (fun t => pairField e.isFrame u (q t)) I w) :
    ∃ P : ℝ → Field Y, IsSmoothFamily P ∧ ∀ t ∈ I, P t = q t (extendedSection.symm ⇑(w t)).2 := by
  obtain ⟨W, hWs, hW⟩ := h.exists_value
  have h1 := (isSmoothFamily_extendedSection_iff (w := fun t => extendedSection.symm ⇑(W t))).1
    (by simpa only [LinearEquiv.apply_symm_apply] using hWs)
  have h2 := h.isSmoothFamily_symm
  have h3 := isSmoothFamily_gradient e.isFrame hn h2.2
  have h4 := isSmoothFamily_orbitDirection hn h2.2 h2.1
  refine ⟨fun t => (extendedSection.symm ⇑(W t)).2 -
    gradient e.isFrame u (fun _ => 0) (extendedSection.symm ⇑(w t)).2 -
      orbitDirection e.isFrame u (extendedSection.symm ⇑(w t)).2 (extendedSection.symm ⇑(w t)).1,
    ⟨(h1.2.1.sub h3.1).sub h4.1, (h1.2.2.sub h3.2).sub h4.2⟩, fun t ht => ?_⟩
  have h5 : (extendedSection.symm ⇑(W t)).2 = gradient e.isFrame u (q t)
      (extendedSection.symm ⇑(w t)).2 + orbitDirection e.isFrame u (extendedSection.symm ⇑(w t)).2
        (extendedSection.symm ⇑(w t)).1 := by
    rw [hW t ht, LinearEquiv.symm_apply_apply]
    rfl
  rw [gradient_eq_add] at h5
  simp only [h5]
  abel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : ℝ → Field Y → Field Y} (hq : ∀ t, IsTame e.isFrame u (q t)) {I : Set ℝ} {γ : ℝ → BlownUp Y}
  (hγ : IsTrajectoryOn e.isFrame u q I γ) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  (hm : ∀ t, ∫ y, θ t y ∂frameVolume e.toFun = 0)
  (h2 : ∀ t ∈ I, ∀ y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
    (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y)
include hu hu0 hq hγ hv hm h2

/-- A trajectory in Coulomb gauge is a line over a line for the gradient. -/
theorem IsTrajectoryOn.exists_isLineOver : ∃ w, IsLineOver u I q v w ∧
    IsSmoothLine (fun t => pairField e.isFrame u (q t)) I w ∧ ∀ t, ⇑(w t) =
      extendedSection (fun y => -deriv (fun s => θ s y) t, gaugeField e.isFrame u
        (fun y => Complex.exp (θ t y * Complex.I)) (γ t).blowDown) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hg (t : ℝ) : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice hv.contMDiff t) 1
  have hp (t : ℝ) : pairPoint e.toFun (extendedSection.symm ⇑(v t)).2 =
      (γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I) := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    exact pairPoint_toPair ((hγ.isConfiguration t).gauge hn (hg t) hu0)
  have hE : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
    rw [funext hv.coe_eq]
    exact isSmoothFamily_coulomb hu hu0 hγ.isSmoothTangentPath hv.contMDiff
  have hl : IsSmoothLine (fun t => coulombField e.isFrame u 1 (q t)) I v := ⟨hE, fun t y ht =>
    hv.hasDerivAt hu hu0 (hq t) hγ.isSmoothTangentPath hγ.isConfiguration
      (hγ.tangentTimeDeriv_eq t ht) (.inl rfl) hm (h2 t ht) y⟩
  obtain ⟨w, hw, hw'⟩ := hl.exists_isLineOver (fun t => by
    rw [hp]
    exact (hγ.isConfiguration t).2.1) hu hu0 hq
  refine ⟨w, hw, hw', fun t => ?_⟩
  rw [hw.coe_eq, belowTriple, hp, blowDown_gauge, hv.coe_eq, LinearEquiv.symm_apply_apply]

/-- **Trajectories in Coulomb gauge** are lines over lines with bounds, if the function and the form
have bounds. -/
theorem IsTrajectoryOn.exists_isFiniteLine (hI : I.OrdConnected) {A C : ℝ}
    (hA : ∀ s t, s ∈ I → t ∈ I → ∫ τ in s..t, fieldNorm e.toFun 0
      (gradient e.isFrame u (q τ) (γ τ).blowDown) ^ 2 ≤ A)
    {x : ℝ → FrameFields e.isFrame SpinorPair}
    (hx : ∀ t ∈ I, ⇑(x t) = extendedSection (fun y => -deriv (fun s => θ s y) t,
      (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0)))
    (hC : ∀ t ∈ I, ‖x t‖ ≤ fieldNorm e.toFun 0 ((γ t).form, 0) + C)
    (hC' : ∀ s ∈ I, ∀ t ∈ I, ‖x t‖ ≤ ‖x s‖ + C * (1 + |t - s|)) :
    ∃ w, IsLineOver u I q v w ∧ IsFiniteLine u q (A + C + 1) I w ∧
      ∀ t ∈ I, ‖w t‖ ≤ 2 * fieldNorm e.toFun 0 (γ t).blowDown + C := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨w, hw, hw', hwc⟩ := hγ.exists_isLineOver hu hu0 hq hv hm h2
  have hws (t : ℝ) : extendedSection.symm ⇑(w t) = (fun y => -deriv (fun s => θ s y) t,
      gaugeField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (γ t).blowDown) := by
    rw [hwc, LinearEquiv.symm_apply_apply]
  have hg (t : ℝ) : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice hv.contMDiff t) 1
  have hb (t : ℝ) : IsSmoothField (γ t).blowDown :=
    ⟨(hγ.isConfiguration t).1.1,
      ((γ t).radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hγ.isConfiguration t).1.2⟩
  have hG (t : ℝ) : fieldNorm e.toFun 0 (gradient e.isFrame u (q t)
      (extendedSection.symm ⇑(w t)).2) =
        fieldNorm e.toFun 0 (gradient e.isFrame u (q t) (γ t).blowDown) := by
    rw [hws, gradient_gaugeField (hq t) hu0 hn (hg t) (hb t), fieldNorm_zero_turnField hu0 (hg t)]
  let p (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, 0, (extendedSection.symm ⇑(w t)).2.2))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const,
      (isSmoothExtended_symm (w t).contMDiff).2.2⟩)
  have hsum {t : ℝ} (ht : t ∈ I) : ‖w t‖ ^ 2 = ‖x t‖ ^ 2 + ‖p t‖ ^ 2 := by
    have h3 : w t = x t + p t := FrameFields.ext' (by
      rw [FrameFields.coe_add, hx t ht, hwc]
      change _ = _ + extendedSection (0, 0, (extendedSection.symm ⇑(w t)).2.2)
      rw [← map_add, hws]
      refine congrArg extendedSection (Prod.ext (add_zero _).symm (Prod.ext ?_ (zero_add _).symm))
      exact (gaugeField_exp_fst (contMDiff_slice hv.contMDiff t) _).trans (add_zero _).symm)
    have h4 : ⟪x t, p t⟫ = 0 := by
      rw [inner_eq_integral_add (hx t ht)]
      have h5 : extendedSection.symm ⇑(p t) = (0, 0, (extendedSection.symm ⇑(w t)).2.2) :=
        LinearEquiv.symm_apply_apply _ _
      simp [h5, fieldInner]
    rw [h3, norm_add_sq_real, h4]
    ring
  have hpn (t : ℝ) : ‖p t‖ ≤ fieldNorm e.toFun 0 (γ t).blowDown := by
    refine norm_le_fieldNorm_of_le (x := (0, 0, (extendedSection.symm ⇑(w t)).2.2)) rfl (hb t)
      fun y => ?_
    have h3 := SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) ((hg t).2 y)
        ((γ t).blowDown.2 y)
    rw [hws]
    simp only [gaugeField, h3, Pi.zero_apply]
    nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg ((γ t).blowDown.1 y k)]
  have hgrow {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : ‖p t‖ ≤ ‖p s‖ + (A + |t - s|) := by
    have hst := hI.uIcc_subset hs ht
    obtain ⟨P, hP, hPq⟩ := hw'.exists_isSmoothFamily hn
    have hPI {τ : ℝ} (hτ : τ ∈ I) : gradient e.isFrame u (fun _ => P τ)
        (extendedSection.symm ⇑(w τ)).2 =
          gradient e.isFrame u (q τ) (extendedSection.symm ⇑(w τ)).2 := by
      rw [gradient_eq_add, gradient_eq_add e.isFrame u (q τ), hPq τ hτ]
    have h3 : IsSmoothLine (fun t => pairField e.isFrame u fun _ => P t) I w :=
      ⟨hw'.isSmoothFamily, fun τ y hτ => by
        have h3 := hw'.hasDerivAt τ y hτ
        simp only [pairField, hPI hτ] at h3 ⊢
        exact h3⟩
    have h4 := h3.norm_spinor_le hu hu0 (q := fun t _ => P t) (fun _ _ => hP) (p := p)
      (fun t => rfl) hst
    have hGc := continuous_fieldNorm_family e.isFrame
      (hw'.isSmoothFamily_symm.2.gradient hn (q := fun t _ => P t) fun _ _ => hP) 0
    set G := fun t => fieldNorm e.toFun 0
      (gradient e.isFrame u (fun _ => P t) (extendedSection.symm ⇑(w t)).2)
    have hGA {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : ∫ τ in s..t, G τ ^ 2 ≤ A := by
      refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans_le (hA s t hs ht)
      simp only [G, hPI (hI.uIcc_subset hs ht hτ), hG]
    refine h4.trans (add_le_add_right ?_ _)
    have h5 : ‖∫ τ in s..t, G τ‖ ≤ |(∫ τ in s..t, (G τ ^ 2 + 1))| := by
      refine intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun τ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [Real.norm_of_nonneg (show 0 ≤ G τ from Real.sqrt_nonneg _)]
      nlinarith [sq_nonneg (G τ - 1)]
    rw [intervalIntegral.integral_add ((hGc.fun_pow 2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      Real.norm_eq_abs] at h5
    refine h5.trans ((abs_add_le _ _).trans (add_le_add_left (abs_le'.2 ⟨hGA hs ht, ?_⟩) _))
    rw [← intervalIntegral.integral_symm]
    exact hGA ht hs
  refine ⟨w, hw, ⟨hw', fun t ht => ?_, fun s t hs ht => ?_, fun s t hs ht => ?_⟩, fun t ht => ?_⟩
  · have h3 := hasDerivAt_integral e.isFrame hv.contMDiff t
    simp only [hm] at h3
    simp [hws, integral_neg, h3.unique (hasDerivAt_const t (0 : ℝ))]
  · simp only [hG]
    have h3 := hC' s hs s hs
    simp only [sub_self, abs_zero, add_zero, mul_one] at h3
    linarith [hA s t hs ht]
  · have h3 := hC' s hs t ht
    have h4 := hgrow hs ht
    have h5 := hgrow hs hs
    have h6 := hC' s hs s hs
    simp only [sub_self, abs_zero, add_zero, mul_one] at h5 h6
    set a := C * (1 + |t - s|)
    set b := A + |t - s|
    have ha : 0 ≤ a := mul_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := add_nonneg (by linarith) (abs_nonneg _)
    have h7 : ‖w t‖ ≤ ‖w s‖ + (a + b) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      have h8 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h9 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h10 := hsum hs
      have h11 : ‖x s‖ ≤ ‖w s‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
      have h12 : ‖p s‖ ≤ ‖w s‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
      rw [hsum ht]
      nlinarith [mul_le_mul_of_nonneg_left h11 ha, mul_le_mul_of_nonneg_left h12 hb,
        mul_nonneg ha hb]
    refine h7.trans (add_le_add_right ?_ _)
    nlinarith [abs_nonneg (t - s)]
  · have h3 := hC t ht
    have h4 := hpn t
    have h5 := fieldNorm_fst_le (k := 0) e.isFrame (hb t)
    change fieldNorm e.toFun 0 ((γ t).form, 0) ≤ _ at h5
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg (x t), norm_nonneg (p t)])).1 ?_
    rw [hsum ht]
    nlinarith [norm_nonneg (x t), norm_nonneg (p t)]

end MonopoleFloer
