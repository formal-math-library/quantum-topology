/-
Decaying solutions of the adjoint equation along a trajectory which are orthogonal to the gradients.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CylinderLimit
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Annihilators of the parametrised equation

A decaying 1-form `w` along a trajectory `A` which solves the adjoint of the linearised equation
has a constant, hence vanishing, pairing with the velocity.  If it is orthogonal in space and time
to the gradients of all cylinder functions of a perturbation space, it is so to the derivatives of
all functions of based transports.  If moreover it lies in the span of the velocity and the gauge
orbit at each time and is in the Coulomb gauge, it vanishes.

## Main results

* `FarTopology.InstantonClosed.integral_loopVariation_eq_zero`: orthogonality passes to loops.
* `FarTopology.InstantonClosed.l2Inner_velocity_eq_zero`: the pairing with the velocity.
* `FarTopology.InstantonClosed.eq_zero_of_velocity_smul_add_covDeriv`: the annihilator vanishes.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The slice of a smooth path of forms is continuous. -/
theorem continuous_slice_path {w : ℝ → Form M} (hw : IsSmoothPath w) (t : ℝ) (a : Fin 3) :
    Continuous (w t a) :=
  (contMDiff_slice (hw a) t).continuous

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The zero function has zero derivative along the frame. -/
theorem deriv_zero_fun (a : Fin 3) (x : M) : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := by
  rw [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
  rfl

omit [T2Space M] in
/-- The pairing of one gradient along a path of connections with a bounded path of forms is
continuous in time. -/
theorem continuous_l2Inner_grad_path (P : PerturbationFamily e) (i : ℕ) {A w : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (hw : IsSmoothPath w) {C : ℝ}
    (hC : ∀ t a x, ‖w t a x‖ ≤ C) : Continuous fun t => l2Inner e (P.grad i (A t)) (w t) := by
  have hsum : Summable fun j => P.weight j * |(Pi.single i (1 : ℝ) : ℕ → ℝ) j| :=
    summable_of_ne_finset_zero (s := {i}) fun j hj => by
      rw [Pi.single_eq_of_ne (by simpa using hj), abs_zero, mul_zero]
  set π : P.Element := ⟨Pi.single i 1, hsum⟩
  have hgrad : ∀ B, P.gradient π B = P.grad i B := fun B => funext fun a => funext fun x => by
    show ∑' j, (Pi.single i (1 : ℝ) : ℕ → ℝ) j • P.grad j B a x = _
    rw [tsum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zero_smul], Pi.single_eq_same,
      one_smul]
  have hcont : ∀ t a, Continuous (P.grad i (A t) a) := fun t a =>
    (((P.isGradient i (A t) (hA' t)).1) a).1.continuous
  obtain ⟨K, hK0, hK⟩ := P.exists_norm_grad_le
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine continuous_of_dominated (bound := fun _ => ∑ _a : Fin 3, K * P.weight i * C)
    (fun t => (continuous_finsetSum _ fun a _ =>
      (hcont t a).inner (continuous_slice_path hw t a)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_inner_le_norm _ _).trans (mul_le_mul (hK i _ (hA' t) a x) (hC t a x) (norm_nonneg _)
        (mul_nonneg hK0 (P.weight_pos i).le))))
    (integrable_const _) (ae_of_all _ fun x => continuous_finsetSum _ fun a _ => ?_)
  refine Continuous.inner ?_ (contDiff_time (hw a) x).continuous
  simp only [← hgrad]
  exact continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_gradient_path hA hA' t a x).continuousAt

/-- **Orthogonality in space and time to the gradients passes to all functions of based
transports.** -/
theorem integral_loopVariation_eq_zero (P : PerturbationSpace e) {A w : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (hw : IsSmoothPath w)
    (hw' : ∀ t, IsConnection (w t)) {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t a x, ‖w t a x‖ ≤ C * Real.exp (-δ * |t|))
    (h0 : ∀ i, ∫ t, l2Inner e (P.grad i (A t)) (w t) = 0) {l : ℕ} {x₀ : M}
    {c : Fin l → ℝ → M} (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (g : ℍ[ℝ]) (q : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * q j * star g) = h q) :
    ∫ t, loopVariation e h c (A t) (w t) = 0 := by
  have hexp : Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 hδ) 0).congr_fun
        (fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Iic 0) :=
      (integrableOn_exp_mul_Iic hδ 0).congr_fun
        (fun t ht => by simp only [abs_of_nonpos (mem_Iic.1 ht), neg_mul_neg]) measurableSet_Iic
    simpa using h2.union h1
  have hC : ∀ t a x, ‖w t a x‖ ≤ C := fun t a x => by
    have h1 := hbound t a x
    have hC0 : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
    refine h1.trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 ?_))
    rw [neg_mul, neg_nonpos]
    positivity
  obtain ⟨i, hi, K, hK⟩ := exists_seq_tendsto_l2Inner_grad e P hc hh hinv
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun k t => l2Inner e (P.grad (i k) (A t)) (w t))
    (fun t => K * (C * Real.exp (-δ * |t|)))
    (fun k => (continuous_l2Inner_grad_path P.toPerturbationFamily (i k) hA hA' hw
      hC).aestronglyMeasurable)
    ((hexp.const_mul C).const_mul K)
    (fun k => ae_of_all _ fun t => hK k _ _ _ (hA' t) (hw' t) (hbound t))
    (ae_of_all _ fun t => hi _ _ (hA' t) (hw' t))) ?_
  simp only [h0]
  exact tendsto_const_nhds

variable {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A w : ℝ → Form M}

/-- **A decaying solution of the adjoint equation is orthogonal to the velocity.** -/
theorem l2Inner_velocity_eq_zero (h : IsFlowLine P π α β A) (hw : IsSmoothPath w)
    (hw' : ∀ t, IsConnection (w t))
    (hadj : ∀ t, formVelocity w t =
      -(starCovCurl e (A t) (w t) + P.gradientDeriv π (A t) (w t)))
    {C δ : ℝ} (hδ : 0 < δ) (hbound : ∀ t a x, ‖w t a x‖ ≤ C * Real.exp (-δ * |t|)) (t : ℝ) :
    l2Inner e (formVelocity A t) (w t) = 0 := by
  have hA := isSmoothPath_of_isFlowLine h
  have hv := isSmoothPath_formVelocity hA
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hd : ∀ s, HasDerivAt (fun r => l2Inner e (formVelocity A r) (w r)) 0 s := fun s => by
    refine (hasDerivAt_l2Inner e hv hw s).congr_deriv ?_
    have hvs := isConnection_formVelocity hA h.1 s
    have hgv := isConnection_gradientDeriv P π (h.1 s) hvs
    have hgw := isConnection_gradientDeriv P π (h.1 s) (hw' s)
    have hvv : formVelocity (formVelocity A) s = starCovCurl e (A s) (formVelocity A s) +
        P.gradientDeriv π (A s) (formVelocity A s) := funext fun a => funext fun x => by
      show deriv (fun r => formVelocity A r a x) s = _
      rw [funext fun r => congrFun (congrFun (formVelocity_of_isFlowLine h r) a) x]
      exact (hasDerivAt_vectorField_path (π := π) hA h.1 s a x).deriv
    have hcv : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (starCovCurl e (A s) b a) :=
      fun {b} hb => by
        have := (isSmoothPair_extendedHessian (e := e) (h.1 s)
          (u := ((0 : M → ℍ[ℝ]), b)) ⟨contMDiff_const, fun _ => by simp, hb⟩).2.2
        intro a
        simpa [extendedHessian, covDeriv, deriv_zero_fun, Ring.lie_def] using (this a).1.continuous
    have hsplit : ∀ {f g b : Form M}, (∀ a, Continuous (f a)) → (∀ a, Continuous (g a)) →
        (∀ a, Continuous (b a)) → l2Inner e (f + g) b = l2Inner e f b + l2Inner e g b :=
      fun {f g b} hf hg hb => by
        rw [l2Inner, l2Inner, l2Inner, ← integral_add (integrable_inner_forms e hf hb)
          (integrable_inner_forms e hg hb)]
        simp [inner_add_left, Finset.sum_add_distrib]
    have hflip : ∀ f g : Form M, l2Inner e f g = l2Inner e g f := fun f g => by
      simp only [l2Inner, real_inner_comm]
    have hneg : ∀ f g : Form M, l2Inner e f (-g) = -l2Inner e f g := fun f g => by
      simp [l2Inner, integral_neg]
    have hc : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) := fun hb a =>
      (hb a).1.continuous
    rw [hvv, hadj, hneg, hflip _ (_ + _), hsplit (hcv hvs) (hc hgv) (hc (hw' s)),
      hsplit (hcv (hw' s)) (hc hgw) (hc hvs), l2Inner_gradientDeriv_comm P π (h.1 s) hvs (hw' s),
      l2Inner_starCovCurl_comm e (h.1 s) hvs (hw' s), hflip (formVelocity A s)]
    ring
  have hconst : ∀ s, l2Inner e (formVelocity A s) (w s) = l2Inner e (formVelocity A t) (w t) :=
    fun s => is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) s t
  obtain ⟨-, -, -, η, hη, hexp⟩ := velocity_mem_sections h
  obtain ⟨D, hD⟩ := hexp 0 []
  have hv0 : ∀ s a x, ‖formVelocity A s a x‖ ≤ max D 0 := fun s a x => by
    refine ((hD s trivial x).2 a).trans ((mul_le_mul_of_nonneg_right (le_max_left D 0)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (le_max_right _ _)
        (Real.exp_le_one_iff.2 ?_)))
    rw [neg_mul, neg_nonpos]
    positivity
  have hlim : Tendsto (fun s => l2Inner e (formVelocity A s) (w s)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun s => abs_l2Inner_le (le_max_right D 0) (hv0 s) (hbound s)) ?_
    have h1 : Tendsto (fun s : ℝ => Real.exp (-δ * |s|)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (by linarith))
    simpa using ((h1.const_mul C).const_mul (3 * max D 0)).mul_const
      ((Manifold.frameVolume e.toFun).real univ)
  exact tendsto_nhds_unique ((tendsto_congr hconst).2 tendsto_const_nhds) hlim

/-- **The annihilator vanishes.**  A decaying solution of the adjoint equation in the Coulomb gauge
which lies at each time in the span of the velocity and the gauge orbit is zero. -/
theorem eq_zero_of_velocity_smul_add_covDeriv (h : IsFlowLine P π α β A) (hw : IsSmoothPath w)
    (hw' : ∀ t, IsConnection (w t))
    (hadj : ∀ t, formVelocity w t =
      -(starCovCurl e (A t) (w t) + P.gradientDeriv π (A t) (w t)))
    {C δ : ℝ} (hδ : 0 < δ) (hbound : ∀ t a x, ‖w t a x‖ ≤ C * Real.exp (-δ * |t|))
    (hcoulomb : ∀ t, covAdjoint e (A t) (w t) = 0)
    (hspan : ∀ t, ∃ (r : ℝ) (ξ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧
      (∀ x, (ξ x).re = 0) ∧ w t = r • formVelocity A t + covDeriv e (A t) ξ) (t : ℝ) :
    w t = 0 := by
  obtain ⟨r, ξ, hξ, hξre, hwt⟩ := hspan t
  have hA := isSmoothPath_of_isFlowLine h
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hwc : ∀ a, Continuous (w t a) := fun a => (hw' t a).1.continuous
  have hvc : ∀ a, Continuous (formVelocity A t a) := fun a =>
    (isConnection_formVelocity hA h.1 t a).1.continuous
  have hξw : l2Inner e (covDeriv e (A t) ξ) (w t) = 0 := by
    have hpair := integral_inner_extendedHessian e (A t) (h.1 t) (ξ, 0) (0, w t) hξ
      (fun _ => contMDiff_const) contMDiff_const fun a => (hw' t a).1
    simpa [pairInner, extendedHessian, hcoulomb t, l2Inner, starCovCurl, deriv_zero_fun,
      Ring.lie_def] using hpair
  have hzero : l2Inner e (w t) (w t) = 0 := by
    have hsmul : l2Inner e (r • formVelocity A t) (w t) = 0 := by
      rw [show l2Inner e (r • formVelocity A t) (w t) =
        r * l2Inner e (formVelocity A t) (w t) by
          simp [l2Inner, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul],
        l2Inner_velocity_eq_zero h hw hw' hadj hδ hbound t, mul_zero]
    have hξc : ∀ a, Continuous (covDeriv e (A t) ξ a) := fun a => by
      have : covDeriv e (A t) ξ a = w t a - r • formVelocity A t a := by
        rw [hwt]; simp
      rw [this]
      exact (hwc a).sub ((hvc a).const_smul r)
    conv_lhs => arg 2; rw [hwt]
    rw [show l2Inner e (r • formVelocity A t + covDeriv e (A t) ξ) (w t) =
      l2Inner e (r • formVelocity A t) (w t) + l2Inner e (covDeriv e (A t) ξ) (w t) by
        rw [l2Inner, l2Inner, l2Inner, ← integral_add
          (integrable_inner_forms (f := r • formVelocity A t) e
            (fun a => (hvc a).const_smul r) hwc) (integrable_inner_forms e hξc hwc)]
        simp [inner_add_left, Finset.sum_add_distrib], hsmul, hξw, add_zero]
  have hc : Continuous fun x => ∑ a, ⟪w t a x, w t a x⟫ :=
    continuous_finsetSum _ fun a _ => (hwc a).inner (hwc a)
  have hz := (hc.ae_eq_iff_eq (Manifold.frameVolume e.toFun) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
      (integrable_inner_forms e hwc hwc)).1 hzero)
  funext a x
  exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun a _ => real_inner_self_nonneg).1 (congrFun hz x) a (Finset.mem_univ a))

end FarTopology.InstantonClosed
