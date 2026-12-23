/-
Limits of second derivatives of dense cylinder functions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CylinderLimit
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay

/-!
# Second variations over thin tubes

The second derivative of a cylinder function along a line of connections is an integral over the
disc.  Its integrand has a term with the second differential of the function on the variations of
the transports and one with the first differential on their accelerations, which are bounded by
the square of the direction.  Along a tube sequence for a function whose differential vanishes at
the transports round the given loops only the first term is left in the limit.  Polarisation
gives the limit of the derivative of the gradient paired with a second form.

## Main results

* `FarTopology.InstantonClosed.norm_transportVelocity_sub_le`: the bound of the acceleration.
* `FarTopology.InstantonClosed.IsTubeSequence.tendsto_gradSecond`: the limit on the diagonal.
* `FarTopology.InstantonClosed.IsTubeSequence.tendsto_l2Inner_deriv_grad`: the polarised limit.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed Metric

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- The value on a velocity is affine along a line of connections. -/
theorem alongCurve_add_smul (A u : Form M) (s : ℝ) (c : ℝ → M) (τ : ℝ) :
    alongCurve e (A + s • u) c τ = alongCurve e A c τ + s • alongCurve e u c τ := by
  simp only [alongCurve, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum, smul_comm s]

/-- **The velocity of a transport along a line of connections is Lipschitz**, with the square of
the direction. -/
theorem norm_transportVelocity_sub_le {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    {A u : Form M} (hA : IsConnection A) (hu : IsConnection u) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hu' : ∀ τ ∈ Icc 0 L, ‖alongCurve e u γ τ‖ ≤ R) (s r : ℝ) :
    ‖curveTransport e (A + s • u) γ L * curveVariation e (A + s • u) u γ L -
        curveTransport e (A + r • u) γ L * curveVariation e (A + r • u) u γ L‖ ≤
      3 * (L * R) ^ 2 * |s - r| := by
  have hAs : ∀ s : ℝ, IsConnection (A + s • u) := fun s => hA.add (hu.smul s)
  have hT1 : ∀ s τ, ‖curveTransport e (A + s • u) γ τ‖ = 1 := fun s τ =>
    norm_curveTransport e hγ (hAs s) τ
  have hTd : ∀ τ ∈ Icc 0 L, ‖curveTransport e (A + s • u) γ τ - curveTransport e (A + r • u) γ τ‖ ≤
      L * R * |s - r| := fun τ hτ => by
    refine (norm_curveTransport_sub_le e hγ hγ (hAs r) (hAs s) hτ.1).trans ?_
    have hle : ∀ σ ∈ Icc 0 τ, ‖alongCurve e (A + s • u) γ σ - alongCurve e (A + r • u) γ σ‖ ≤
        |s - r| * R := fun σ hσ => by
      rw [alongCurve_add_smul, alongCurve_add_smul, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hu' σ ⟨hσ.1, hσ.2.trans hτ.2⟩) (abs_nonneg _)
    refine (intervalIntegral.integral_mono_on hτ.1
      (((contDiff_alongCurve e hγ (hAs s)).continuous.sub
        (contDiff_alongCurve e hγ (hAs r)).continuous).norm.intervalIntegrable _ _)
      intervalIntegrable_const hle).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm |s - r| R, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ.2 hR) (abs_nonneg _)
  have hint : ∀ s, ‖curveVariation e (A + s • u) u γ L‖ ≤ L * R := fun s => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) fun σ hσ => ?_).trans
      (le_of_eq ?_)
    · rw [uIoc_of_le hL] at hσ
      rw [norm_mul, norm_mul, norm_star, norm_curveTransport e hγ (hAs s) σ, one_mul, mul_one]
      exact hu' σ ⟨hσ.1.le, hσ.2⟩
    · rw [sub_zero, abs_of_nonneg hL, mul_comm]
  have hI : ‖curveVariation e (A + s • u) u γ L - curveVariation e (A + r • u) u γ L‖ ≤
      L * (2 * (L * R * |s - r|) * R) := by
    simp only [curveVariation]
    rw [← intervalIntegral.integral_sub
      ((continuous_variationIntegrand e hγ (hAs s) hu).intervalIntegrable _ _)
      ((continuous_variationIntegrand e hγ (hAs r) hu).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * (L * R * |s - r|) * R) fun σ hσ => ?_).trans
        (le_of_eq (by rw [sub_zero, abs_of_nonneg hL]; ring))
    rw [uIoc_of_le hL] at hσ
    have hσ' : σ ∈ Icc 0 L := ⟨hσ.1.le, hσ.2⟩
    rw [show star (curveTransport e (A + s • u) γ σ) * alongCurve e u γ σ *
          curveTransport e (A + s • u) γ σ -
        star (curveTransport e (A + r • u) γ σ) * alongCurve e u γ σ *
          curveTransport e (A + r • u) γ σ =
      star (curveTransport e (A + s • u) γ σ - curveTransport e (A + r • u) γ σ) *
          alongCurve e u γ σ * curveTransport e (A + s • u) γ σ +
        star (curveTransport e (A + r • u) γ σ) * alongCurve e u γ σ *
          (curveTransport e (A + s • u) γ σ - curveTransport e (A + r • u) γ σ) by
        rw [star_sub]
        simp only [mul_sub, sub_mul]
        abel]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_star, hT1, one_mul, mul_one]
    have h1 := mul_le_mul (hTd σ hσ') (hu' σ hσ') (norm_nonneg _) (by positivity)
    linarith [mul_comm ‖alongCurve e u γ σ‖
      ‖curveTransport e (A + s • u) γ σ - curveTransport e (A + r • u) γ σ‖]
  rw [show curveTransport e (A + s • u) γ L * curveVariation e (A + s • u) u γ L -
      curveTransport e (A + r • u) γ L * curveVariation e (A + r • u) u γ L =
      (curveTransport e (A + s • u) γ L - curveTransport e (A + r • u) γ L) *
          curveVariation e (A + s • u) u γ L +
        curveTransport e (A + r • u) γ L *
          (curveVariation e (A + s • u) u γ L - curveVariation e (A + r • u) u γ L) by
    simp only [mul_sub, sub_mul]
    abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hT1, one_mul]
  have h1 := mul_le_mul (hTd L ⟨hL, le_rfl⟩) (hint s) (norm_nonneg _) (by positivity)
  linarith [show L * R * |s - r| * (L * R) + L * (2 * (L * R * |s - r|) * R) =
    3 * (L * R) ^ 2 * |s - r| by ring]

/-- The integrand of the second derivative of a cylinder function along a line. -/
def discSecondVariation (A u : Form M) (D : CylinderData M) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fderiv ℝ D.h) (discData e A u D.q y).1 (discData e A u D.q y).2
      (discData e A u D.q y).2 +
    fderiv ℝ D.h (discData e A u D.q y).1
      (deriv (fun s : ℝ => (discData e (A + s • u) u D.q y).2) 0)

/-- The first differentials of the transports along a line of connections. -/
theorem hasDerivAt_loopHolonomy_line (D : CylinderData M) {A u : Form M} (hA : IsConnection A)
    (hu : IsConnection u) (y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => loopHolonomy e 0 (fun k p => D.q k p.1 p.2) (A + r • u) y)
      (discData e (A + s • u) u D.q y).2 s := by
  have h := (loopHolonomy_eq e D (hA.add (hu.smul s)) hu y).2
  refine ((h.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm).congr_of_eventuallyEq
    (Eventually.of_forall fun r => ?_)).congr_deriv (one_smul _ _)
  simp [sub_smul, add_assoc]

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The second derivative of a cylinder function along a line of connections.** -/
theorem iteratedDeriv_two_eval (D : CylinderData M) {A u : Form M} (hA : IsConnection A)
    (hu : IsConnection u) :
    iteratedDeriv 2 (fun s : ℝ => D.eval e (A + s • u)) 0 =
        ∫ y, discSecondVariation e A u D y * D.μ y ∧
      Continuous (discSecondVariation e A u D) := by
  set q : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k p => D.q k p.1 p.2
  set H : ℝ × EuclideanSpace ℝ (Fin 2) → (Fin D.l → ℍ[ℝ]) :=
    fun p => loopHolonomy e 0 q (A + p.1 • u) p.2
  have hH : ContDiff ℝ ∞ H := contDiff_loopHolonomy_line e 0 D.contMDiff_q hA hu
  set G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p => D.h (H p)
  have hG : ContDiff ℝ ∞ G := D.contDiff_h.comp hH
  have hd : ∀ y s, HasDerivAt (fun r : ℝ => H (r, y)) (discData e (A + s • u) u D.q y).2 s :=
    fun y s => hasDerivAt_loopHolonomy_line e D hA hu y s
  have hpt : ∀ y, iteratedDeriv 2 (fun r : ℝ => G (r, y)) 0 = discSecondVariation e A u D y :=
    fun y => by
    have h1 : deriv (fun r : ℝ => G (r, y)) = fun r : ℝ =>
        fderiv ℝ D.h (H (r, y)) (discData e (A + r • u) u D.q y).2 := funext fun r =>
      ((D.contDiff_h.differentiable (by simp) (H (r, y))).hasFDerivAt.comp_hasDerivAt r
        (hd y r)).deriv
    have hline : ContDiff ℝ ∞ fun r : ℝ => (discData e (A + r • u) u D.q y).2 := by
      have h2 := (contDiff_infty_iff_deriv.1 (hH.comp (f := fun r : ℝ => (r, y))
        (contDiff_id.prodMk contDiff_const))).2
      rwa [show deriv (H ∘ fun r : ℝ => (r, y)) = fun r : ℝ =>
        (discData e (A + r • u) u D.q y).2 from funext fun r => (hd y r).deriv] at h2
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    have hout := ((D.contDiff_h.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable
      (by simp) (H (0, y))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd y 0)
    have hin : HasDerivAt (fun r : ℝ => (discData e (A + r • u) u D.q y).2)
        (deriv (fun r : ℝ => (discData e (A + r • u) u D.q y).2) 0) 0 :=
      ((hline.differentiable (by simp)) 0).hasDerivAt
    refine (hout.clm_apply hin).deriv.trans ?_
    simp only [discSecondVariation, Function.comp_def, H, zero_smul, add_zero, q,
      (loopHolonomy_eq e D hA hu y).1]
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hμ⟩ := D.support_μ
    set F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p => G p * D.μ p.2
    have hF : ContDiff ℝ ∞ F := hG.mul (D.contDiff_μ.comp contDiff_snd)
    have hF0 : ∀ s, ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, F (s, y) = 0 :=
      fun s y hy => by
      rw [mem_closedBall_zero_iff, not_le] at hy
      simp [F, hμ y (by linarith)]
    rw [show (fun s : ℝ => D.eval e (A + s • u)) = fun s : ℝ => ∫ y, F (s, y) from
      funext fun s => D.eval_eq_loopHolonomy e 0 (hA.add (hu.smul s)),
      PlaneIntegral.iteratedDeriv_integral volume hF (isCompact_closedBall 0 1) hF0 2 0]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 : ContDiff ℝ ∞ fun r : ℝ => G (r, y) :=
      hG.comp (contDiff_id.prodMk contDiff_const)
    simp only [F]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h3 : deriv (fun r : ℝ => G (r, y) * D.μ y) =
        fun r : ℝ => deriv (fun r : ℝ => G (r, y)) r * D.μ y := funext fun r =>
      deriv_mul_const (h2.differentiable (by simp) r) _
    rw [h3, deriv_mul_const ((contDiff_infty_iff_deriv.1 h2).2.differentiable (by simp) 0),
      ← hpt y, iteratedDeriv_succ, iteratedDeriv_one]
  · have h2 := (LineJets.contDiff_deriv_slice
      (LineJets.contDiff_deriv_slice hG)).continuous.comp
        (f := fun y : EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), y)) (by fun_prop)
    refine h2.congr fun y => ?_
    rw [← hpt y, iteratedDeriv_succ, iteratedDeriv_one]
    rfl

variable [CompactSpace M] [T2Space M]

/-- The derivative of one gradient along a direction, paired with it, is the second derivative of
the cylinder function along the line. -/
theorem l2Inner_deriv_grad_self (P : PerturbationFamily e) (i : ℕ) {A u : Form M}
    (hA : IsConnection A) (hu : IsConnection u) :
    l2Inner e (fun a x => deriv (fun r : ℝ => P.grad i (A + r • u) a x) 0) u =
      iteratedDeriv 2 (fun s : ℝ => (P.data i).eval e (A + s • u)) 0 := by
  have hw : IsSmoothPath fun _ : ℝ => u := fun a => (hu a).1.comp contMDiff_snd
  have h := hasDerivAt_l2Inner e (u := fun (s : ℝ) => P.grad i (A + s • u))
    (fun a => isSmoothFamily_grad_line P i hA hu a) hw 0
  have hzero : formVelocity (fun _ : ℝ => u) 0 = 0 :=
    funext fun a => funext fun x => deriv_const (0 : ℝ) (u a x)
  simp only [hzero, l2Inner, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero,
    integral_zero, add_zero] at h
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ => (P.data i).eval e (A + s • u)) =
      fun s : ℝ => l2Inner e (P.grad i (A + s • u)) u from funext fun s => ?_]
  · exact h.deriv.symm
  · have h1 := (P.isGradient i _ (hA.add (hu.smul s))).2 u hu fun a => .of_compactSpace _
    refine ((h1.scomp_of_eq s ((hasDerivAt_id s).sub_const s)
      (sub_self s).symm).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)).deriv.trans (one_smul _ _)
    simp [sub_smul, add_assoc]

/-- Functions with near first and second differentials have near second variations. -/
theorem abs_secondVariation_sub_le {l' : ℕ} (hl : l' = l) {h : (Fin l → ℍ[ℝ]) → ℝ}
    {h' : (Fin l' → ℍ[ℝ]) → ℝ} (w v : Fin l' → ℍ[ℝ]) {ε : ℝ}
    (hε : ‖iteratedFDeriv ℝ 2 h (fun j => w (Fin.cast hl.symm j)) -
      iteratedFDeriv ℝ 2 (fun u : Fin l → ℍ[ℝ] => h' fun j => u (Fin.cast hl j))
        (fun j => w (Fin.cast hl.symm j))‖ ≤ ε) :
    |fderiv ℝ (fderiv ℝ h') w v v - fderiv ℝ (fderiv ℝ h) (fun j => w (Fin.cast hl.symm j))
        (fun j => v (Fin.cast hl.symm j)) (fun j => v (Fin.cast hl.symm j))| ≤ ε * ‖v‖ ^ 2 := by
  subst hl
  simp only [Fin.cast_eq_self] at hε ⊢
  have h1 := (iteratedFDeriv ℝ 2 h w - iteratedFDeriv ℝ 2 h' w).le_opNorm fun _ => v
  simp only [_root_.sub_apply, iteratedFDeriv_two_apply, Fin.prod_univ_two, Real.norm_eq_abs] at h1
  rw [abs_sub_comm]
  refine h1.trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right hε (mul_nonneg (norm_nonneg _) (norm_nonneg _))

variable {P : PerturbationSpace e} {c : Fin l → ℝ → M} {h : (Fin l → ℍ[ℝ]) → ℝ} {i : ℕ → ℕ}
  {hl : ∀ k, (P.data (i k)).l = l} {ε : ℕ → ℝ} {C : ℝ}

/-- **The second derivatives along a tube sequence**: where the differential of `h` vanishes they
tend to its second differential on the variations. -/
theorem IsTubeSequence.tendsto_gradSecond (hh : ContDiff ℝ ∞ h)
    (hi : IsTubeSequence e P c h i hl ε C) {A u : Form M} (hA : IsConnection A)
    (hu : IsConnection u) (h0 : fderiv ℝ h (fun j => curveTransport e A (c j) 1) = 0) :
    Tendsto (fun k => l2Inner e
      (fun a x => deriv (fun r : ℝ => P.grad (i k) (A + r • u) a x) 0) u) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ h) (fun j => curveTransport e A (c j) 1)
        (fun j => -(curveTransport e A (c j) 1 * curveVariation e A u (c j) 1))
        (fun j => -(curveTransport e A (c j) 1 * curveVariation e A u (c j) 1)))) := by
  obtain ⟨hε, hεlim, hC, hnear, hμk, halong, hulim⟩ := hi
  set F : ℕ → CylinderData M := fun k => P.data (i k)
  set B : ℝ := 2 * Real.pi * C
  have hB : 0 ≤ B := mul_nonneg Real.two_pi_pos.le hC
  have hd1 : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  obtain ⟨H₁, hH₁⟩ := (isCompact_closedBall (0 : Fin l → ℍ[ℝ]) 2).exists_bound_of_continuousOn
    (hh.continuous_fderiv (by simp)).continuousOn
  obtain ⟨H₂, hH₂⟩ := (isCompact_closedBall (0 : Fin l → ℍ[ℝ]) 2).exists_bound_of_continuousOn
    (hd1.continuous_fderiv (by simp)).continuousOn
  set K : ℝ := (|H₂| + 1) * B ^ 2 + (|H₁| + 1) * (3 * B ^ 2)
  have hK : 0 ≤ K := by positivity
  set u' : ℕ → Form M → Form M → EuclideanSpace ℝ (Fin 2) →
      (Fin l → ℍ[ℝ]) × (Fin l → ℍ[ℝ]) := fun k A u y =>
    discData e A u (fun j => (F k).q (Fin.cast (hl k).symm j)) y
  have hkey : ∀ k A u R, IsConnection A → IsConnection u → (∀ a x, ‖u a x‖ ≤ R) → 0 ≤ R →
      ∀ y, ‖y‖ ≤ 1 →
      |discSecondVariation e A u (F k) y -
          fderiv ℝ (fderiv ℝ h) (u' k A u y).1 (u' k A u y).2 (u' k A u y).2| ≤
        ε k * (B * R) ^ 2 + (‖fderiv ℝ h (u' k A u y).1‖ + ε k) * (3 * (B * R) ^ 2) ∧
      ‖(u' k A u y).1‖ ≤ 1 ∧ ‖(u' k A u y).2‖ ≤ B * R := by
    intro k A u R hA hu hR hR0 y hy
    have hj : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun r => (F k).q j r y :=
      fun j => contMDiff_line (F k) j y
    have hw : ‖(u' k A u y).1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
      (norm_curveTransport e (hj _) hA _).le
    have hv : ∀ j : Fin (F k).l, ‖(discData e A u (F k).q y).2 j‖ ≤ B * R := fun j => by
      simp only [discData, norm_neg, norm_mul, norm_curveTransport e (hj j) hA, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * R) fun σ hσ => ?_).trans
        (le_of_eq (by rw [sub_zero, abs_of_nonneg Real.two_pi_pos.le]; ring))
      rw [uIoc_of_le Real.two_pi_pos.le] at hσ
      simp only [norm_mul, norm_star, norm_curveTransport e (hj j) hA, one_mul, mul_one]
      simpa using halong k u R hR (Fin.cast (hl k) j) y hy σ ⟨hσ.1.le, hσ.2⟩
    have hacc : ‖deriv (fun s : ℝ => (discData e (A + s • u) u (F k).q y).2) 0‖ ≤
        3 * (B * R) ^ 2 := by
      refine norm_deriv_le_of_lip' (by positivity) (Eventually.of_forall fun s => ?_)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have h1 := norm_transportVelocity_sub_le e (hj j) hA hu Real.two_pi_pos.le (R := C * R)
        (mul_nonneg hC hR0)
        (fun τ hτ => by simpa using halong k u R hR (Fin.cast (hl k) j) y hy τ hτ) 0 s
      simp only [Pi.sub_apply, discData]
      rw [neg_sub_neg, zero_sub, abs_neg] at *
      simpa [Real.norm_eq_abs, B, mul_assoc] using h1
    have h2 := hnear k 2 (by omega) (u' k A u y).1 (hw.trans one_le_two)
    have h1 := hnear k 1 (by omega) (u' k A u y).1 (hw.trans one_le_two)
    have hvn : ‖(discData e A u (F k).q y).2‖ ≤ B * R :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg hB hR0)).2 hv
    refine ⟨?_, hw, (pi_norm_le_iff_of_nonneg (mul_nonneg hB hR0)).2 fun j =>
      hv (Fin.cast (hl k).symm j)⟩
    have a2 := (abs_secondVariation_sub_le (h := h) (hl k) (discData e A u (F k).q y).1
      (discData e A u (F k).q y).2 h2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvn 2) (hε k).1)
    set acc := deriv (fun s : ℝ => (discData e (A + s • u) u (F k).q y).2) 0 with hacc_def
    have a1 := (abs_fderiv_sub_le (h := h) (hl k) (discData e A u (F k).q y).1 acc h1).trans
      (mul_le_mul_of_nonneg_left hacc (hε k).1)
    have a0 := ((fderiv ℝ h (u' k A u y).1).le_opNorm fun j => acc (Fin.cast (hl k).symm j)).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
        (norm_le_pi_norm acc _).trans hacc) (norm_nonneg _))
    rw [Real.norm_eq_abs] at a0
    have key : ∀ X Y s t b : ℝ, |X - s| ≤ ε k * (B * R) ^ 2 →
        |Y - t| ≤ ε k * (3 * (B * R) ^ 2) → |t| ≤ b * (3 * (B * R) ^ 2) →
        |X + Y - s| ≤ ε k * (B * R) ^ 2 + (b + ε k) * (3 * (B * R) ^ 2) :=
      fun X Y s t b hX hY ht => by
        rw [abs_le] at hX hY ht ⊢
        constructor <;> linarith [hX.1, hX.2, hY.1, hY.2, ht.1, ht.2,
          add_mul b (ε k) (3 * (B * R) ^ 2)]
    exact key _ _ _ _ _ a2 a1 a0
  have heq : ∀ k A u, IsConnection A → IsConnection u →
      l2Inner e (fun a x => deriv (fun r : ℝ => P.grad (i k) (A + r • u) a x) 0) u =
        ∫ y, discSecondVariation e A u (F k) y * (F k).μ y := fun k A u hA hu =>
    (l2Inner_deriv_grad_self e P.toPerturbationFamily (i k) hA hu).trans
      (iteratedDeriv_two_eval e (F k) hA hu).1
  have hbound : ∀ k A u R, IsConnection A → IsConnection u → (∀ a x, ‖u a x‖ ≤ R) → 0 ≤ R →
      ∀ y, ‖y‖ ≤ 1 → |discSecondVariation e A u (F k) y| ≤ K * R ^ 2 := by
    intro k A u R hA hu hR hR0 y hy
    obtain ⟨h1, hw, hv⟩ := hkey k A u R hA hu hR hR0 y hy
    have hw' := mem_closedBall_zero_iff.2 (hw.trans one_le_two)
    have h2 := ((fderiv ℝ (fderiv ℝ h) (u' k A u y).1).le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul ((hH₂ _ hw').trans (le_abs_self _)) hv (norm_nonneg _) (abs_nonneg _))
        hv (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs] at h2
    have h3 := (hH₁ _ hw').trans (le_abs_self _)
    have h4 : (0 : ℝ) ≤ (B * R) ^ 2 := sq_nonneg _
    have h5 := (abs_le.1 h1)
    have h6 := abs_le.1 h2
    rw [abs_le]
    simp only [K]
    constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2, mul_le_mul_of_nonneg_right (hε k).2 h4,
      mul_le_mul_of_nonneg_right (add_le_add h3 (hε k).2) (show (0 : ℝ) ≤ 3 * (B * R) ^ 2 by
        positivity)]
  obtain ⟨R, hR0, hR⟩ := hu.exists_norm_le
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ).exists_bound_of_continuousOn (P.data 0).contDiff_μ.continuous.continuousOn
  simp only [fun k => heq k A u hA hu]
  set lim := fderiv ℝ (fderiv ℝ h) (fun j => curveTransport e A (c j) 1)
    (fun j => -(curveTransport e A (c j) 1 * curveVariation e A u (c j) 1))
    (fun j => -(curveTransport e A (c j) 1 * curveVariation e A u (c j) 1))
  rw [show lim = ∫ y, lim * (P.data 0).μ y by
    rw [integral_const_mul, (P.data 0).integral_μ, mul_one]]
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ => K * R ^ 2 * (|m| + 1))
    (Eventually.of_forall fun k => ((iteratedDeriv_two_eval e (F k) hA hu).2.mul
      (F k).contDiff_μ.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun k => ae_of_all _ fun y => ?_)
    ((integrableOn_const (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      ).measure_lt_top.ne).integrable_indicator measurableSet_closedBall)
    (ae_of_all _ fun y => ?_)
  · by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (hbound k A u R hA hu hR hR0.le y (mem_closedBall_zero_iff.1 hy)) ?_
        (abs_nonneg _) (by positivity)
      linarith [abs_sub_abs_le_abs_sub ((F k).μ y) ((P.data 0).μ y), hμk k y, (hε k).2,
        (Real.norm_eq_abs ((P.data 0).μ y)).symm.le.trans ((hm y hy).trans (le_abs_self m))]
    · simp [indicator_of_notMem hy,
        density_eq_zero (F k) (y := y) fun hy' => hy (mem_closedBall_zero_iff.2 hy')]
  · by_cases hy : ‖y‖ ≤ 1
    · refine Tendsto.mul ?_ (tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun k => hμk k y) hεlim))
      have hlim := hulim A u hA hu y hy
      have hsec : Continuous fun z : (Fin l → ℍ[ℝ]) × (Fin l → ℍ[ℝ]) =>
          fderiv ℝ (fderiv ℝ h) z.1 z.2 z.2 :=
        (((hd1.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
          continuous_snd).clm_apply continuous_snd
      have hfst : Tendsto (fun k => ‖fderiv ℝ h (u' k A u y).1‖) atTop (𝓝 0) := by
        have h1 := (((hh.continuous_fderiv (by simp)).norm).tendsto _).comp (hlim.fst_nhds)
        simp only [h0, norm_zero] at h1
        exact h1
      have h2 : Tendsto (fun k => discSecondVariation e A u (F k) y -
          fderiv ℝ (fderiv ℝ h) (u' k A u y).1 (u' k A u y).2 (u' k A u y).2) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => (hkey k A u R hA hu hR hR0.le y hy).1) <| by
          have h3 := (hεlim.mul_const ((B * R) ^ 2)).add
            ((hfst.add hεlim).mul_const (3 * (B * R) ^ 2))
          simpa using h3
      simpa [Function.comp_def, lim, u', F] using h2.add ((hsec.tendsto _).comp hlim)
    · simp [density_eq_zero (F _) hy, density_eq_zero (P.data 0) hy, F]

/-- **The derivatives of the gradients along a tube sequence**, paired with a second form, tend to
the second differential of `h` on the two variations where its differential vanishes. -/
theorem IsTubeSequence.tendsto_l2Inner_deriv_grad (hh : ContDiff ℝ ∞ h)
    (hi : IsTubeSequence e P c h i hl ε C) (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j))
    {A b u : Form M} (hA : IsConnection A) (hb : IsConnection b) (hu : IsConnection u)
    (h0 : fderiv ℝ h (fun j => curveTransport e A (c j) 1) = 0) :
    Tendsto (fun k => l2Inner e
      (fun a x => deriv (fun r : ℝ => P.grad (i k) (A + r • b) a x) 0) u) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ h) (fun j => curveTransport e A (c j) 1)
        (fun j => -(curveTransport e A (c j) 1 * curveVariation e A b (c j) 1))
        (fun j => -(curveTransport e A (c j) 1 * curveVariation e A u (c j) 1)))) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ k {b' c' : Form M}, IsConnection b' → IsConnection c' → Integrable
      (fun x => ∑ a, ⟪deriv (fun r : ℝ => P.grad (i k) (A + r • b') a x) 0, c' a x⟫)
      (Manifold.frameVolume e.toFun) := fun k _ _ hb' hc' =>
    (continuous_sum_inner_deriv_grad P.toPerturbationFamily hA hb' hc' (i k)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hright : ∀ k {b' : Form M}, IsConnection b' →
      l2Inner e (fun a x => deriv (fun r : ℝ => P.grad (i k) (A + r • b') a x) 0) (b + u) =
        l2Inner e (fun a x => deriv (fun r : ℝ => P.grad (i k) (A + r • b') a x) 0) b +
          l2Inner e (fun a x => deriv (fun r : ℝ => P.grad (i k) (A + r • b') a x) 0) u :=
    fun k b' hb' => by
    simp only [l2Inner, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
    exact integral_add (hint k hb' hb) (hint k hb' hu)
  have hadd : (fun j => -(curveTransport e A (c j) 1 * curveVariation e A (b + u) (c j) 1)) =
      (fun j => -(curveTransport e A (c j) 1 * curveVariation e A b (c j) 1)) +
        fun j => -(curveTransport e A (c j) 1 * curveVariation e A u (c j) 1) := funext fun j => by
    rw [Pi.add_apply, ← neg_add, ← mul_add]
    simp only [curveVariation]
    rw [← intervalIntegral.integral_add
      ((continuous_variationIntegrand e (hc j) hA hb).intervalIntegrable _ _)
      ((continuous_variationIntegrand e (hc j) hA hu).intervalIntegrable _ _)]
    congr 2
    refine intervalIntegral.integral_congr fun σ _ => ?_
    have h1 := alongCurve_add_smul e b u 1 (c j) σ
    rw [one_smul, one_smul] at h1
    rw [h1, mul_add, add_mul]
  have hlim := ((hi.tendsto_gradSecond e hh hA (hb.add hu) h0).sub
    ((hi.tendsto_gradSecond e hh hA hb h0).add (hi.tendsto_gradSecond e hh hA hu h0))).div_const 2
  rw [hadd] at hlim
  have hcomm := fun k {b' c' : Form M} (hb' : IsConnection b') (hc' : IsConnection c') =>
    l2Inner_deriv_grad_comm P.toPerturbationFamily (i k) hA hb' hc'
  convert hlim using 2 with k
  · rw [hright k (hb.add hu), hcomm k (hb.add hu) hb, hcomm k (hb.add hu) hu, hright k hb,
      hright k hu, hcomm k hu hb]
    ring
  · simp only [map_add, _root_.add_apply]
    rw [((hh.contDiffAt).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq
      (fun j => -(curveTransport e A (c j) 1 * curveVariation e A u (c j) 1))]
    ring

end FarTopology.InstantonClosed
