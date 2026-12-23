/-
The adjoint of a linearised flow on forms, from its weak form.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.HomotopyAnnihilator
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivLipschitz

/-!
# The adjoint equation on forms

Let `K s` be symmetric operators on forms, of the kind `*d_A + D grad π` along a path.  A pair of
paths of forms with `∫ ψ' ⟨b, w⟩ - ψ ⟨K b, v⟩ = 0` for all `b` and all `ψ` supported in an open
set of times satisfies `w' = -K v` there.  The pairings are continuous in the time, as the
derivative of the gradient is Lipschitz in the connection and linear in the perturbation.

* `FarTopology.InstantonClosed.continuous_gradientDeriv_path`: the continuity.
* `FarTopology.InstantonClosed.formVelocity_eq_neg_of_forall_pairing`: the equation.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {A v w : ℝ → Form M}

variable (P) in
/-- The derivative of the gradient is Lipschitz in the perturbation. -/
theorem exists_norm_gradientDeriv_sub_element_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (σ τ : P.Element) A b (R : ℝ), IsConnection A → IsConnection b → 0 < R →
      (∀ a x, ‖b a x‖ ≤ R) → ∀ a x,
        ‖P.gradientDeriv σ A b a x - P.gradientDeriv τ A b a x‖ ≤ K * R * ‖σ - τ‖ := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  refine ⟨K, hK0, fun σ τ A b R hA hb hR hbR a x => ?_⟩
  set d : ℕ → ℍ[ℝ] := fun i => deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0
  have hle : ∀ (ρ : P.Element) i, ‖ρ.1 i • d i‖ ≤ K * R * (P.weight i * |ρ.1 i|) := fun ρ i => by
    have h := hK i A b R hA hb hR hbR 0 a x
    rw [iteratedDeriv_one, pow_one] at h
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hs : ∀ ρ : P.Element, Summable fun i => ρ.1 i • d i := fun ρ =>
    .of_norm_bounded ((PerturbationFamily.Element.summable P ρ).mul_left _) (hle ρ)
  rw [gradientDeriv_eq_tsum P σ hA hb, gradientDeriv_eq_tsum P τ hA hb, ← (hs σ).tsum_sub (hs τ)]
  refine (tsum_of_norm_bounded ((PerturbationFamily.Element.summable P (σ - τ)).mul_left
    (K * R)).hasSum fun i => ?_).trans_eq tsum_mul_left
  rw [← sub_smul]
  exact hle (σ - τ) i

variable (P) in
/-- Along paths of perturbations and connections the derivative of the gradient applied to a fixed
form is jointly continuous. -/
theorem continuous_gradientDeriv_path {σ : ℝ → P.Element} (hσ : Continuous σ)
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) {b : Form M} (hb : IsConnection b)
    (a : Fin 3) : Continuous fun p : ℝ × M => P.gradientDeriv (σ p.1) (A p.1) b a p.2 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDeriv_sub_le P
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradientDeriv_sub_element_le P
  obtain ⟨S, hS, hbS⟩ := hb.exists_norm_le
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun η hη => ?_
  set π := σ p.1
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set ρ := η / 3 / (K * P.norm π * (S + 1) + 1)
  have hρ : 0 < ρ := by positivity
  have hsup : ∀ᶠ s in 𝓝 p.1, ∀ i y, ‖A s i y - A p.1 i y‖ ≤ ρ := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous (fun q : ℝ × M => ‖A q.1 i q.2 - A p.1 i q.2‖) :=
      ((hA i).continuous.sub ((hA' p.1 i).1.continuous.comp continuous_snd)).norm
    have h := IsCompact.eventually_forall_of_forall_eventually (x₀ := p.1)
      (P := fun s y => ‖A s i y - A p.1 i y‖ ≤ ρ) (isCompact_univ (X := M)) fun y _ => by
        refine Eventually.mono ((hc.tendsto (p.1, y)).eventually (Iio_mem_nhds (by simpa using hρ)))
          fun q hq => le_of_lt ?_
        exact hq
    exact h.mono fun s hs y => hs y trivial
  have hel : ∀ᶠ s in 𝓝 p.1, L * (S + 1) * ‖σ s - π‖ < η / 3 :=
    (((hσ.sub continuous_const).norm.const_mul (L * (S + 1))).tendsto p.1).eventually
      (Iio_mem_nhds (by simp; linarith))
  have hx : ∀ᶠ y in 𝓝 p.2, dist (P.gradientDeriv π (A p.1) b a y)
      (P.gradientDeriv π (A p.1) b a p.2) < η / 3 :=
    ((isConnection_gradientDeriv P π (hA' p.1) hb a).1.continuous.tendsto p.2).eventually
      (Metric.ball_mem_nhds _ (by positivity))
  rw [nhds_prod_eq]
  filter_upwards [(hsup.and hel).prod_mk hx] with q hq
  have h1 := hL (σ q.1) π (A q.1) b (S + 1) (hA' q.1) hb (by linarith)
    (fun i y => (hbS i y).trans (by linarith)) a q.2
  have h2 := hK π (A p.1) (A q.1 - A p.1) b ρ (S + 1) (hA' p.1)
    (fun i => ⟨(hA' q.1 i).1.sub (hA' p.1 i).1, fun y => by
      simp [(hA' q.1 i).2 y, (hA' p.1 i).2 y]⟩) hb hρ (by linarith)
    (fun i y => hq.1.1 i y) (fun i y => (hbS i y).trans (by linarith)) a q.2
  rw [add_sub_cancel, ← dist_eq_norm] at h2
  rw [← dist_eq_norm] at h1
  have h3 : K * P.norm π * ρ * (S + 1) ≤ η / 3 := by
    rw [mul_right_comm, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right one_pos.le) hρ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  refine (dist_triangle4 _ (P.gradientDeriv π (A q.1) b a q.2)
    (P.gradientDeriv π (A p.1) b a q.2) _).trans_lt ?_
  linarith [hq.1.2, hq.2]

variable [T2Space M]

/-- **The adjoint equation from its weak form.** -/
theorem formVelocity_eq_neg_of_forall_pairing (hw : IsSmoothPath w)
    (hw' : ∀ t, IsConnection (w t)) (hv : ∀ t, IsConnection (v t)) {K : ℝ → Form M → Form M}
    (hK : ∀ {b}, IsConnection b → ∀ s, IsConnection (K s b))
    (hKc : ∀ {b}, IsConnection b → Continuous fun s => l2Inner e (K s b) (v s))
    (hKs : ∀ {b}, IsConnection b → ∀ s, l2Inner e (K s b) (v s) = l2Inner e b (K s (v s)))
    {O : Set ℝ} (hO : IsOpen O)
    (h : ∀ (ψ : ℝ → ℝ) (b : Form M), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      IsConnection b →
        ∫ t, (deriv ψ t * l2Inner e b (w t) - ψ t * l2Inner e (K t b) (v t)) = 0)
    {t : ℝ} (ht : t ∈ O) : formVelocity w t = -K t (v t) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hv' := isConnection_formVelocity hw hw'
  set z := formVelocity w t + K t (v t)
  have hz : IsConnection z := (hv' t).add (hK (hv t) t)
  set Φ : ℝ → ℝ := fun s => l2Inner e z (formVelocity w s) + l2Inner e (K s z) (v s)
  have hpar : Continuous fun s => l2Inner e z (formVelocity w s) := by
    simpa [l2Inner] using continuous_parametric_integral_of_continuous
      (μ := Manifold.frameVolume e.toFun) (f := fun (s : ℝ) x => ∑ a, ⟪z a x, formVelocity w s a x⟫)
      (continuous_finsetSum _ fun a _ => ((hz a).1.continuous.comp continuous_snd).inner
        (isSmoothPath_formVelocity hw a).continuous) (isCompact_univ (X := M))
  have hΦc : Continuous Φ := hpar.add (hKc hz)
  set F : ℝ → ℝ := fun s => l2Inner e z (w s)
  have hFd : ∀ s, HasDerivAt F (l2Inner e z (formVelocity w s)) s := fun s => by
    refine (hasDerivAt_l2Inner e (u := fun _ => z) (fun a => (hz a).1.comp contMDiff_snd) hw
      s).congr_deriv (add_eq_right.2 ?_)
    simp [l2Inner, show formVelocity (fun _ : ℝ => z) s = 0 from
      funext fun a => funext fun x => deriv_const s (z a x)]
  have hΦ0 : Φ t = 0 := eq_zero_of_forall_integral_test hO hΦc (fun ψ hψ hψc hsupp => by
    have hψd : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s =>
      (hψ.differentiable (by simp) s).hasDerivAt
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hFd s).continuousAt
    have hi₁ : Integrable fun s => deriv ψ s * F s :=
      ((hψ.continuous_deriv (by simp)).mul hFc).integrable_of_hasCompactSupport
        hψc.deriv.mul_right
    have hi₂ : Integrable fun s => ψ s * l2Inner e z (formVelocity w s) :=
      (hψ.continuous.mul hpar).integrable_of_hasCompactSupport hψc.mul_right
    have hi₃ : Integrable fun s => ψ s * l2Inner e (K s z) (v s) :=
      (hψ.continuous.mul (hKc hz)).integrable_of_hasCompactSupport hψc.mul_right
    have hparts := integral_eq_zero_of_hasDerivAt_of_integrable
      (fun s => (hψd s).fun_mul (hFd s)) (hi₁.add hi₂)
      ((hψ.continuous.mul hFc).integrable_of_hasCompactSupport hψc.mul_right)
    rw [integral_add hi₁ hi₂] at hparts
    have hweak := h ψ z hψ hψc hsupp hz
    rw [integral_sub hi₁ hi₃] at hweak
    simp only [Φ, mul_add]
    rw [integral_add hi₂ hi₃]
    linarith) t ht
  have hcc : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) := fun hb a =>
    (hb a).1.continuous
  have hzero : l2Inner e z z = 0 := by
    refine Eq.trans ?_ hΦ0
    simp only [Φ]
    rw [hKs hz, l2Inner_comm e z (formVelocity w t), l2Inner_comm e z (K t (v t)),
      ← one_mul (l2Inner e (formVelocity w t) z), ← one_mul (l2Inner e (K t (v t)) z),
      ← l2Inner_add_smul_left e (hcc (hv' t)) (hcc (hK (hv t) t)) (hcc hz), one_smul, one_smul]
  exact eq_neg_of_add_eq_zero_left (eq_zero_of_l2Inner_self_eq_zero (e := e) (hcc hz) hzero)

end FarTopology.InstantonClosed

end
