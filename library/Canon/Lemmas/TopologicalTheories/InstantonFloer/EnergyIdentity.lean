/-
The perturbed Chern-Simons functional along paths of connections.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity.Core
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# The perturbed functional along paths

Along a smooth path `A` of connections `CS = -(1/4π²) ∫ ⟨A, *F - [A, A]/3⟩` has the derivative
`-(1/2π²) ⟨*F_A, ∂A⟩`: the Hessian is symmetric and the bracket is invariant.  The cylinder
functions have second derivatives bounded along all lines, so their series obeys the chain rule
along paths.  A flow line therefore decreases `CS - f_π / 2π²` at the rate `|∂A|² / 2π²`.

## Main definitions

* `FarTopology.InstantonClosed.perturbedChernSimons`: the functional `CS - f_π / 2π²`.

## Main results

* `FarTopology.InstantonClosed.exists_norm_gradient_sub_le_sup`: the gradient is Lipschitz.
* `FarTopology.InstantonClosed.hasDerivAt_eval`: the chain rule for the perturbation.
* `FarTopology.InstantonClosed.hasDerivAt_perturbedChernSimons_of_flow`: the energy identity.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] (P : PerturbationFamily e)

omit [T2Space M] [CompactSpace M] in
/-- **The gradients are Lipschitz for the supremum, uniformly in the perturbation.** -/
theorem exists_norm_gradient_sub_le_sup : ∃ K : ℝ, 0 ≤ K ∧ ∀ (π : P.Element) A b (R : ℝ),
    IsConnection A → IsConnection b → 0 < R → (∀ a x, ‖b a x‖ ≤ R) →
      ∀ a x, ‖P.gradient π (A + b) a x - P.gradient π A a x‖ ≤ K * P.norm π * R := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  refine ⟨K, hK0, fun π A b R hA hb hR hbR a x => ?_⟩
  have hi : ∀ i, ‖π.1 i • (P.grad i (A + b) a x - P.grad i A a x)‖ ≤
      K * R * (P.weight i * |π.1 i|) := fun i => by
    have hsm : ContDiff ℝ ∞ fun r : ℝ => P.grad i (A + r • b) a x :=
      (P.smooth_along i A b hA hb).2 a x
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (C := K * R * P.weight i)
      (fun y _ => hsm.differentiable (by simp) y) (fun y _ => by
        simpa [iteratedDeriv_one] using hK i A b R hA hb hR hbR y a x)
      convex_univ (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at h
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  simp only [PerturbationFamily.gradient, PerturbationFamily.norm]
  refine le_of_eq_of_le (congrArg (‖·‖) ((Summable.tsum_sub
    (P.summable_gradient π (hA.add hb) a x) (P.summable_gradient π hA a x)).symm.trans
    (tsum_congr fun i => (smul_sub _ _ _).symm))) ?_
  exact (tsum_of_norm_bounded (π.2.mul_left (K * R)).hasSum hi).trans_eq
    (by rw [tsum_mul_left]; ring)

variable (π : P.Element)

omit [T2Space M] in
/-- The perturbation along a line has the gradient as derivative at every time. -/
theorem hasDerivAt_eval_line {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) (s : ℝ) :
    HasDerivAt (fun r : ℝ => P.eval π (A + r • b))
      (l2Inner e (P.gradient π (A + s • b)) b) s := by
  have h := (P.isGradient_gradient π (hA.add (hb.smul s))).2 b hb fun _ => .of_compactSpace _
  rw [← sub_self s] at h
  have h' := h.comp_sub_const s s
  simp only [add_assoc, ← add_smul, add_sub_cancel] at h'
  simpa using h'

omit [T2Space M] [CompactSpace M] in
/-- The inner product of two bounded forms is bounded by the volume. -/
theorem abs_l2Inner_le [IsFiniteMeasure (Manifold.frameVolume e.toFun)] {f g : Form M} {C R : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a x, ‖f a x‖ ≤ C) (hg : ∀ a x, ‖g a x‖ ≤ R) :
    |l2Inner e f g| ≤ 3 * C * R * (Manifold.frameVolume e.toFun).real univ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => C * R) fun a _ => ?_)).trans_eq
    (by simp; ring)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hf a x) (hg a x) (norm_nonneg _) hC)

/-- **The chain rule for the perturbation along a path of connections.** -/
theorem hasDerivAt_eval {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (t : ℝ) :
    HasDerivAt (fun s => P.eval π (A s))
      (l2Inner e (P.gradient π (A t)) (formVelocity A t)) t := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_sub_le_sup P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set g := P.gradient π (A t)
  have hgc : ∀ a, Continuous (g a) := fun a =>
    ((P.isConnection_gradient π (hA' t)) a).1.continuous
  set vol := (Manifold.frameVolume e.toFun).real univ
  -- the linear part
  have hlin : HasDerivAt (fun s => l2Inner e g (A s)) (l2Inner e g (formVelocity A t)) t :=
    hasDerivAt_integral_family e
      (fun s => continuous_finsetSum _ fun a _ =>
        (hgc a).inner (contMDiff_slice (hA a) s).continuous)
      (f' := fun s x => ∑ a, ⟪g a x, formVelocity A s a x⟫)
      (continuous_finsetSum _ fun a _ =>
        ((hgc a).comp continuous_snd).inner (isSmoothPath_formVelocity hA a).continuous)
      (fun s x => HasDerivAt.fun_sum fun a _ => by
        simpa using (hasDerivAt_const s (g a x)).inner ℝ (hasDerivAt_formVelocity hA s a x)) t
  -- the speed near the time
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a x, ∀ s ∈ Icc (t - 1) (t + 1), ‖formVelocity A s a x‖ ≤ C := by
    have hb : ∀ a, ∃ C, ∀ p ∈ Icc (t - 1) (t + 1) ×ˢ (univ : Set M),
        ‖formVelocity A p.1 a p.2‖ ≤ C := fun a =>
      ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
        (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (isSmoothPath_formVelocity hA a).continuous.continuousOn
    choose C hC using hb
    exact ⟨∑ a, |C a|, fun a x s hs => (hC a (s, x) ⟨hs, trivial⟩).trans
      ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ a)))⟩
  set L := |C| + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (abs_nonneg C) one_pos
  -- the remainder
  set rem : ℝ → ℝ := fun s =>
    P.eval π (A s) - P.eval π (A t) - (l2Inner e g (A s) - l2Inner e g (A t))
  have hrem : ∀ s ∈ Icc (t - 1) (t + 1),
      ‖rem s‖ ≤ 3 * K * P.norm π * vol * L ^ 2 * ‖(s - t) * (s - t)‖ := by
    intro s hs
    rcases eq_or_ne s t with rfl | hne
    · simp [rem]
    set b : Form M := A s + (-1 : ℝ) • A t
    have hb : IsConnection b := (hA' s).add ((hA' t).smul _)
    set R := L * |s - t|
    have hR : 0 < R := mul_pos hL (abs_pos.2 (sub_ne_zero.2 hne))
    have hbR : ∀ a x, ‖b a x‖ ≤ R := fun a x => by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => A r a x)
        (fun r _ => (hasDerivAt_formVelocity hA r a x).hasDerivWithinAt) (C := L)
        (fun r hr => (hC a x r hr).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
        (convex_Icc (t - 1) (t + 1)) (x := t) ⟨by linarith, by linarith⟩ hs
      simpa [b, R, ← sub_eq_add_neg] using hm
    have hAb : A t + (1 : ℝ) • b = A s := by funext a x; simp [b]
    have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => P.eval π (A t + r • b) - r * l2Inner e g b)
        (l2Inner e (P.gradient π (A t + r • b)) b - l2Inner e g b) r := fun r => by
      simpa using (hasDerivAt_eval_line P π (hA' t) hb r).fun_sub
        ((hasDerivAt_id r).mul_const (l2Inner e g b))
    have hbound : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖l2Inner e (P.gradient π (A t + r • b)) b - l2Inner e g b‖ ≤
          3 * (K * P.norm π * R) * R * vol := by
      intro r hr
      have hbc : ∀ a, Continuous (b a) := fun a => (hb a).1.continuous
      have hG : ∀ a, Continuous (P.gradient π (A t + r • b) a) := fun a =>
        ((P.isConnection_gradient π ((hA' t).add (hb.smul r))) a).1.continuous
      rw [l2Inner, l2Inner, ← integral_sub (integrable_inner_forms e hG hbc)
        (integrable_inner_forms e hgc hbc)]
      simp only [← Finset.sum_sub_distrib, ← inner_sub_left]
      refine (Real.norm_eq_abs _).trans_le (abs_l2Inner_le
        (f := fun a x => P.gradient π (A t + r • b) a x - g a x)
        (mul_nonneg (mul_nonneg hK0 hn) hR.le) (fun a x => ?_) hbR)
      rcases eq_or_lt_of_le hr.1 with h0 | h0
      · subst h0
        simpa [g] using mul_nonneg (mul_nonneg hK0 hn) hR.le
      · refine (hK π (A t) (r • b) (r * R) (hA' t) (hb.smul r) (mul_pos h0 hR)
          (fun a x => ?_) a x).trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hR.le hr.2) (mul_nonneg hK0 hn))
        simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg h0.le]
        exact mul_le_mul_of_nonneg_left (hbR a x) h0.le
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hd r).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simp only [zero_smul, add_zero, zero_mul, sub_zero, one_mul, norm_one, mul_one] at h
    have hsplit : l2Inner e g b = l2Inner e g (A s) - l2Inner e g (A t) := by
      rw [l2Inner, l2Inner, l2Inner, ← integral_sub
        (integrable_inner_forms e hgc fun a => (hA' s a).1.continuous)
        (integrable_inner_forms e hgc fun a => (hA' t a).1.continuous)]
      simp [b, inner_add_right, Finset.sum_add_distrib, sub_eq_add_neg]
    refine le_of_eq_of_le ?_ (h.trans_eq ?_)
    · rw [hAb, hsplit]
      congr 1
      simp only [rem]
      ring
    · rw [norm_mul, Real.norm_eq_abs]
      simp only [R]
      ring
  have h0 : HasDerivAt rem 0 t := by
    refine .of_isLittleO ?_
    have h : rem =O[𝓝 t] fun s => (s - t) * (s - t) :=
      Asymptotics.IsBigO.of_bound _ (mem_of_superset
        (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)) hrem)
    have h' : (fun s => (s - t) * (s - t)) =o[𝓝 t] fun s => s - t := by
      simpa using (Asymptotics.isLittleO_one_iff ℝ).2
          (by simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s => s - t))
        |>.mul_isBigO (Asymptotics.isBigO_refl (fun s => s - t) (𝓝 t))
    simpa [rem] using h.trans_isLittleO h'
  refine ((h0.fun_add ((hlin.sub_const (l2Inner e g (A t))).const_add
    (P.eval π (A t)))).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (zero_add _)
  simp only [rem]
  ring

/-- The Chern-Simons functional perturbed by `π`, `CS - f_π / 2π²`. -/
def perturbedChernSimons (A : Form M) : ℝ :=
  chernSimons e A - 1 / (2 * Real.pi ^ 2) * P.eval π A

/-- **The derivative of the perturbed functional along a path.** -/
theorem hasDerivAt_perturbedChernSimons {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (t : ℝ) :
    HasDerivAt (fun s => perturbedChernSimons P π (A s))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (vectorField P π (A t)) (formVelocity A t)) t := by
  refine ((hasDerivAt_chernSimons e hA hA' t).fun_sub
    ((hasDerivAt_eval P π hA hA' t).const_mul _)).congr_deriv ?_
  have hv : ∀ a, Continuous (formVelocity A t a) := fun a =>
    (isConnection_formVelocity hA hA' t a).1.continuous
  simp only [l2Inner, vectorField, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
  rw [integral_add (integrable_inner_forms e (continuous_starCurvature e (hA' t)) hv)
    (integrable_inner_forms e
      (fun a => ((P.isConnection_gradient π (hA' t)) a).1.continuous) hv)]
  ring

variable {P π}

omit [T2Space M] [CompactSpace M] in
/-- A flow line is a smooth path. -/
theorem isSmoothPath_of_isFlowLine {α β : Form M} {A : ℝ → Form M}
    (h : IsFlowLine P π α β A) : IsSmoothPath A :=
  h.2.1

omit [T2Space M] [CompactSpace M] in
/-- The velocity of a flow line is the vector field. -/
theorem formVelocity_of_isFlowLine {α β : Form M} {A : ℝ → Form M}
    (h : IsFlowLine P π α β A) (t : ℝ) : formVelocity A t = vectorField P π (A t) :=
  funext fun a => funext fun x => h.2.2.1 t a x

/-- **The energy identity.**  Along a flow line the perturbed functional decreases at the rate
`|∂A|² / 2π²`. -/
theorem hasDerivAt_perturbedChernSimons_of_flow {α β : Form M} {A : ℝ → Form M}
    (h : IsFlowLine P π α β A) (t : ℝ) :
    HasDerivAt (fun s => perturbedChernSimons P π (A s))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (formVelocity A t) (formVelocity A t)) t := by
  have h' := hasDerivAt_perturbedChernSimons P π (isSmoothPath_of_isFlowLine h) h.1 t
  rwa [← formVelocity_of_isFlowLine h t] at h'

end FarTopology.InstantonClosed
