/-
The velocity of a trajectory solves the linearised equation.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# The velocity of a trajectory

The gradient of a perturbation has second derivatives bounded uniformly along lines, so along a
smooth path its derivative in time is the derivative of the gradient applied to the velocity.
Differentiating the flow equation in time, and using that the vector field is orthogonal to the
gauge orbits, puts the velocity of a trajectory in the kernel of the linearised operator.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_gradient_path`: the chain rule for the gradient.
* `FarTopology.InstantonClosed.linearizedOperator_velocity`: the linearised equation.
* `FarTopology.InstantonClosed.velocity_mem_sections`: the velocity is an admissible section.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e)

/-- The gradient differs from its linearisation by the square of the supremum of the increment,
uniformly in the connection and the perturbation. -/
theorem exists_norm_gradient_taylor_le [CompactSpace M] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) A b (R : ℝ), IsConnection A → IsConnection b → 0 < R →
      (∀ a x, ‖b a x‖ ≤ R) → ∀ a x,
        ‖P.gradient π (A + b) a x - P.gradient π A a x - P.gradientDeriv π A b a x‖ ≤
          K * P.norm π * R ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := norm_grad_sub_le P
  refine ⟨K, hK0, fun π A b R hA hb hR hbR a x => ?_⟩
  obtain ⟨K', -, hK'⟩ := norm_smul_deriv_grad_le P π
  have hd : Summable fun i => π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0 :=
    .of_norm_bounded (π.2.mul_left (K' * R)) fun i => hK' i A b R hA hb hR hbR a x
  have hs := (P.summable_gradient π (hA.add hb) a x).sub (P.summable_gradient π hA a x)
  rw [gradientDeriv_eq_tsum P π hA hb]
  simp only [PerturbationFamily.gradient, PerturbationFamily.norm]
  refine le_of_eq_of_le (congrArg (‖·‖) ((congrArg (· - _) (Summable.tsum_sub
    (P.summable_gradient π (hA.add hb) a x) (P.summable_gradient π hA a x)).symm).trans
    (Summable.tsum_sub hs hd).symm)) ?_
  refine (tsum_of_norm_bounded (π.2.mul_left (K * R ^ 2)).hasSum fun i => ?_).trans_eq
    (by rw [tsum_mul_left]; ring)
  have h := hK i A b R hA hb hR hbR 1 a x
  simp only [one_smul, one_pow, mul_one] at h
  rw [← smul_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

variable {P} {π : P.Element}

/-- **The chain rule for the gradient along a path of connections.** -/
theorem hasDerivAt_gradient_path [CompactSpace M] {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => P.gradient π (A s) a x)
      (P.gradientDeriv π (A t) (formVelocity A t) a x) t := by
  set v := formVelocity A t
  have hv : IsConnection v := isConnection_formVelocity hA hA' t
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_taylor_le P
  obtain ⟨K', hK'0, hK'⟩ := norm_gradientDeriv_le P π
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hI : IsCompact (Icc (t - 1) (t + 1) ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC0, hC1, hC2⟩ : ∃ C, 0 < C ∧
      (∀ b y, ∀ s ∈ Icc (t - 1) (t + 1), ‖formVelocity A s b y‖ ≤ C) ∧
      ∀ b y, ∀ s ∈ Icc (t - 1) (t + 1), ‖formVelocity (formVelocity A) s b y‖ ≤ C := by
    have h1 := fun b => hI.exists_bound_of_continuousOn
      (isSmoothPath_formVelocity hA b).continuous.continuousOn
    have h2 := fun b => hI.exists_bound_of_continuousOn
      (isSmoothPath_formVelocity (isSmoothPath_formVelocity hA) b).continuous.continuousOn
    choose C₁ hC₁ using h1
    choose C₂ hC₂ using h2
    refine ⟨(∑ b, |C₁ b|) + (∑ b, |C₂ b|) + 1, by positivity, fun b y s hs => ?_,
      fun b y s hs => ?_⟩
    · linarith [(hC₁ b (s, y) ⟨hs, trivial⟩).trans (le_abs_self _),
        Finset.single_le_sum (f := fun b => |C₁ b|) (fun b _ => abs_nonneg _) (Finset.mem_univ b),
        Finset.sum_nonneg (s := Finset.univ) fun b _ => abs_nonneg (C₂ b)]
    · linarith [(hC₂ b (s, y) ⟨hs, trivial⟩).trans (le_abs_self _),
        Finset.single_le_sum (f := fun b => |C₂ b|) (fun b _ => abs_nonneg _) (Finset.mem_univ b),
        Finset.sum_nonneg (s := Finset.univ) fun b _ => abs_nonneg (C₁ b)]
  refine .of_isLittleO ?_
  have hbig : ∀ s ∈ Icc (t - 1) (t + 1), ‖P.gradient π (A s) a x - P.gradient π (A t) a x -
      (s - t) • P.gradientDeriv π (A t) v a x‖ ≤
        (K * P.norm π * C ^ 2 + K' * C) * ‖(s - t) * (s - t)‖ := by
    intro s hs
    rcases eq_or_ne s t with rfl | hne
    · simp
    have ht : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
    set b : Form M := A s + (-1 : ℝ) • A t
    have hb : IsConnection b := (hA' s).add ((hA' t).smul _)
    set r : Form M := b + (-(s - t)) • v
    have hr : IsConnection r := hb.add (hv.smul _)
    have hpos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hne)
    have hbR : ∀ c y, ‖b c y‖ ≤ C * |s - t| := fun c y => by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun q => A q c y)
        (fun q _ => (hasDerivAt_formVelocity hA q c y).hasDerivWithinAt) (C := C)
        (fun q hq => hC1 c y q hq) (convex_Icc (t - 1) (t + 1)) ht hs
      simpa [b, ← sub_eq_add_neg] using hm
    have hrR : ∀ c y, ‖r c y‖ ≤ C * |s - t| * |s - t| := fun c y => by
      have hlip : ∀ q ∈ uIcc t s, ‖formVelocity A q c y - v c y‖ ≤ C * |s - t| := fun q hq => by
        refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun q => formVelocity A q c y) (fun q _ => (hasDerivAt_formVelocity
            (isSmoothPath_formVelocity hA) q c y).hasDerivWithinAt) (C := C)
          (fun q hq => hC2 c y q hq) (convex_Icc (t - 1) (t + 1)) ht
          (uIcc_subset_Icc ht hs hq)).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
        exact abs_sub_left_of_mem_uIcc hq
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun q => A q c y - q • v c y) (f' := fun q => formVelocity A q c y - v c y)
        (fun q _ => ((hasDerivAt_formVelocity hA q c y).sub
          (by simpa using (hasDerivAt_id q).smul_const (v c y))).hasDerivWithinAt) hlip
        (convex_uIcc t s) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs] at hm
      refine le_of_eq_of_le (congrArg (‖·‖) ?_) hm
      simp only [r, b, Pi.add_apply, Pi.smul_apply]
      module
    have hlin : P.gradientDeriv π (A t) b a x =
        (s - t) • P.gradientDeriv π (A t) v a x + P.gradientDeriv π (A t) r a x := by
      have hsplit : b = (s - t) • v + r := by simp only [r]; module
      rw [hsplit, gradientDeriv_add P π (hA' t) (hv.smul _) hr, gradientDeriv_smul P π (hA' t) hv]
      rfl
    have h1 := hK π (A t) b (C * |s - t|) (hA' t) hb (mul_pos hC0 hpos) hbR a x
    have h2 := hK' (A t) r (C * |s - t| * |s - t|) (hA' t) hr (by positivity) hrR a x
    rw [show A t + b = A s by funext c y; simp [b], hlin] at h1
    calc _ = ‖(P.gradient π (A s) a x - P.gradient π (A t) a x -
          ((s - t) • P.gradientDeriv π (A t) v a x + P.gradientDeriv π (A t) r a x)) +
            P.gradientDeriv π (A t) r a x‖ := by congr 1; abel
      _ ≤ K * P.norm π * (C * |s - t|) ^ 2 + K' * (C * |s - t| * |s - t|) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = _ := by rw [norm_mul, Real.norm_eq_abs]; ring
  have h : (fun s => P.gradient π (A s) a x - P.gradient π (A t) a x -
      (s - t) • P.gradientDeriv π (A t) v a x) =O[𝓝 t] fun s => (s - t) * (s - t) :=
    Asymptotics.IsBigO.of_bound _ (mem_of_superset
      (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)) hbig)
  have h' : (fun s => (s - t) * (s - t)) =o[𝓝 t] fun s => s - t := by
    simpa using (Asymptotics.isLittleO_one_iff ℝ).2
        (by simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s => s - t))
      |>.mul_isBigO (Asymptotics.isBigO_refl (fun s => s - t) (𝓝 t))
  exact h.trans_isLittleO h'

/-- Along a path the vector field has the covariant rotation plus the derivative of the gradient,
applied to the velocity, as derivative in time. -/
theorem hasDerivAt_vectorField_path [CompactSpace M] {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => vectorField P π (A s) a x)
      (starCovCurl e (A t) (formVelocity A t) a x +
        P.gradientDeriv π (A t) (formVelocity A t) a x) t :=
  (hasDerivAt_starCurvature e hA t a x).fun_add (hasDerivAt_gradient_path hA hA' t a x)

variable {α β : Form M} {A : ℝ → Form M}

/-- **The velocity of a trajectory is in the kernel of the linearised operator.** -/
theorem linearizedOperator_velocity [T2Space M] [CompactSpace M] (h : IsFlowLine P π α β A) :
    linearizedOperator P π A (velocity A) = 0 := by
  have hA := isSmoothPath_of_isFlowLine h
  funext t
  have hv := formVelocity_of_isFlowLine h
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · have h0 := congrFun (covAdjoint_vectorField P π (h.1 t)) x
    rw [← hv t] at h0
    show deriv (fun _ : ℝ => (0 : ℍ[ℝ])) t -
      (covAdjoint e (A t) (formVelocity A t) x + 0) = 0
    rw [deriv_const, h0]
    simp
  · have hd : ∀ s, deriv (fun r => A r a x) s = vectorField P π (A s) a x := fun s => h.2.2.1 s a x
    have h1 := (hasDerivAt_vectorField_path (π := π) hA h.1 t a x).deriv
    show deriv (fun s => deriv (fun r => A r a x) s) t -
      (covDeriv e (A t) 0 a x + starCovCurl e (A t) (formVelocity A t) a x +
        P.gradientDeriv π (A t) (formVelocity A t) a x) = 0
    have hc : covDeriv e (A t) 0 a x = 0 := by
      simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
        Ring.lie_def]
      exact add_zero _
    rw [funext hd, h1, hc, zero_add, sub_self]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path of pairs that is exponentially small on two sets of times is so on their union. -/
theorem isExpSmall_union {S T : Set ℝ} {u : PairPath M} (hS : IsExpSmall e S u)
    (hT : IsExpSmall e T u) : IsExpSmall e (S ∪ T) u := by
  obtain ⟨δ, hδ, hS⟩ := hS
  obtain ⟨ε, hε, hT⟩ := hT
  refine ⟨min δ ε, lt_min hδ hε, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := hS j w
  obtain ⟨D, hD⟩ := hT j w
  refine ⟨|C| + |D|, fun t ht x => ?_⟩
  have key : ∀ {q c : ℝ}, c ≤ |C| + |D| → min δ ε ≤ q →
      c * Real.exp (-q * |t|) ≤ (|C| + |D|) * Real.exp (-min δ ε * |t|) := fun hc hq =>
    mul_le_mul hc (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hq) (abs_nonneg t)))
      (Real.exp_pos _).le (by positivity)
  rcases ht with ht | ht
  · have h := key ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg D))) (min_le_left δ ε)
    exact ⟨(hC t ht x).1.trans h, fun a => ((hC t ht x).2 a).trans h⟩
  · have h := key ((le_abs_self D).trans (le_add_of_nonneg_left (abs_nonneg C))) (min_le_right δ ε)
    exact ⟨(hD t ht x).1.trans h, fun a => ((hD t ht x).2 a).trans h⟩

/-- **The velocity of a trajectory decays exponentially at both ends with all derivatives.** -/
theorem velocity_mem_sections (h : IsFlowLine P π α β A) : velocity A ∈ sections e := by
  have hA := isSmoothPath_of_isFlowLine h
  have hv := isSmoothPath_formVelocity hA
  have key : ∀ (γ : Form M) (S : Set ℝ), IsExpSmall e S (fun t => (0, A t - γ)) →
      IsExpSmall e S (velocity A) := by
    rintro γ S ⟨δ, hδ, hC⟩
    refine ⟨δ, hδ, fun j w => ?_⟩
    obtain ⟨C, hC⟩ := hC (j + 1) w
    refine ⟨C, fun t ht x => ?_⟩
    have h0 : timeDeriv (fun t => ((0 : M → ℍ[ℝ]), A t - γ)) = velocity A := by
      funext s
      refine Prod.ext (funext fun y => deriv_const _ _) (funext fun b => funext fun y => ?_)
      exact deriv_sub_const (γ b y)
    have := hC t ht x
    rwa [Function.iterate_succ_apply, h0] at this
  refine ⟨contMDiff_const, hv, fun t x => ⟨Quaternion.re_zero, fun a =>
    ((isConnection_formVelocity hA h.1 t) a).2 x⟩, ?_⟩
  rw [← Iic_union_Ici (a := (0 : ℝ))]
  exact isExpSmall_union (key α _ h.2.2.2.1) (key β _ h.2.2.2.2)

end FarTopology.InstantonClosed
