/-
Uniqueness of the solutions of interpolating data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBochner

/-!
# Uniqueness of the solutions of interpolating data

Interpolating data are a smooth path of frames with gradients that are Lipschitz in square mean,
so two solutions that agree at one time agree at all times.

* `FarTopology.InstantonClosed.exists_l2_baseGradient_sub_le`: the gradient is Lipschitz.
* `FarTopology.InstantonClosed.eq_of_homotopy_flow_of_eq`: the uniqueness.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

variable [T2Space M] [CompactSpace M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A continuous field of matrices is bounded on forms. -/
theorem exists_sum_norm_sq_matForm_le {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, Continuous fun x => T x a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Form M) x, ∑ a, ‖matForm T p a x‖ ^ 2 ≤ C * ∑ a, ‖p a x‖ ^ 2 := by
  choose S hS using fun a b => isCompact_univ.exists_bound_of_continuousOn (hT a b).continuousOn
  set K := ∑ a, ∑ b, |S a b|
  refine ⟨9 * K ^ 2, by positivity, fun p x => ?_⟩
  have hi : ∀ a, ‖matForm T p a x‖ ^ 2 ≤ K ^ 2 * (3 * ∑ b, ‖p b x‖ ^ 2) := fun a => by
    have h1 : ‖matForm T p a x‖ ≤ K * ∑ b, ‖p b x‖ := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun b _ => ?_
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((hS a b x trivial).trans (le_abs_self _)).trans
        ((Finset.single_le_sum (f := fun b => |S a b|) (fun b _ => abs_nonneg _)
          (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, |S a b|)
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖p 0 x‖ - ‖p 1 x‖), sq_nonneg (‖p 0 x‖ - ‖p 2 x‖),
      sq_nonneg (‖p 1 x‖ - ‖p 2 x‖)]
  exact (Finset.sum_le_sum fun a _ => hi a).trans_eq (by simp; ring)

variable [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- The volumes of two frames are comparable. -/
theorem exists_integral_frameVolume_le (e e' : OrientedFrame o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : M → ℝ, Continuous F → (∀ x, 0 ≤ F x) →
      ∫ x, F x ∂Manifold.frameVolume e'.toFun ≤ C * ∫ x, F x ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hρ : Continuous (Manifold.frameRatio e.isFrame e'.toFun) :=
    (Manifold.contMDiff_frameRatio e.isFrame e'.isFrame).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  refine ⟨|C|, abs_nonneg C, fun F hF hF0 => ?_⟩
  rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame e'.isFrame,
    ← integral_const_mul]
  refine integral_mono ((hρ.smul hF).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hF.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) fun x => ?_
  exact mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans (hC x trivial)).trans (le_abs_self C)) (hF0 x)

omit [T2Space M] in
/-- A field of matrices moves forms boundedly between the square means of two frames. -/
theorem exists_l2Inner_matForm_le (e f : OrientedFrame o) {C : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hC : ∀ a b, Continuous fun x => C x a b) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ y : Form M, (∀ a, Continuous (y a)) →
      l2Inner f (matForm C y) (matForm C y) ≤ X * l2Inner e y y := by
  obtain ⟨D, hD, hDle⟩ := exists_sum_norm_sq_matForm_le hC
  obtain ⟨V, hV, hVle⟩ := exists_integral_frameVolume_le e f
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  refine ⟨V * D, by positivity, fun y hy => ?_⟩
  have hCy : ∀ a, Continuous (matForm C y a) := fun a =>
    continuous_finsetSum _ fun b _ => (hC a b).smul (hy b)
  have hc : ∀ {p : Form M}, (∀ a, Continuous (p a)) → Continuous fun x => ∑ a, ‖p a x‖ ^ 2 :=
    fun hp => continuous_finsetSum _ fun a _ => (hp a).norm.pow 2
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  refine (hVle _ (hc hCy) fun x => Finset.sum_nonneg fun a _ => sq_nonneg _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hV
  exact (integral_mono ((hc hCy).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hc hy).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul D)
    (hDle y)).trans_eq (integral_const_mul _ _)

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] in
/-- **The gradient of interpolating data in the first frame is Lipschitz in square mean.** -/
theorem exists_l2_baseGradient_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t B B', IsConnection B →
    IsConnection B' → l2Inner e (H.baseGradient t B - H.baseGradient t B')
      (H.baseGradient t B - H.baseGradient t B') ≤ C * l2Inner e (B - B') (B - B') := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isLocallyFiniteMeasure_frameVolume e'.isFrame
  obtain ⟨K, hK0, hK⟩ := exists_l2_lipschitz P
  obtain ⟨K', hK'0, hK'⟩ := exists_l2_lipschitz P'
  obtain ⟨N, hN⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN
  set Nm := fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose
  have hTc : ∀ a b, Continuous fun x => e.transition e' x a b := fun a b =>
    (contMDiff_transition e e' a b).continuous
  have hNc : ∀ a b, Continuous fun x => Nm x a b := fun a b =>
    ((Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => hTc i j)).inv₀
      fun x => (det_transition_pos e e' x).ne').mul (hTc b a)
  obtain ⟨D₁, hD₁, hN₁⟩ := exists_sum_norm_sq_matForm_le hNc
  obtain ⟨D₂, hD₂, hT₂⟩ := exists_sum_norm_sq_matForm_le hTc
  obtain ⟨V₁, hV₁, hvol₁⟩ := exists_integral_frameVolume_le e' e
  obtain ⟨V₂, hV₂, hvol₂⟩ := exists_integral_frameVolume_le e e'
  set Y₀ := D₁ * (V₁ * ((K' * P'.norm π') ^ 2 * (V₂ * D₂)))
  refine ⟨3 * ((K * P.norm π) ^ 2 + Y₀ + (K * N) ^ 2), by positivity, fun t B B' hB hB' => ?_⟩
  let ρ : P.Element := ⟨H.coeff t, (hN t).1⟩
  have hρ : P.norm ρ ≤ N := (hN t).2
  have hρ0 : 0 ≤ P.norm ρ := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set X := P.gradient π B - P.gradient π B'
  set Δ := P'.gradient π' (matForm (e.transition e') B) -
    P'.gradient π' (matForm (e.transition e') B')
  set Z := P.gradient ρ B - P.gradient ρ B'
  set D := H.baseGradient t B - H.baseGradient t B'
  have hD : ∀ a x, D a x = (1 - Real.smoothTransition t) • X a x +
      Real.smoothTransition t • matForm Nm Δ a x + Z a x := fun a x => by
    simp only [D, X, Δ, Z, Nm, Homotopy.baseGradient, PerturbationFamily.gradient, ρ, matForm,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  have hXc : ∀ a, Continuous (X a) := fun a =>
    (P.isConnection_gradient π hB a).1.continuous.sub (P.isConnection_gradient π hB' a).1.continuous
  have hZc : ∀ a, Continuous (Z a) := fun a =>
    (P.isConnection_gradient ρ hB a).1.continuous.sub (P.isConnection_gradient ρ hB' a).1.continuous
  have hΔc : ∀ a, Continuous (Δ a) := fun a =>
    (P'.isConnection_gradient π' (isConnection_matForm e e' hB) a).1.continuous.sub
      (P'.isConnection_gradient π' (isConnection_matForm e e' hB') a).1.continuous
  have hmc : ∀ {T : M → Matrix (Fin 3) (Fin 3) ℝ}, (∀ a b, Continuous fun x => T x a b) →
      ∀ {p : Form M}, (∀ a, Continuous (p a)) → ∀ a, Continuous (matForm T p a) :=
    fun hT _ hp a => continuous_finsetSum _ fun b _ => (hT a b).smul (hp b)
  have hDc : ∀ a, Continuous (D a) := fun a =>
    ((((hXc a).const_smul (1 - Real.smoothTransition t)).add
      ((hmc hNc hΔc a).const_smul (Real.smoothTransition t))).add (hZc a)).congr
        fun x => ((hD a x).trans rfl).symm
  have huc : ∀ a, Continuous ((B - B') a) := fun a =>
    (hB a).1.continuous.sub (hB' a).1.continuous
  have hsq : ∀ {p : Form M}, (∀ a, Continuous (p a)) → Continuous fun x => ∑ a, ‖p a x‖ ^ 2 :=
    fun hp => continuous_finsetSum _ fun a _ => (hp a).norm.pow 2
  have hint : ∀ {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {p : Form M},
      (∀ a, Continuous (p a)) → Integrable (fun x => ∑ a, ‖p a x‖ ^ 2) μ :=
    fun hp => (hsq hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  set u2 := ∫ x, ∑ a, ‖(B - B') a x‖ ^ 2 ∂Manifold.frameVolume e.toFun
  have hu2 : 0 ≤ u2 := integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hY : ∫ x, ∑ a, ‖matForm Nm Δ a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ Y₀ * u2 := by
    refine (integral_mono (hint (hmc hNc hΔc)) ((hint hΔc).const_mul D₁) (hN₁ Δ)).trans ?_
    rw [integral_const_mul]
    simp only [Y₀, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD₁
    refine (hvol₁ _ (hsq hΔc) fun x => Finset.sum_nonneg fun a _ => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left ?_ hV₁)
    refine (hK' π' _ _ (isConnection_matForm e e' hB) (isConnection_matForm e e' hB')).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hsub : matForm (e.transition e') B - matForm (e.transition e') B' =
        matForm (e.transition e') (B - B') := by
      funext a x
      simp [matForm, smul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    refine (hvol₂ _ (hsq (hmc hTc huc)) fun x => Finset.sum_nonneg fun a _ => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left ?_ hV₂)
    exact (integral_mono (hint (hmc hTc huc)) ((hint huc).const_mul D₂) (hT₂ _)).trans_eq
      (integral_const_mul _ _)
  have hX := hK π B B' hB hB'
  have hZ : ∫ x, ∑ a, ‖Z a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ (K * N) ^ 2 * u2 :=
    (hK ρ B B' hB hB').trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hρ hK0) 2) hu2)
  have hs := Real.smoothTransition.nonneg t
  have hs' := Real.smoothTransition.le_one t
  have hpt : ∀ x, ∑ a, ‖D a x‖ ^ 2 ≤ 3 * (∑ a, ‖X a x‖ ^ 2) +
      (3 * (∑ a, ‖matForm Nm Δ a x‖ ^ 2) + 3 * ∑ a, ‖Z a x‖ ^ 2) := fun x => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h : ‖D a x‖ ≤ ‖X a x‖ + ‖matForm Nm Δ a x‖ + ‖Z a x‖ := by
      rw [hD]
      refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) le_rfl) <;> rw [norm_smul]
      · exact mul_le_of_le_one_left (norm_nonneg _)
          (by rw [Real.norm_of_nonneg (sub_nonneg.2 hs')]; linarith)
      · exact mul_le_of_le_one_left (norm_nonneg _) (by rwa [Real.norm_of_nonneg hs])
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖X a x‖ - ‖matForm Nm Δ a x‖),
      sq_nonneg (‖X a x‖ - ‖Z a x‖), sq_nonneg (‖matForm Nm Δ a x‖ - ‖Z a x‖)]
  have hI := integral_mono (hint (μ := Manifold.frameVolume e.toFun) hDc)
    (((hint hXc).const_mul 3).add
    (((hint (hmc hNc hΔc)).const_mul 3).add ((hint hZc).const_mul 3))) hpt
  simp only [Pi.add_apply] at hI
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul] at hI
  rotate_left
  · exact (hint (hmc hNc hΔc)).const_mul 3
  · exact (hint hZc).const_mul 3
  · exact (hint hXc).const_mul 3
  · exact ((hint (hmc hNc hΔc)).const_mul 3).add ((hint hZc).const_mul 3)
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  change _ ≤ _ * u2
  linarith

omit [T2Space M] [CompactSpace M] in
/-- The gradients of interpolating data in the first frame are continuous on connections. -/
theorem continuous_baseGradient (t : ℝ) {Z : Form M} (hZ : IsConnection Z) (i : Fin 3) :
    Continuous (H.baseGradient t Z i) := by
  obtain ⟨N, hN⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN
  let ρ : P.Element := ⟨H.coeff t, (hN t).1⟩
  have hc : ∀ j, Continuous fun x => ((e.transition e' x).det)⁻¹ * e.transition e' x j i :=
    fun j => ((Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b =>
      (contMDiff_transition e e' a b).continuous)).inv₀ fun x =>
        (det_transition_pos e e' x).ne').mul (contMDiff_transition e e' j i).continuous
  exact (((P.isConnection_gradient π hZ i).1.continuous.const_smul
      (1 - Real.smoothTransition t)).add ((continuous_finsetSum _ fun j _ => (hc j).smul
        (P'.isConnection_gradient π' (isConnection_matForm e e' hZ) j).1.continuous).const_smul
          (Real.smoothTransition t))).add (P.isConnection_gradient ρ hZ i).1.continuous

/-- **Solutions of interpolating data that agree at one time are equal.** -/
theorem eq_of_homotopy_flow_of_eq {A A' : ℝ → Form M} (hA : IsSmoothPath A)
    (hAc : ∀ t, IsConnection (A t))
    (hAf : ∀ t, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t))
    (hA' : IsSmoothPath A') (hA'c : ∀ t, IsConnection (A' t))
    (hA'f : ∀ t, formVelocity A' t =
      matForm (H.frameVelocity t) (A' t) + starCurvature (H.frame t) (A' t) + H.gradient t (A' t))
    {c : ℝ} (hc : A c = A' c) : A = A' :=
  let ⟨_, _, hC⟩ := exists_l2_baseGradient_sub_le H
  eq_of_movingSolution_of_eq (isSmoothFramePath_homotopy H)
    (fun t _ hZ => continuous_baseGradient H t hZ) hC (isMovingSolution_of_flow H hA hAc fun t _ => hAf t)
    (isMovingSolution_of_flow H hA' hA'c fun t _ => hA'f t) hc

end FarTopology.InstantonClosed

end
