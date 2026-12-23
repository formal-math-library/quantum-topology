/-
Annihilators of the range and of the coefficient directions along a contraction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionTails

/-!
# Annihilators along a contraction

At one parameter the gradients of a contraction have a chain rule and are Lipschitz in square
mean, so a solution irreducible at one time is irreducible at all times.  A decaying section
orthogonal to its range and to the directions `χ(t) grad_i`, `χ` supported in the window
`|t| < T + 1` of the extra coefficients, thus vanishes in the window, and outside it solves the
adjoint equation of the trajectories, so vanishes.

* `FarTopology.InstantonClosed.hasChainRule_contractionGradient`: the chain rule.
* `FarTopology.InstantonClosed.isIrreducible_of_contraction_solution`: irreducibility spreads.
* `FarTopology.InstantonClosed.contraction_eq_zero_of_orthogonal_gradients`: the vanishing.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace Matrix
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The derivative of the gradient of interpolating data in the first frame along a path. -/
theorem hasDerivAt_baseGradient_path (H : Homotopy P π P' π') (t : ℝ) {C : ℝ → Form M}
    (hC : IsSmoothPath C) (hCc : ∀ s, IsConnection (C s)) (s : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun r => H.baseGradient t (C r) a x)
      (baseGradientDeriv H t (C s) (formVelocity C s) a x) s := by
  have hC₂ : IsSmoothPath fun r => matForm (e.transition e') (C r) := isSmoothPath_matForm
    (fun i j => (contMDiff_transition e e' i j).comp contMDiff_snd) hC
  have h2 := fun b => hasDerivAt_gradient_path (P := P') (π := π') hC₂
    (fun r => isConnection_matForm e e' (hCc r)) s b x
  simp only [Cylinder.formVelocity_matForm _ hC] at h2
  exact ((((hasDerivAt_gradient_path (P := P) (π := π) hC hCc s a x).const_smul
    (1 - Real.smoothTransition t)).fun_add ((HasDerivAt.fun_sum
      (u := (Finset.univ : Finset (Fin 3))) fun l _ =>
        (h2 l).const_smul ((((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ) a l)).const_smul
          (Real.smoothTransition t))).fun_add
            (hasDerivAt_gradient_path (P := P) (π := coeffPath H t) hC hCc s a x))

omit [CompactSpace M] in
/-- For constant data the linearisation is that of the trajectories. -/
theorem pathLinearization_const (A : ℝ → Form M) (u : PairPath M) :
    pathLinearization e (fun _ => e) (fun _ => P.gradient π) A u =
      linearizedOperator P π A u := by
  funext t
  have hg : pathGradient e (fun _ => e) (fun _ => P.gradient π) t = P.gradient π := by
    funext B a x
    simp [pathGradient, transition_self_eq_one, matForm_one]
  simp only [pathLinearization, linearizedOperator, pathOperatorAt, hessian, hg, pathVelocity_const,
    matForm_zero, Matrix.trace_zero, zero_smul, add_zero]
  rfl

variable (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {r : ℝ}
  {ρ : ℝ → P.Element}

/-- **The chain rule of the gradients of a contraction** at one parameter. -/
theorem hasChainRule_contractionGradient (hρ : ∀ t, c r t = (ρ t).1)
    (F : ℝ → OrientedFrame o) :
    Cylinder.HasChainRule e F (contractionGradient H K T c r) := by
  refine Cylinder.hasChainRule_of_hasDerivAt fun t => ?_
  obtain ⟨D, hD⟩ : ∃ D : Form M → Form M → Form M, ∀ C : ℝ → Form M, IsSmoothPath C →
      (∀ s, IsConnection (C s)) → ∀ s a x, HasDerivAt (fun q => concatGradient H K T t (C q) a x)
        (D (C s) (formVelocity C s) a x) s := by
    by_cases ht : t ≤ 0
    · refine ⟨baseGradientDeriv H (t + T), fun C hC hCc s a x => ?_⟩
      simpa only [concatGradient, if_pos ht] using
        hasDerivAt_baseGradient_path H (t + T) hC hCc s a x
    · refine ⟨fun B b => matForm
        (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ) (baseGradientDeriv K (t - T)
          (matForm (e.transition e') B) (matForm (e.transition e') b)), fun C hC hCc s a x => ?_⟩
      have hC₂ : IsSmoothPath fun q => matForm (e.transition e') (C q) := isSmoothPath_matForm
        (fun i j => (contMDiff_transition e e' i j).comp contMDiff_snd) hC
      have h := fun l => hasDerivAt_baseGradient_path K (t - T) hC₂
        (fun q => isConnection_matForm e e' (hCc q)) s l x
      simp only [Cylinder.formVelocity_matForm _ hC] at h
      simp only [concatGradient, if_neg ht, matForm]
      exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun l _ =>
          (h l).const_smul ((((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ) a l)
  refine ⟨fun B b => (1 - contractionStep r) • D B b + contractionStep r • P.gradientDeriv π B b +
    P.gradientDeriv (ρ t) B b, fun C hC hCc s a x => ?_⟩
  refine ((((hD C hC hCc s a x).const_smul (1 - contractionStep r)).fun_add
    ((hasDerivAt_gradient_path (P := P) (π := π) hC hCc s a x).const_smul
      (contractionStep r))).fun_add
        (hasDerivAt_gradient_path (P := P) (π := ρ t) hC hCc s a x)).congr_of_eventuallyEq
          (.of_forall fun q => ?_)
  simp only [contractionGradient, Pi.add_apply, Pi.smul_apply, hρ]
  rfl

omit [CompactSpace M] in
/-- The gradients of a contraction are continuous on connections. -/
theorem continuous_contractionGradient (hρ : ∀ t, c r t = (ρ t).1) (t : ℝ) {B : Form M}
    (hB : IsConnection B) (i : Fin 3) : Continuous (contractionGradient H K T c r t B i) := by
  have hconc : Continuous (concatGradient H K T t B i) := by
    by_cases ht : t ≤ 0
    · simpa only [concatGradient, if_pos ht] using continuous_baseGradient H (t + T) hB i
    · simp only [concatGradient, if_neg ht]
      exact continuous_finsetSum _ fun l _ =>
        ((contMDiff_inv_det_transpose e e' i l).continuous).smul
          (continuous_baseGradient K (t - T) (isConnection_matForm e e' hB) l)
  show Continuous fun x => (1 - contractionStep r) • concatGradient H K T t B i x +
    contractionStep r • P.gradient π B i x + ∑' j, c r t j • P.grad j B i x
  simp only [hρ]
  exact ((hconc.const_smul (1 - contractionStep r)).add
    ((P.isConnection_gradient π hB i).1.continuous.const_smul (contractionStep r))).add
      (P.isConnection_gradient (ρ t) hB i).1.continuous

/-- **The gradients of a contraction are Lipschitz in square mean** at one parameter, for bounded
extra coefficients. -/
theorem exists_l2_contractionGradient_sub_le (hρ : ∀ t, c r t = (ρ t).1) {N : ℝ}
    (hN : ∀ t, P.norm (ρ t) ≤ N) : ∃ C : ℝ, ∀ t B B', IsConnection B → IsConnection B' →
      l2Inner e (contractionGradient H K T c r t B - contractionGradient H K T c r t B')
        (contractionGradient H K T c r t B - contractionGradient H K T c r t B') ≤
          C * l2Inner e (B - B') (B - B') := by
  obtain ⟨C₀, hC₀, hH⟩ := exists_l2_baseGradient_sub_le H
  obtain ⟨C₁, hC₁, hK⟩ := exists_l2_baseGradient_sub_le K
  obtain ⟨D₁, hD₁, hN₁⟩ := exists_l2Inner_matForm_le e' e
    fun a b => (contMDiff_inv_det_transpose e e' a b).continuous
  obtain ⟨D₂, hD₂, hT₂⟩ := exists_l2Inner_matForm_le e e'
    fun a b => (contMDiff_transition e e' a b).continuous
  obtain ⟨L, hL0, hL⟩ := exists_l2_lipschitz P
  set Cc := C₀ + D₁ * (C₁ * D₂)
  refine ⟨4 * Cc + 4 * (L * P.norm π) ^ 2 + 2 * (L * N) ^ 2, fun t B B' hB hB' => ?_⟩
  set u := B - B'
  have huc : ∀ i, Continuous (u i) := fun i => (hB i).1.continuous.sub (hB' i).1.continuous
  have hu0 := l2Inner_self_nonneg (e := e) u
  set X := concatGradient H K T t B - concatGradient H K T t B'
  have hX : l2Inner e X X ≤ Cc * l2Inner e u u := by
    by_cases ht : t ≤ 0
    · simp only [X, concatGradient, if_pos ht]
      exact (hH (t + T) B B' hB hB').trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hu0)
    · have hsub : ∀ (S : M → Matrix (Fin 3) (Fin 3) ℝ) (p q : Form M),
          matForm S p - matForm S q = matForm S (p - q) := fun S p q => by
        funext i x
        simp [matForm, smul_sub, Finset.sum_sub_distrib]
      simp only [X, concatGradient, if_neg ht, hsub]
      refine (hN₁ _ fun i => (continuous_baseGradient K (t - T) (isConnection_matForm e e' hB)
        i).sub (continuous_baseGradient K (t - T) (isConnection_matForm e e' hB') i)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hu0)
      rw [mul_assoc D₁, mul_assoc C₁]
      refine mul_le_mul_of_nonneg_left ((hK (t - T) _ _ (isConnection_matForm e e' hB)
        (isConnection_matForm e e' hB')).trans (mul_le_mul_of_nonneg_left ?_ hC₁)) hD₁
      rw [hsub]
      exact hT₂ u huc
  have hl2 : ∀ p : Form M, l2Inner e p p =
      ∫ x, ∑ i, ‖p i x‖ ^ 2 ∂Manifold.frameVolume e.toFun := fun p => by
    simp [l2Inner]
  have hgr : ∀ σ : P.Element, l2Inner e (P.gradient σ B - P.gradient σ B')
      (P.gradient σ B - P.gradient σ B') ≤ (L * P.norm σ) ^ 2 * l2Inner e u u := fun σ => by
    simp only [hl2]
    exact hL σ B B' hB hB'
  set Y := P.gradient π B - P.gradient π B'
  set Z := P.gradient (ρ t) B - P.gradient (ρ t) B'
  have hYc : ∀ i, Continuous (Y i) := fun i =>
    (P.isConnection_gradient π hB i).1.continuous.sub
      (P.isConnection_gradient π hB' i).1.continuous
  have hZc : ∀ i, Continuous (Z i) := fun i =>
    (P.isConnection_gradient (ρ t) hB i).1.continuous.sub
      (P.isConnection_gradient (ρ t) hB' i).1.continuous
  have hsum : ∀ A : Form M, contractionGradient H K T c r t A =
      (1 - contractionStep r) • concatGradient H K T t A + contractionStep r • P.gradient π A +
        P.gradient (ρ t) A := fun A => by
    simp only [contractionGradient, hρ]
    rfl
  have hd : contractionGradient H K T c r t B - contractionGradient H K T c r t B' =
      ((1 - contractionStep r) • X + contractionStep r • Y) + Z := by
    simp only [hsum, X, Y, Z, smul_sub]
    abel
  have hXc : ∀ i, Continuous (X i) := fun i => by
    by_cases ht : t ≤ 0
    · simp only [X, concatGradient, if_pos ht]
      exact (continuous_baseGradient H (t + T) hB i).sub (continuous_baseGradient H (t + T) hB' i)
    · simp only [X, concatGradient, if_neg ht, Pi.sub_apply]
      exact (continuous_finsetSum _ fun l _ =>
        (contMDiff_inv_det_transpose e e' i l).continuous.smul
          (continuous_baseGradient K (t - T) (isConnection_matForm e e' hB) l)).sub
        (continuous_finsetSum _ fun l _ =>
          (contMDiff_inv_det_transpose e e' i l).continuous.smul
            (continuous_baseGradient K (t - T) (isConnection_matForm e e' hB') l))
  have hs := Real.smoothTransition.nonneg (2 * r - 1 / 2)
  have hs' := Real.smoothTransition.le_one (2 * r - 1 / 2)
  have hsm : ∀ (q : ℝ) (y : Form M), 0 ≤ q → q ≤ 1 →
      l2Inner e (q • y) (q • y) ≤ l2Inner e y y := fun q y hq hq1 => by
    simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← Finset.mul_sum, integral_const_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (l2Inner_self_nonneg (e := e) y) (mul_le_one₀ hq1 hq hq1)
  have h1 := hsm (1 - contractionStep r) X (sub_nonneg.2 hs')
    (sub_le_self _ hs)
  have h2 := hsm (contractionStep r) Y hs hs'
  have h12c : ∀ i, Continuous (((1 - contractionStep r) • X + contractionStep r • Y) i) := fun i =>
    show Continuous ((1 - contractionStep r) • X i + contractionStep r • Y i) from
      ((hXc i).const_smul (1 - contractionStep r)).add ((hYc i).const_smul (contractionStep r))
  have ha := l2Inner_add_self_le (e := e) h12c hZc
  have hb := l2Inner_add_self_le (e := e) (y := (1 - contractionStep r) • X)
    (z := contractionStep r • Y) (fun i => (hXc i).const_smul (1 - contractionStep r))
    fun i => (hYc i).const_smul (contractionStep r)
  have hρ0 : 0 ≤ P.norm (ρ t) :=
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hZ := (hgr (ρ t)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hN t) hL0) 2) hu0)
  rw [hd]
  linarith [hgr π]

variable [T2Space M] {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F r t) x a b)
  (hFe : ∀ r t, T + 1 ≤ |t| → F r t = e) (hρ : ∀ t, c r t = (ρ t).1)
  {N : ℝ} (hN : ∀ t, P.norm (ρ t) ≤ N) {α β : Form M} {A : ℝ → Form M}
  (hA : IsPathSolution e (F r) (contractionGradient H K T c r) α β A)

include hF hFe hρ hN hA in
/-- **Irreducibility spreads along a solution of the contraction.** -/
theorem isIrreducible_of_contraction_solution (hα : IsConnection α) (hβ : IsConnection β)
    {t₀ : ℝ} (hirr : IsIrreducible (F r t₀) (A t₀)) (t : ℝ) : IsIrreducible (F r t) (A t) := by
  intro k hk hfix
  refine hirr k hk ?_
  have hsol : ∀ {α β : Form M} {Z : ℝ → Form M},
      IsPathSolution e (F r) (contractionGradient H K T c r) α β Z →
        IsMovingSolution e (F r) (contractionGradient H K T c r) Z := fun h =>
    isMovingSolution_of_pathField (isSmoothFramePath_of_smooth hF) h.2.1 h.1
      fun s => funext fun a => funext fun x => h.2.2.1 s a x
  have hk' := isPathSolution_gaugeTransform hF (hFe r) hk
    (fun s B hB => contractionGradient_gaugeTransform H K T c hk r s hB) hα hβ hA
  obtain ⟨C, hC⟩ := exists_l2_contractionGradient_sub_le (T := T) H K hρ hN
  exact congrFun (eq_of_movingSolution_of_eq (isSmoothFramePath_of_smooth hF)
    (fun s _ hB => continuous_contractionGradient H K hρ s hB) hC (hsol hk') (hsol hA) hfix) t₀

omit H K hF hρ hN hA in
/-- **Annihilators along a contraction vanish.**  A decaying section orthogonal to the range at a
solution irreducible at one time and to the coefficient directions of the window vanishes. -/
theorem contraction_eq_zero_of_orthogonal_gradients [PreconnectedSpace M]
    {P : PerturbationSpace e} {π : P.Element} (H : Homotopy P.toPerturbationFamily π P' π')
    (K : Homotopy P' π' P.toPerturbationFamily π) {ρ : ℝ → P.Element} (hT : 0 ≤ T)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F r t) x a b)
    (hFe : ∀ r t, T + 1 ≤ |t| → F r t = e) (hc : ∀ r t, T + 1 ≤ |t| → c r t = 0)
    (hρ : ∀ t, c r t = (ρ t).1) {N : ℝ} (hN : ∀ t, P.norm (ρ t) ≤ N)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hA : IsPathSolution e (F r) (contractionGradient H K T c r) α β A)
    (hirr : ∃ t, IsIrreducible (F r t) (A t))
    {w : PairPath M} (hw : w ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (pathLinearization e (F r) (contractionGradient H K T c r) A u t) (w t) x
        ∂Manifold.frameVolume e.toFun = 0)
    (hcoeff : ∀ (i : ℕ) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Ioo (-(T + 1)) (T + 1) →
      ∫ t, χ t * l2Inner e
        (matForm (fun x => (e.transition (F r t) x).det • (e.transition (F r t) x).transpose⁻¹)
          (P.grad i (matForm (fun x => (e.transition (F r t) x)⁻¹) (A t)))) (w t).2 = 0) :
    w = 0 := by
  have hgd := hasChainRule_contractionGradient (T := T) H K hρ (F r)
  have hgc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      contractionGradient H K T c r t (gaugeTransform e g B) =
        fun a x => star (g x) * contractionGradient H K T c r t B a x * g x :=
    fun _ hg t _ hB => contractionGradient_gaugeTransform H K T c hg r t hB
  have hR₀ : (0 : ℝ) ≤ T + 1 := by linarith
  have hleft : ∀ t ≤ -(T + 1), F r t = F r (-(T + 1)) := fun t ht => by
    rw [hFe r t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe r _ (by rw [abs_neg, abs_of_nonneg hR₀])]
  have hright : ∀ t, T + 1 ≤ t → F r t = F r (T + 1) := fun t ht => by
    rw [hFe r t (ht.trans (le_abs_self t)), hFe r _ (le_abs_self _)]
  have hw0 := Cylinder.path_fst_eq_zero_of_orthogonal hF hgd hgc hR₀ hleft hright hA hw horth
  obtain ⟨t₁, ht₁⟩ := hirr
  -- the window
  have hwin : ∀ t ∈ Ioo (-(T + 1)) (T + 1), (w t).2 = 0 := fun t ht =>
    path_form_eq_zero_of_orthogonal_gradients hF hgd hgc hR₀ hleft hright hA hw horth isOpen_Ioo
      hcoeff ht (isIrreducible_of_contraction_solution H K hF hFe hρ hN hA hα hβ ht₁ t)
  have hbd : ∀ t, |t| ≤ T + 1 → (w t).2 = 0 := fun t ht => by
    funext a x
    obtain ⟨-, hb, -⟩ := id hw
    have hcont : Continuous fun s => (w s).2 a x :=
      (hb a).continuous.comp (continuous_id.prodMk continuous_const)
    have hcl : closure (Ioo (-(T + 1)) (T + 1)) ⊆ {s | (w s).2 a x = 0} :=
      closure_minimal (fun s hs => by simp [hwin s hs]) (isClosed_eq hcont continuous_const)
    rw [closure_Ioo (by linarith)] at hcl
    exact hcl (abs_le.1 ht)
  -- outside the window the equation is that of the trajectories
  have horth₀ : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (pathLinearization e (fun _ => e) (fun _ => P.gradient π) A u t)
        (w t) x ∂Manifold.frameVolume e.toFun = 0 := fun u hu => by
    rw [← horth u hu]
    refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [pairInner, hw0 t x, inner_zero_right, zero_add]
    rcases le_or_gt |t| (T + 1) with ht | ht
    · simp [hbd t ht]
    · rw [← parametrisedLinearization_zero F (contractionGradient H K T c) r A u,
        parametrisedLinearization_of_lt H K hT hFe hc r A 0 u ht, pathLinearization_const]
  refine path_eq_zero_of_orthogonal_forms_of_eq_zero
    (fun a b => (contMDiff_transition e e a b).comp contMDiff_snd) hA.2.1 hA.1 hw hw0 horth₀
    (D := fun t b => P.gradientDeriv π (A t) b)
    (fun t b hb a x => ?_) (fun t b hb => isConnection_gradientDeriv _ π (hA.1 t) hb)
    (fun b hb a => continuous_gradientDeriv_path P.toPerturbationFamily continuous_const hA.2.1
      hA.1 hb a)
    (fun t y z hy hz => l2Inner_gradientDeriv_comm _ π (hA.1 t) hy hz) (fun a b => ?_)
    (hbd 0 (by simpa using hR₀))
  · simpa only [show matForm (e.transition e) (A t) = A t by
      rw [transition_self_eq_one, matForm_one]] using
      hasDerivAt_gradient_zero P.toPerturbationFamily π (hA.1 t) hb a x
  · obtain ⟨L, -, hL⟩ := exists_l2_gradientDeriv_le P.toPerturbationFamily
    refine ⟨(L * P.norm π) ^ 2, fun t _ y hy => ?_⟩
    simp only [l2Inner, real_inner_self_eq_norm_sq]
    exact hL π (A t) y (hA.1 t) hy

end FarTopology.InstantonClosed

end
