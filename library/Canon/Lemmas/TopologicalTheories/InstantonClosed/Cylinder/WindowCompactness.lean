/-
Compactness of the solutions of a moving equation in an order on bounded intervals of time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingRegularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VaryingWeak
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.WeightedIntegral

/-!
# Compactness along a moving equation in an order

Cut off on a short window of time a bounded solution in an order is the Green operator of the
window applied to terms bounded by the right hand side and the solution, and finitely many windows
cover the time.  The Green operators are near operators of finite rank, Lipschitz in time, so a
coefficient vanishing at both ends makes the solution depend compactly on the equation, and so
does the primitive with an integrable weight.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_window_factor`: the solution from the windows.
* `FarTopology.InstantonClosed.Cylinder.isCompactOperator_mulOp_solution`: a vanishing coefficient.
* `FarTopology.InstantonClosed.Cylinder.isCompactOperator_weightedPrimitive_comp`: the
  primitive.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

section Cutoff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The cut-offs in a growing interval tend to one under an integrable weight. -/
theorem tendsto_integral_cutoff {w : ℝ → ℝ} (hwi : Integrable w) :
    (∀ n : ℕ, Integrable fun s => |w s| * |1 - max 0 (min 1 (n + 1 - |s|))|) ∧
      Tendsto (fun n : ℕ => ∫ s, |w s| * |1 - max 0 (min 1 (n + 1 - |s|))|) atTop (𝓝 0) := by
  let χ : ℕ → ℝ → ℝ := fun n s => max 0 (min 1 (n + 1 - |s|))
  have hχ : ∀ n s, |χ n s| ≤ 1 := fun n s => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hle : ∀ n s, |1 - χ n s| ≤ 2 := fun n s =>
    (abs_sub _ _).trans (by rw [abs_one]; linarith [hχ n s])
  have hint : ∀ n, Integrable fun s => |w s| * |1 - χ n s| := fun n =>
    hwi.abs.mul_bdd (c := 2) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun s => by simpa using hle n s)
  refine ⟨hint, ?_⟩
  suffices h : Tendsto (fun n : ℕ => ∫ s, |w s| * |1 - χ n s|) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) by
    simpa using h
  refine tendsto_integral_of_dominated_convergence (fun s => |w s| * 2)
    (fun n => (hint n).aestronglyMeasurable) (hwi.abs.mul_const 2) (fun n =>
      Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left (hle n s) (abs_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|s|⌉₊] with n hn
    have h : |s| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    simp only [χ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self, abs_zero, mul_zero]

/-- The primitive is bounded by the weighted size of the path. -/
theorem norm_weightedPrimitive_le [CompleteSpace H] {w : ℝ → ℝ} (hw : Continuous w)
    (hwi : Integrable w) {P : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hP : ∀ g t, P g t = ∫ s in Iic t, w s • g s) {g : ℝ →ᵇ H} {c : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hc : Integrable fun s => |w s| * c s) (hc0 : ∀ s, 0 ≤ c s) (hg : ∀ s, ‖g s‖ ≤ c s * D) :
    ‖P g‖ ≤ (∫ s, |w s| * c s) * D := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (integral_nonneg fun s =>
    mul_nonneg (abs_nonneg _) (hc0 s)) hD)).2 fun t => ?_
  rw [hP, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_le_integral
    (integrable_weight_smul hw hwi g).norm (Eventually.of_forall fun s => norm_nonneg _)).trans
    (integral_mono (integrable_weight_smul hw hwi g).norm (hc.mul_const D) fun s => ?_))
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg s) (abs_nonneg _)

/-- **The primitive with an integrable weight** is compact after any bounded coefficient, where
every coefficient vanishing at both ends gives a compact term. -/
theorem isCompactOperator_weightedPrimitive_comp [CompleteSpace H] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {V : X →L[ℝ] (ℝ →ᵇ H)}
    (hV : ∀ m : ℝ →ᵇ (H →L[ℝ] H), (∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m t‖ ≤ η) →
      IsCompactOperator (mulOp m ∘L V)) {w : ℝ → ℝ} (hw : Continuous w)
    (hwi : Integrable w) {P : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hP : ∀ g t, P g t = ∫ s in Iic t, w s • g s) (M : ℝ →ᵇ (H →L[ℝ] H)) :
    IsCompactOperator (P ∘L mulOp M ∘L V) := by
  let χ : ℕ → ℝ → ℝ := fun n s => max 0 (min 1 (n + 1 - |s|))
  have hχc : ∀ n, Continuous (χ n) := fun n => by fun_prop
  have hχ : ∀ n s, |χ n s| ≤ 1 := fun n s => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  let F : ℕ → X →L[ℝ] (ℝ →ᵇ H) := fun n =>
    P ∘L mulOp (scalePath (χ n) (hχc n) (hχ n) M) ∘L V
  have hF : ∀ n, IsCompactOperator (F n) := fun n =>
    (hV _ fun η hη =>
      ⟨n + 1, fun t ht => by
        simp only [scalePath_apply, χ]
        rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul, norm_zero]
        exact hη.le⟩).clm_comp P
  obtain ⟨hint, hlim⟩ := tendsto_integral_cutoff hwi
  have h0 : Tendsto (fun n => (∫ s, |w s| * |1 - χ n s|) * (‖M‖ * ‖V‖)) atTop (𝓝 0) := by
    rw [← zero_mul (‖M‖ * ‖V‖)]
    exact hlim.mul_const _
  have hle : ∀ n, ‖F n - P ∘L mulOp M ∘L V‖ ≤
      (∫ s, |w s| * |1 - χ n s|) * (‖M‖ * ‖V‖) := fun n => by
    have hnn : 0 ≤ ∫ s, |w s| * |1 - χ n s| := integral_nonneg fun s => by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    show ‖P (mulOp (scalePath (χ n) (hχc n) (hχ n) M) (V x)) - P (mulOp M (V x))‖ ≤ _
    rw [← map_sub, mul_assoc]
    refine norm_weightedPrimitive_le hw hwi hP (by positivity) (hint n) (fun s => abs_nonneg _)
      fun s => ?_
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, mulOp_apply, scalePath_apply,
      smul_apply]
    rw [← norm_neg, neg_sub]
    nth_rewrite 1 [← one_smul ℝ (M s (V x s))]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((M s).le_opNorm _).trans
      (mul_le_mul (M.norm_coe_le_norm s) (((V x).norm_coe_le_norm s).trans (V.le_opNorm x))
        (norm_nonneg _) (norm_nonneg M))) (abs_nonneg _)
  have hT : Tendsto F atTop (𝓝 (P ∘L mulOp M ∘L V)) :=
    (tendsto_iff_norm_sub_tendsto_zero (E := X →L[ℝ] (ℝ →ᵇ H))).2
      (squeeze_zero (fun n => norm_nonneg (F n - P ∘L mulOp M ∘L V)) hle h0)
  exact isCompactOperator_of_tendsto hT (Eventually.of_forall hF)

end Cutoff

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {R₀ : H →L[ℝ] H}
  {A₁ : ℝ → H →L[ℝ] H} {a : ℝ} {p : ℕ}
  (hi : DenseRange i) (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hA₁c : Continuous A₁) (hA₁ : ∀ t x φ, ⟪A₁ t x, i φ⟫ = ⟪R₀ x, A t φ⟫)
  (hAp : ∀ t, a ≤ t → A t = A a) (hAm : ∀ t, t ≤ -a → A t = A (-a))
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam ρ : κ → ℝ) (R : H →L[ℝ] H)
    (c : ℝ), (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
      (∀ M, ∃ F : Finset κ, ∀ k ∉ F, M ≤ |lam k|) ∧ (∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) ∧
      (∀ k, ρ k ≠ 0) ∧ (∀ k, |ρ k|⁻¹ ≤ c * (1 + |lam k|)) ∧
      ∀ n, ∃ L L' : H →L[ℝ] H, (∀ x, (R ^ n) (L x) = (R₀ ^ n) x) ∧
        ∀ x, (R₀ ^ n) (L' x) = (R ^ n) x)
  (hp : p = 0 ∨ (∃ As, IsOrderPath i A R₀ (p - 1) As) ∧ ∃ As, IsOrderPath i A R₀ p As)
  (hinj : Function.Injective (R₀ ^ p : H →L[ℝ] H))

include hi hsymm hA₁c hA₁ heig hp hinj in
/-- **A window.**  Near each time a cut-off solution in the order is the Green operator of the
window applied to terms of the right hand side and the solution. -/
theorem exists_window_solution_factor (s : ℝ) : ∃ η > 0, ∀ σ ξ d : ℝ → ℝ, Continuous σ →
    (∀ t, |σ t - s| < η) → (∀ t, HasDerivAt ξ (d t) t) → Continuous d →
    ∀ C, (∀ t, |ξ t| ≤ C ∧ |d t| ≤ C) → (∀ t, ξ t ≠ 0 → A t = A (σ t)) →
    ∃ (L' : H →L[ℝ] H) (G U U' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      (∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
        FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
          ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|) ∧
      ∀ f y : ℝ →ᵇ H,
        IsWeakPath i A 0 (fun t => (R₀ ^ p) (f t)) (fun t => (R₀ ^ p) (y t)) →
          ∀ t, ξ t • y t = L' (G (U f + U' y) t) := by
  obtain ⟨κ, b, e, lam, ρ, R, c, hie, hAe, hfin, hρ, hρ0, hc, hL⟩ := heig s
  set c' := 2 * |c| with hc'
  obtain ⟨W, hW, η, hη, hQ⟩ := exists_orderTerm_near (A := fun _ : Unit => A)
    (A₁ := fun _ => A₁) (x₀ := ()) hi (fun _ => hsymm) (hA₁c.comp continuous_snd) (fun _ => hA₁)
    (s := s) hie hρ hρ0 hL (c := c') (by positivity) (hp.imp_right fun h =>
      ⟨h.1.imp' (fun As _ => As) fun As h => ⟨h.1.comp continuous_snd, fun _ => h.2⟩,
        h.2.imp' (fun As _ => As) fun As h => ⟨h.1.comp continuous_snd, fun _ => h.2⟩⟩)
  refine ⟨η, hη, fun σ ξ d hσ hση hξ hd C hC hA => ?_⟩
  classical
  obtain ⟨F, hF⟩ := hfin 1
  set lam' := fun k => if k ∈ F then max 1 |lam k| else lam k with hlam'
  have hgap : ∀ k, (1 : ℝ) ≤ |lam' k| := fun k => by
    simp only [hlam']
    split_ifs with hk
    exacts [(le_max_left _ _).trans (le_abs_self _), hF k hk]
  have hfin' : ∀ M, ∃ K : Finset κ, ∀ k ∉ K, M ≤ |lam' k| := fun M => by
    obtain ⟨K, hK⟩ := hfin M
    refine ⟨K ∪ F, fun k hk => ?_⟩
    rw [Finset.notMem_union] at hk
    simpa only [hlam', if_neg hk.2] using hK k hk.1
  have hsc : ∀ k, |ρ k|⁻¹ ≤ c' * |lam' k| := fun k => by
    refine (hc k).trans ?_
    have h1 : |lam k| ≤ |lam' k| := by
      simp only [hlam']
      split_ifs
      exacts [(le_max_right 1 _).trans (le_abs_self _), le_rfl]
    calc c * (1 + |lam k|) ≤ |c| * (|lam' k| + |lam' k|) :=
          mul_le_mul (le_abs_self c) (add_le_add (hgap k) h1) (by positivity) (abs_nonneg c)
      _ = _ := by rw [hc']; ring
  obtain ⟨Q, hQs, hk⟩ := hQ () (mem_of_mem_nhds hW) σ hσ hση lam' hsc
  obtain ⟨G, hG, hGu, hlow⟩ := exists_varyingGreen hQs (by norm_num) one_pos hgap hfin'
  obtain ⟨L, L', hLp, hLp'⟩ := hL p
  have hLid : ∀ x, L' (L x) = x := fun x => hinj (by rw [hLp', hLp])
  set P : H →L[ℝ] H :=
    ∑ k ∈ F, ((lam' k - lam k) • innerSL ℝ (b k)).smulRight (b k) with hP
  have hK : ∀ k x, ⟪b k, P x⟫ = (lam' k - lam k) * ⟪b k, x⟫ := fun k x => by
    rw [hP]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, inner_sum, inner_smul_right, smul_eq_mul,
      orthonormal_iff_ite.1 b.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hk'
    · ring
    · simp [hlam', hk']
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  set sc := fun (χ : ℝ → ℝ) hχ hb (T : H →L[ℝ] H) =>
    mulOp (scalePath χ hχ (C := C) hb (BoundedContinuousFunction.const ℝ T)) with hsc'
  set U := sc ξ hξc (fun t => (hC t).1) L
  set U' := sc d hd (fun t => (hC t).2) L + sc ξ hξc (fun t => (hC t).1) (P ∘L L)
  refine ⟨L', G, U, U', hlow, fun f y hy => ?_⟩
  have hz : sc ξ hξc (fun t => (hC t).1) L y = G (U f + U' y) := by
    refine sub_eq_zero.1 (hGu _ fun k t => ?_)
    have h := (hξ t).mul (hy (e k) t)
    simp only [hie, real_inner_comm (b k), ← hLp, inner_pow_of_diag hρ] at h
    have h2 := hG (U f + U' y) k t
    simp only [hsc', mulOp_apply, scalePath_apply, BoundedContinuousFunction.const_apply,
      smul_apply, inner_smul_right, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      inner_sub_right]
    have hfun : (fun r => ξ r * ⟪b k, L (y r)⟫) =
        fun r => (ρ k ^ p)⁻¹ * (ξ r * (ρ k ^ p * ⟪b k, L (y r)⟫)) := funext fun r => by
      field_simp [pow_ne_zero p (hρ0 k)]
    refine ((h.const_mul (ρ k ^ p)⁻¹).congr_of_eventuallyEq (.of_eq hfun)).sub h2
      |>.congr_deriv (mul_left_cancel₀ (pow_ne_zero p (hρ0 k)) ?_)
    rw [mul_sub, mul_inv_cancel_left₀ (pow_ne_zero p (hρ0 k))]
    simp only [U, U', hsc', BoundedContinuousFunction.coe_add, Pi.add_apply, mulOp_apply,
      scalePath_apply, BoundedContinuousFunction.const_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Pi.zero_apply, zero_apply, inner_zero_right,
      inner_add_right, inner_smul_right, hK, mul_sub, sub_zero]
    rcases eq_or_ne (ξ t) 0 with h0 | h0
    · rw [h0]
      ring
    · have hk' := hk t k (L (y t))
      simp only [LinearMap.sub_apply, inner_sub_left, hAe, real_inner_smul_left,
        inner_pow_of_diag hρ] at hk'
      rw [hA t h0, real_inner_comm (A (σ t) (e k))]
      linear_combination ξ t * hk'
  intro t
  have h := congrArg L' (DFunLike.congr_fun hz t)
  simpa [hsc', map_smul, hLid] using h

include hi hsymm hA₁c hA₁ hAp hAm heig hp hinj in
/-- **The solution from finitely many windows.** -/
theorem exists_window_factor :
    ∃ (J : ℕ) (L' : Fin J → H →L[ℝ] H) (G U U' : Fin J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      (∀ j, ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
        FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G j - G₀‖ ≤ δ ∧
          ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|) ∧
      ∀ f y : ℝ →ᵇ H,
        IsWeakPath i A 0 (fun t => (R₀ ^ p) (f t)) (fun t => (R₀ ^ p) (y t)) →
          y = ∑ j, mulOp (BoundedContinuousFunction.const ℝ (L' j)) (G j (U j f + U' j y)) := by
  choose η hη hwin using exists_window_solution_factor hi hsymm hA₁c hA₁ heig hp hinj
  obtain ⟨J, s, σ, ξ, d, C, hσ, hση, hξ, hd, hC, hone, hmem⟩ := exists_timePartition a hη
  choose L' G U U' hlow heq using fun j =>
    hwin (s j) (σ j) (ξ j) (d j) (hσ j) (hση j) (hξ j) (hd j) C (hC j) fun t ht => by
      rcases hmem j t ht with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h]
      · rw [hAp t h, hAp _ h']
      · rw [hAm t h, hAm _ h']
  refine ⟨J, L', G, U, U', hlow, fun f y hy => BoundedContinuousFunction.ext fun t => ?_⟩
  simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply, mulOp_apply,
    BoundedContinuousFunction.const_apply, ← heq _ f y hy, ← Finset.sum_smul, hone, one_smul]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V f : X →L[ℝ] (ℝ →ᵇ H)}
  (hV : ∀ x, IsWeakPath i A 0 (fun t => (R₀ ^ p) (f x t)) fun t => (R₀ ^ p) (V x t))

include hi hsymm hA₁c hA₁ hAp hAm heig hp hinj hV in
/-- **A coefficient vanishing at both ends** makes the solution a compact term. -/
theorem isCompactOperator_mulOp_solution (m : ℝ →ᵇ (H →L[ℝ] H))
    (hm : ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m t‖ ≤ η) : IsCompactOperator (mulOp m ∘L V) := by
  obtain ⟨J, L', G, U, U', hlow, heq⟩ :=
    exists_window_factor hi hsymm hA₁c hA₁ hAp hAm heig hp hinj
  let m' : Fin J → ℝ →ᵇ (H →L[ℝ] H) := fun j =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => m t ∘L L' j)
      (m.continuous.clm_comp continuous_const) (‖m‖ * ‖L' j‖) fun t =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (m.norm_coe_le_norm t) (norm_nonneg _))
  have hm' : ∀ j, ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m' j t‖ ≤ η := fun j η hη => by
    obtain ⟨b, hb⟩ := hm (η / (‖L' j‖ + 1)) (by positivity)
    refine ⟨b, fun t ht => (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h : ∀ s : Finset (Fin J), IsCompactOperator (⇑(∑ j ∈ s,
      mulOp (m' j) ∘L G j ∘L (U j ∘L f + U' j ∘L V))) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isCompactOperator_zero
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact ((isCompactOperator_mulOp_comp (hlow j) (m' j) (hm' j)).comp_clm _).add ih
  refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_)) (h Finset.univ)
  simp only [ContinuousLinearMap.comp_apply, sum_apply, add_apply]
  conv_lhs => rw [heq (f x) (V x) (hV x), map_sum]
  exact Finset.sum_congr rfl fun j _ => BoundedContinuousFunction.ext fun t => rfl

end FarTopology.InstantonClosed.Cylinder

end
