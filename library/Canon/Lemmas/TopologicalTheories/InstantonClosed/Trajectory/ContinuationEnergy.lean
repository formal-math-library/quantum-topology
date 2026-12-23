/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Energy

/-!
# The energy of a solution of interpolating data

In any two frames the Hodge star of the curvature changes by the cofactors, so the Chern-Simons
functional does not depend on the frame.  In the components `B` of the first frame the velocity of
a solution is, in each metric, the curvature of `B` with a perturbation that is bounded for all
connections.  So between the times `0` and `1` the functional rises by at most a constant less a
multiple of the energy, and outside it does not rise.

## Main results

* `FarTopology.InstantonClosed.starCurvature_matForm_transition`: the curvature in another frame.
* `FarTopology.InstantonClosed.chernSimons_matForm`: the functional in another frame.
* `FarTopology.InstantonClosed.exists_energy_le`: the bound of the energy and of the rise.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- The determinant times the inverse transpose is the matrix of cofactors. -/
theorem det_smul_inv_transpose_apply {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : T.det ≠ 0)
    (a b : Fin 3) : (T.det • Tᵀ⁻¹) a b =
      T (a + 1) (b + 1) * T (a + 2) (b + 2) - T (a + 1) (b + 2) * T (a + 2) (b + 1) := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul,
    smul_smul, mul_inv_cancel₀ hT, one_smul, Matrix.transpose_apply, Matrix.adjugate_fin_three]
  fin_cases a <;> fin_cases b <;> simp [Fin.isValue] <;> ring

/-- **A matrix acts on antisymmetric arrays by its cofactors.** -/
theorem sum_mul_mul_smul_eq_cofactor {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : T.det ≠ 0) (X : Fin 3 → Fin 3 → V)
    (hd : ∀ k, X k k = 0) (hX : ∀ k l, X k l = -X l k) (a : Fin 3) :
    ∑ k, ∑ l, (T (a + 1) k * T (a + 2) l) • X k l =
      ∑ b, (T.det • Tᵀ⁻¹) a b • X (b + 1) (b + 2) := by
  simp only [Fin.sum_univ_three, Fin.isValue, det_smul_inv_transpose_apply hT, hd, smul_zero,
    zero_add]
  simp only [Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hX 1 0, hX 2 1, hX 0 2]
  module

/-- A matrix and its cofactors pair to the determinant. -/
theorem sum_inner_matForm_cofactor {X : Type*} {T : X → Matrix (Fin 3) (Fin 3) ℝ}
    (A Y : Form X) (x : X) (hT : (T x).det ≠ 0) :
    ∑ a, ⟪matForm T A a x, matForm (fun y => (T y).det • (T y)ᵀ⁻¹) Y a x⟫ =
      (T x).det * ∑ a, ⟪A a x, Y a x⟫ := by
  have horth : ∀ k l, ∑ a, T x a k * ((T x).det • (T x)ᵀ⁻¹) a l =
      if k = l then (T x).det else 0 := by
    intro k l
    have h : (T x)ᵀ * ((T x).det • (T x)ᵀ⁻¹) = (T x).det • 1 := by
      rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact hT.isUnit)]
    simpa [Matrix.mul_apply, Matrix.one_apply, Finset.mul_sum, mul_ite] using
      congrFun (congrFun h k) l
  have key : ∀ U W : Fin 3 → Fin 3 → ℝ, ∀ c : ℝ,
      (∀ k l, ∑ a, U a k * W a l = if k = l then c else 0) →
        ∑ a, ⟪∑ k, U a k • A k x, ∑ l, W a l • Y l x⟫ = c * ∑ k, ⟪A k x, Y k x⟫ := by
    intro U W c hUW
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, mul_comm (W _ k), hUW]
  exact key _ _ _ horth

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **The curvature in another frame.** -/
theorem starCurvature_matForm_transition (e e' : OrientedFrame o) {A : Form M}
    (hA : IsConnection A) :
    starCurvature e' (matForm (e.transition e') A) =
      matForm (fun x => (e.transition e' x).det • (e.transition e' x)ᵀ⁻¹)
        (starCurvature e A) := by
  funext a x
  simp only [starCurvature]
  rw [exteriorDeriv_matForm e e' (fun l => (hA l).1), lie_matForm, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add]
  rw [sum_mul_mul_smul_eq_cofactor (det_transition_pos e e' x).ne' _ (fun k => ?_)
    (fun k l => ?_) a]
  · rfl
  · simp [structureFunction_swap_self e k, Ring.lie_def]
  · simp only [fun m => structureFunction_swap e k l m x, neg_smul, Finset.sum_neg_distrib,
      Ring.lie_def]
    abel

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- **The Chern-Simons functional does not depend on the frame.** -/
theorem chernSimons_matForm (e e' : OrientedFrame o) {A : Form M} (hA : IsConnection A) :
    chernSimons e' (matForm (e.transition e') A) = chernSimons e A := by
  unfold chernSimons l2Inner
  refine congrArg (fun r : ℝ => -(1 / (4 * Real.pi ^ 2)) * r) ?_
  rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame e'.isFrame]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hdet := det_transition_pos e e' x
  set Y : Form M := starCurvature e A - (1 / 3 : ℝ) • fun a x => ⁅A (a + 1) x, A (a + 2) x⁆
  have hY : ∀ a, (starCurvature e' (matForm (e.transition e') A) - (1 / 3 : ℝ) • fun a x =>
      ⁅matForm (e.transition e') A (a + 1) x, matForm (e.transition e') A (a + 2) x⁆) a x =
        matForm (fun x => (e.transition e' x).det • (e.transition e' x)ᵀ⁻¹) Y a x := fun a => by
    simp only [Pi.sub_apply, Pi.smul_apply, starCurvature_matForm_transition e e' hA]
    rw [lie_matForm, sum_mul_mul_smul_eq_cofactor hdet.ne' _ (fun k => ?_) (fun k l => ?_) a]
    · simp only [Y, matForm, Pi.sub_apply, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib,
        Finset.smul_sum, smul_comm (1 / 3 : ℝ)]
    · simp [Ring.lie_def]
    · simp [Ring.lie_def]
  simp only [hY, sum_inner_matForm_cofactor A Y x hdet.ne', Manifold.frameRatio,
    ← transition_eq_frameMatrix, abs_of_pos hdet, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hdet.ne', one_mul]

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] [CompactSpace M] in
/-- The matrices from the moving frame back to the first are smooth in time and point. -/
theorem contMDiff_transition_from_frame (a b : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => (H.frame p.1).transition e p.2 a b := by
  have hs : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => H.matrix p.1 p.2 a b := fun a b => H.smooth_frame a b
  have hdet : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => (H.matrix p.1 p.2).det := by
    simp only [Matrix.det_fin_three]
    exact ((((((hs 0 0).mul (hs 1 1)).mul (hs 2 2)).sub (((hs 0 0).mul (hs 1 2)).mul (hs 2 1))).sub
      (((hs 0 1).mul (hs 1 0)).mul (hs 2 2))).add (((hs 0 1).mul (hs 1 2)).mul (hs 2 0))).add
      (((hs 0 2).mul (hs 1 0)).mul (hs 2 1)) |>.sub (((hs 0 2).mul (hs 1 1)).mul (hs 2 0))
  have h : (fun p : ℝ × M => (H.frame p.1).transition e p.2 a b) = fun p : ℝ × M =>
      ((H.matrix p.1 p.2).det)⁻¹ * (H.matrix p.1 p.2 (b + 1) (a + 1) *
        H.matrix p.1 p.2 (b + 2) (a + 2) - H.matrix p.1 p.2 (b + 1) (a + 2) *
          H.matrix p.1 p.2 (b + 2) (a + 1)) := by
    funext p
    have hne := (det_transition_pos e (H.frame p.1) p.2).ne'
    rw [Homotopy.matrix, ← det_smul_inv_transpose_apply hne, ← Matrix.transpose_nonsing_inv,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne,
      one_mul, congrFun (inv_transition e (H.frame p.1)) p.2]
  rw [h]
  exact (hdet.inv₀ fun p => (det_transition_pos e (H.frame p.1) p.2).ne').mul
    (((hs _ _).mul (hs _ _)).sub ((hs _ _).mul (hs _ _)))

omit [T2Space M] in
/-- The gradient of interpolating data in the first frame is bounded for all times and
connections. -/
theorem exists_norm_baseGradient_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t B, IsConnection B → ∀ a x, ‖H.baseGradient t B a x‖ ≤ K := by
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  obtain ⟨K', hK'⟩ := P'.exists_norm_gradient_le
  obtain ⟨N, hN⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN
  choose D hD using fun a b => isCompact_univ.exists_bound_of_continuousOn
    ((((Manifold.contMDiff_frameMatrix e.isFrame e'.isFrame b a)).continuous.mul
      (Continuous.inv₀ (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
        (Manifold.contMDiff_frameMatrix e.isFrame e'.isFrame i j).continuous))
        fun x => (det_transition_pos e e' x).ne')).continuousOn)
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hn' : 0 ≤ P'.norm π' :=
    tsum_nonneg fun i => mul_nonneg (P'.weight_pos i).le (abs_nonneg _)
  set S := ∑ a, ∑ b, |D a b|
  refine ⟨|K| * P.norm π + S * (|K'| * P'.norm π') + |K| * |N|,
    by positivity, fun t B hB a x => ?_⟩
  simp only [Homotopy.baseGradient, Pi.add_apply, Pi.smul_apply]
  have hs := Real.smoothTransition.nonneg t
  have hs' := Real.smoothTransition.le_one t
  refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs')]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
      ((hK π B hB a x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) hn))
  · rw [norm_smul, Real.norm_of_nonneg hs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs').trans ?_
    refine (norm_sum_le_of_le _ (n := fun b => |D a b| * (|K'| * P'.norm π')) fun b _ => ?_).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun a => ∑ b, |D a b|)
          (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a))
        (by positivity)))
    rw [norm_smul]
    refine mul_le_mul ?_ ((hK' π' _ (isConnection_matForm e e' hB) b x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K') hn')) (norm_nonneg _) (abs_nonneg _)
    refine le_trans ?_ ((hD a b x trivial).trans (le_abs_self _))
    simp [transition_eq_frameMatrix, mul_comm]
  · set ρ : P.Element := ⟨H.coeff t, (hN t).1⟩
    have h := (hK ρ B hB a x).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
      (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)))
    exact h.trans (mul_le_mul_of_nonneg_left ((hN t).2.trans (le_abs_self N)) (abs_nonneg _))

omit [T2Space M] [CompactSpace M] in
/-- The components in the first frame of a smooth path are smooth. -/
theorem isSmoothPath_components {A : ℝ → Form M} (hA : IsSmoothPath A) :
    IsSmoothPath fun t => matForm ((H.frame t).transition e) (A t) := fun a =>
  show ContMDiff _ _ _ fun p : ℝ × M => ∑ b, (H.frame p.1).transition e p.2 a b • A p.1 b p.2 from
    contMDiff_finsetSum fun b _ => (contMDiff_transition_from_frame H a b).smul (hA b)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The velocity in fixed components** of a path that moves with a path of frames by the velocity
of the frame, the curvature and a form given in the fixed frame. -/
theorem matForm_formVelocity_of_moving {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (hF' : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => (F p.1).transition e p.2 a b)
    {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) {t : ℝ} {g : Form M}
    (hflow : formVelocity A t = matForm (fun x =>
        Matrix.of (fun a b => deriv (fun s => e.transition (F s) x a b) t) *
          (e.transition (F t) x)⁻¹) (A t) + starCurvature (F t) (A t) +
      matForm (fun x => (e.transition (F t) x).det • (e.transition (F t) x)ᵀ⁻¹) g) :
    matForm (e.transition (F t)) (formVelocity (fun s => matForm ((F s).transition e) (A s)) t) =
      matForm (fun x => (e.transition (F t) x).det • (e.transition (F t) x)ᵀ⁻¹)
        (starCurvature e (matForm ((F t).transition e) (A t)) + g) := by
  set B := fun s => matForm ((F s).transition e) (A s)
  have hAB : ∀ s, A s = matForm (e.transition (F s)) (B s) := fun s => by
    simp only [B, matForm_matForm, transition_mul_transition_eq_one, matForm_one]
  have hB : IsSmoothPath B := fun a =>
    show ContMDiff _ _ _ fun p : ℝ × M => ∑ b, (F p.1).transition e p.2 a b • A p.1 b p.2 from
      contMDiff_finsetSum fun b _ => (hF' a b).smul (hA b)
  set V : M → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    Matrix.of (fun a b => deriv (fun s => e.transition (F s) x a b) t) * (e.transition (F t) x)⁻¹
  have hflow' : formVelocity A t - matForm V (A t) =
      matForm (fun x => (e.transition (F t) x).det • (e.transition (F t) x)ᵀ⁻¹)
        (starCurvature e (B t) + g) := by
    have h1 : starCurvature (F t) (A t) =
        matForm (fun x => (e.transition (F t) x).det • (e.transition (F t) x)ᵀ⁻¹)
          (starCurvature e (B t)) := by
      conv_lhs => rw [hAB t]
      exact starCurvature_matForm_transition e (F t) (isConnection_matForm (F t) e (hA' t))
    rw [hflow, h1]
    funext a x
    simp only [matForm, Pi.add_apply, Pi.sub_apply, smul_add, Finset.sum_add_distrib]
    abel
  rw [← hflow']
  funext a x
  have hd : ∀ b, HasDerivAt (fun s => e.transition (F s) x a b)
      (deriv (fun s => e.transition (F s) x a b) t) t := fun b =>
    ((mdifferentiable_iff_differentiable.1 (((hF a b).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun b _ =>
    (hd b).smul (hasDerivAt_formVelocity hB t b x)
  replace hsum := hsum.congr_of_eventuallyEq
    (f₁ := fun s => A s a x) (.of_forall fun s => congrFun (congrFun (hAB s) a) x)
  have hV : V x * e.transition (F t) x =
      Matrix.of fun a b => deriv (fun s => e.transition (F s) x a b) t := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (det_transition_pos e (F t) x).ne'.isUnit, Matrix.mul_one]
  have hW : matForm V (A t) a x =
      ∑ b, deriv (fun s => e.transition (F s) x a b) t • B t b x := by
    conv_lhs => rw [hAB t, matForm_matForm]
    simp only [matForm]
    exact Finset.sum_congr rfl fun b _ => congrArg (· • B t b x) (congrFun (congrFun hV a) b)
  rw [Pi.sub_apply, Pi.sub_apply, show formVelocity A t a x = _ from hsum.deriv, hW,
    eq_sub_iff_add_eq]
  simp only [B, matForm, Finset.sum_add_distrib]

omit [T2Space M] [CompactSpace M] in
/-- **The velocity in the components of the first frame** of a solution. -/
theorem matForm_formVelocity_components {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {t : ℝ}
    (hflow : formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t)) :
    matForm (H.matrix t) (formVelocity (fun s => matForm ((H.frame s).transition e) (A s)) t) =
      matForm (fun x => (H.matrix t x).det • (H.matrix t x)ᵀ⁻¹)
        (starCurvature e (matForm ((H.frame t).transition e) (A t)) +
          H.baseGradient t (matForm ((H.frame t).transition e) (A t))) :=
  matForm_formVelocity_of_moving H.smooth_frame (contMDiff_transition_from_frame H) hA hA' (by
    rw [hflow, Homotopy.gradient, show (fun x => (H.matrix t x)⁻¹) = (H.frame t).transition e
      from inv_transition e (H.frame t)]
    rfl)

/-- **The functional between the times `0` and `1`.**  Its derivative is at most a constant less a
multiple of the energy density, both independent of the solution. -/
theorem exists_deriv_chernSimons_components_le : ∃ C : ℝ, 0 ≤ C ∧ ∃ κ > 0, ∀ A : ℝ → Form M,
    IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ t ∈ Icc (0 : ℝ) 1, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t) →
    ∃ d, HasDerivAt
      (fun s => chernSimons e (matForm ((H.frame s).transition e) (A s))) d t ∧
      d ≤ 1 / (2 * Real.pi ^ 2) * (C - κ *
        l2Inner e (formVelocity (fun s => matForm ((H.frame s).transition e) (A s)) t)
          (formVelocity (fun s => matForm ((H.frame s).transition e) (A s)) t)) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  choose S hS using fun a b =>
    hK.exists_bound_of_continuousOn (contMDiff_transition_from_frame H a b).continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (Continuous.matrix_det (continuous_pi fun a =>
    continuous_pi fun b => (H.smooth_frame a b).continuous)).continuousOn
  obtain ⟨G, hG0, hG⟩ := exists_norm_baseGradient_le H
  set K := ∑ a, ∑ b, |S a b|
  have hK0 : 0 ≤ K := by positivity
  set κ := ((9 * K ^ 2 + 1) * (|D| + 1))⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set vol := (Manifold.frameVolume e.toFun).real univ
  refine ⟨3 * (G ^ 2 / (2 * κ)) * vol, by positivity, κ / 2, by positivity,
    fun A hA hA' t ht hflow => ?_⟩
  set B := fun s => matForm ((H.frame s).transition e) (A s)
  have hB : IsSmoothPath B := isSmoothPath_components H hA
  have hB' : ∀ s, IsConnection (B s) := fun s => isConnection_matForm (H.frame s) e (hA' s)
  refine ⟨_, hasDerivAt_chernSimons e hB hB' t, ?_⟩
  set v := formVelocity B t
  set F := starCurvature e (B t)
  set g := H.baseGradient t (B t)
  have hvel := matForm_formVelocity_components H hA hA' hflow
  have hpt : ∀ x, κ / 2 * (∑ a, ⟪v a x, v a x⟫) - 3 * (G ^ 2 / (2 * κ)) ≤
      ∑ a, ⟪F a x, v a x⟫ := fun x => by
    have hdet : 0 < (H.matrix t x).det := det_transition_pos e (H.frame t) x
    set w := fun a => matForm (H.matrix t) v a x
    have hw : (H.matrix t x).det * ∑ a, (⟪F a x, v a x⟫ + ⟪g a x, v a x⟫) = ∑ a, ‖w a‖ ^ 2 := by
      have h := sum_inner_matForm_cofactor (T := H.matrix t) v (F + g) x hdet.ne'
      simp only [show matForm (fun y => (H.matrix t y).det • (H.matrix t y)ᵀ⁻¹) (F + g) =
        matForm (H.matrix t) v from hvel.symm, real_inner_self_eq_norm_sq] at h
      rw [h]
      simp only [Pi.add_apply, inner_add_right, real_inner_comm]
    have hva : ∀ a, ‖v a x‖ ^ 2 ≤ 3 * K ^ 2 * ∑ b, ‖w b‖ ^ 2 := fun a => by
      have hv : v a x = ∑ b, (H.frame t).transition e x a b • w b := by
        have h := congrFun (congrFun (matForm_matForm ((H.frame t).transition e)
          (e.transition (H.frame t)) v) a) x
        simp only [transition_mul_transition_eq_one, matForm_one] at h
        exact h.symm
      have h1 : ‖v a x‖ ≤ K * ∑ b, ‖w b‖ := by
        rw [hv, Finset.mul_sum]
        refine norm_sum_le_of_le _ fun b _ => ?_
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact ((hS a b (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans
          ((Finset.single_le_sum (f := fun b => |S a b|) (fun b _ => abs_nonneg _)
            (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, |S a b|)
              (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)))
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      rw [mul_pow, mul_comm 3, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖), sq_nonneg (‖w 0‖ - ‖w 2‖),
        sq_nonneg (‖w 1‖ - ‖w 2‖)]
    have hdD : (H.matrix t x).det ≤ |D| + 1 :=
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (hD (t, x) ⟨ht, trivial⟩))).trans 
        ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
    have hgv : ∀ a, ⟪g a x, v a x⟫ ≤ κ / 2 * ‖v a x‖ ^ 2 + G ^ 2 / (2 * κ) := fun a => by
      refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hG t _ (hB' t) a x)
        (norm_nonneg _)).trans ?_)
      rw [← sub_nonneg]
      calc (0 : ℝ) ≤ (κ * ‖v a x‖ - G) ^ 2 / (2 * κ) := by positivity
        _ = _ := by field_simp; ring
    have hlow : κ * ∑ a, ‖v a x‖ ^ 2 ≤ ∑ a, (⟪F a x, v a x⟫ + ⟪g a x, v a x⟫) := by
      set W := ∑ a, ‖w a‖ ^ 2
      have hW : 0 ≤ W := Finset.sum_nonneg fun a _ => sq_nonneg _
      have h9 : ∑ a, ‖v a x‖ ^ 2 ≤ (9 * K ^ 2 + 1) * W :=
        (Finset.sum_le_sum fun a _ => hva a).trans (by simp; nlinarith)
      have hnn : 0 ≤ ∑ a, (⟪F a x, v a x⟫ + ⟪g a x, v a x⟫) :=
        nonneg_of_mul_nonneg_right (hw.symm ▸ hW) hdet
      rw [hκ, inv_mul_le_iff₀ (by positivity), mul_assoc]
      refine h9.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← hw]
      exact mul_le_mul_of_nonneg_right hdD hnn
    simp only [Finset.sum_add_distrib, Fin.sum_univ_three, real_inner_self_eq_norm_sq] at hlow ⊢
    linarith [hgv 0, hgv 1, hgv 2]
  have hc : ∀ a, Continuous (v a) := fun a =>
    (contMDiff_slice (isSmoothPath_formVelocity hB a) t).continuous
  have hint := integrable_inner_forms e hc hc
  have h := integral_mono ((hint.const_mul (κ / 2)).sub (integrable_const _))
    (integrable_inner_forms e (continuous_starCurvature e (hB' t)) hc) hpt
  rw [integral_sub' (hint.const_mul (κ / 2)) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at h
  have hpi : 0 ≤ 1 / (2 * Real.pi ^ 2) := by positivity
  rw [neg_mul, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ hpi
  simp only [l2Inner, F, v, B] at h ⊢
  rw [mul_comm (3 * (G ^ 2 / (2 * κ))) vol]
  linarith

omit [T2Space M] in
/-- A solution of the flow equation on a set of times solves it on the closure. -/
theorem formVelocity_eq_of_closure {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {S : Set ℝ}
    (h : ∀ t ∈ S, formVelocity A t = vectorField P π (A t)) :
    ∀ t ∈ closure S, formVelocity A t = vectorField P π (A t) := fun _ ht =>
  funext fun a => funext fun x =>
    EqOn.closure (f := fun s => formVelocity A s a x)
      (g := fun s => vectorField P π (A s) a x)
      (fun s hs => congrFun (congrFun (h s hs) a) x)
      (contDiff_time (isSmoothPath_formVelocity hA a) x).continuous
      (Continuous.add (contDiff_time (isSmoothPath_starCurvature e hA a) x).continuous
        (continuous_iff_continuousAt.2 fun s =>
          (hasDerivAt_gradient_path (P := P) (π := π) hA hA' s a x).continuousAt)) ht

/-- **The energy of a solution of interpolating data on an interval.**  With constants of the data
alone the energy on an interval around the interpolation, that of the two ends in their frames and
that between in the first frame, is bounded by the drop of the functional and a constant; so the
functional rises at most by a constant. -/
theorem exists_energy_le : ∃ C : ℝ, 0 ≤ C ∧ ∃ κ > 0, ∀ A : ℝ → Form M, IsSmoothPath A →
    (∀ t, IsConnection (A t)) → ∀ a < 0, ∀ b > (1 : ℝ),
    (∀ t ∈ Icc a b, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t)) →
      (∫ t in Icc a 0, l2Inner e (formVelocity A t) (formVelocity A t)) +
        κ * (∫ t in Icc (0 : ℝ) 1,
          l2Inner e (formVelocity (fun s => matForm ((H.frame s).transition e) (A s)) t)
            (formVelocity (fun s => matForm ((H.frame s).transition e) (A s)) t)) +
        (∫ t in Icc 1 b, l2Inner e' (formVelocity A t) (formVelocity A t)) ≤
          2 * Real.pi ^ 2 *
            (perturbedChernSimons P π (A a) - perturbedChernSimons P' π' (A b) + C) := by
  obtain ⟨C, hC, κ, hκ, hmid⟩ := exists_deriv_chernSimons_components_le H
  obtain ⟨E, hE⟩ := P.exists_abs_eval_le
  obtain ⟨E', hE'⟩ := P'.exists_abs_eval_le
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hn' : 0 ≤ P'.norm π' :=
    tsum_nonneg fun i => mul_nonneg (P'.weight_pos i).le (abs_nonneg _)
  set c := 1 / (2 * Real.pi ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set C' := c * (C + |E| * P.norm π + |E'| * P'.norm π')
  refine ⟨C', by positivity, κ, hκ, fun A hA hA' a ha b hb hflow => ?_⟩
  have hleft : ∀ t ∈ Icc a 0, formVelocity A t = vectorField P π (A t) := fun t ht =>
    formVelocity_eq_of_closure hA hA' (S := Ioo a 0)
      (fun s hs => (hflow s ⟨hs.1.le, by linarith [hs.2]⟩).trans (flowField_of_neg H hs.2 _))
      t (by rw [closure_Ioo ha.ne]; exact ht)
  have hright : ∀ t ∈ Icc 1 b, formVelocity A t = vectorField P' π' (A t) := fun t ht =>
    formVelocity_eq_of_closure hA hA' (S := Ioo 1 b)
      (fun s hs => (hflow s ⟨by linarith [hs.1], hs.2.le⟩).trans (flowField_of_one_lt H hs.1 _))
      t (by rw [closure_Ioo hb.ne]; exact ht)
  -- between
  set B := fun s => matForm ((H.frame s).transition e) (A s)
  have hB : IsSmoothPath B := isSmoothPath_components H hA
  set h := fun t => l2Inner e (formVelocity B t) (formVelocity B t)
  have hh : Continuous h := continuous_energy e hB
  have hanti : chernSimons e (B 1) + c * κ * (∫ t in (0 : ℝ)..1, h t) - c * C * 1 ≤
      chernSimons e (B 0) + c * κ * (∫ t in (0 : ℝ)..0, h t) - c * C * 0 := by
    choose d hd hd' using fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      hmid A hA hA' t ht (hflow t ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩)
    have hder : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
        HasDerivAt (fun s => chernSimons e (B s) + c * κ * (∫ t in (0 : ℝ)..s, h t) - c * C * s)
          (d s hs + c * κ * h s - c * C) s := fun s hs => by
      refine ((hd s hs).add ((hh.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _)).sub ?_
      simpa using (hasDerivAt_id s).const_mul (c * C)
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    rw [(hder s (interior_subset hs)).deriv]
    linarith [hd' s (interior_subset hs)]
  rw [intervalIntegral.integral_same, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at hanti
  have hB0 : B 0 = A 0 := by
    simp only [B, H.frame_left 0 le_rfl, transition_self_eq_one, matForm_one]
  have hB1 : chernSimons e (B 1) = chernSimons e' (A 1) := by
    simp only [B, H.frame_right 1 le_rfl, chernSimons_matForm e' e (hA' 1)]
  rw [hB0, hB1] at hanti
  have he0 := (hE π (A 0) (hA' 0)).trans (mul_le_mul_of_nonneg_right (le_abs_self E) hn)
  have he1 := (hE' π' (A 1) (hA' 1)).trans (mul_le_mul_of_nonneg_right (le_abs_self E') hn')
  have hI : κ * (c * ∫ t in Icc (0 : ℝ) 1, h t) ≤
      perturbedChernSimons P π (A 0) - perturbedChernSimons P' π' (A 1) + C' := by
    simp only [perturbedChernSimons, C', ← hc]
    nlinarith [abs_le.1 he0, abs_le.1 he1]
  have hcpi : 2 * Real.pi ^ 2 * c = 1 := by rw [hc]; field_simp
  have hmul := mul_le_mul_of_nonneg_left hI (show (0 : ℝ) ≤ 2 * Real.pi ^ 2 by positivity)
  rw [show 2 * Real.pi ^ 2 * (κ * (c * ∫ t in Icc (0 : ℝ) 1, h t)) =
    κ * (∫ t in Icc (0 : ℝ) 1, h t) by linear_combination (κ * ∫ t in Icc (0 : ℝ) 1, h t) * hcpi]
    at hmul
  simp only [h, B] at hmul ⊢
  rw [integral_Icc_energy hA hA' ha.le hleft, integral_Icc_energy hA hA' hb.le hright]
  nlinarith

end FarTopology.InstantonClosed
