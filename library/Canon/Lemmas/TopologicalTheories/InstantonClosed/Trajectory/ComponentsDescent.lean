/-
The equation of a path of frames and gradients as a downward flow in a fixed frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BubbleLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingMeanValue

/-!
# Paths of frames and gradients as descent fields

In the components of the first frame the velocity `v` of a solution of a path of frames and
gradients pairs with the curvature and gradient to the energy of the velocity in the moving frame,
which is comparable to that of `v` with constants of the bound of the frames.  So bounded frames
and gradients give descent fields of the Chern-Simons functional, uniformly.  If outside an
interval the frames are the first and the gradients those of one perturbation, the energy of the
components of a solution is bounded by the drop, and small energy bounds their velocity, uniformly
over a family.

## Main results

* `FarTopology.InstantonClosed.isDescentFamily_componentsField`: a descent family.
* `FarTopology.InstantonClosed.exists_pathSolution_energy_le`: the energy of the components.
* `FarTopology.InstantonClosed.exists_components_velocity_le_family`: small energy bounds their
  velocity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The density of a form moved by bounded matrices. -/
theorem velocityDensity_matForm_le {T : M → Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ}
    {x : M} (hT : ∀ a b, |T x a b| ≤ C) (V : Form M) :
    velocityDensity (matForm T V) x ≤ 9 * C ^ 2 * velocityDensity V x := by
  have hsq : (∑ b, ‖V b x‖) ^ 2 ≤ 3 * velocityDensity V x := by
    simpa [velocityDensity] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun b => ‖V b x‖)
  refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_matForm_le hT V a) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg C)]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e}

omit [T2Space M] [CompactSpace M] in
/-- The functional of the zero perturbation is the Chern-Simons functional. -/
theorem perturbedChernSimons_zero_element (A : Form M) :
    perturbedChernSimons P P.zero A = chernSimons e A := by
  simp [perturbedChernSimons, PerturbationFamily.eval, PerturbationFamily.zero]

omit [T2Space M] [CompactSpace M] in
/-- The vector field of the zero perturbation is the curvature. -/
theorem vectorField_zero_element (A : Form M) :
    vectorField P P.zero A = starCurvature e A := by
  rw [vectorField, gradient_zero_element, add_zero]

/-- The value of a perturbation passes to limits in gauges. -/
theorem tendsto_perturbation_value {f : OrientedFrame o} (Q : PerturbationFamily f)
    (ρ : Q.Element) {A : ℕ → Form M} {w : Form M} (hA : ∀ n, IsConnection (A n))
    (hw : IsConnection w) {g : ℕ → M → ℍ[ℝ]} {u : M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
    (hu : u ∈ gaugeGroup M) {V : ℝ}
    (hV : ∀ᶠ n in atTop, ∀ i x, ‖vectorField Q ρ (A n) i x‖ ≤ V)
    (h : ∀ i, TendstoUniformly (fun n => gaugeTransform f (g n) (A n) i)
      (gaugeTransform f u w i) atTop) :
    Tendsto (fun n => perturbedChernSimons Q ρ (A n) - chernSimons f (A n)) atTop
      (𝓝 (perturbedChernSimons Q ρ w - chernSimons f w)) := by
  obtain ⟨K, hK⟩ := Q.exists_norm_gradient_le
  have hu' := isConnection_gaugeTransform f hu hw
  have h1 := tendsto_perturbedChernSimons_add_gaugeDegree Q ρ hA hu' hg hV h
  have h2 := tendsto_perturbedChernSimons_add_gaugeDegree Q Q.zero hA hu' hg
    (V := V + K * Q.norm ρ) (hV.mono fun n hn i x => by
      have he : vectorField Q Q.zero (A n) i x =
          vectorField Q ρ (A n) i x - Q.gradient ρ (A n) i x := by
        rw [vectorField_zero_element]
        simp [vectorField]
      rw [he]
      exact norm_sub_le_of_le (hn i x) (hK ρ (A n) (hA n) i x)) h
  have h3 := h1.sub h2
  rw [perturbedChernSimons_gaugeTransform Q ρ hw hu,
    perturbedChernSimons_gaugeTransform Q Q.zero hw hu] at h3
  simpa only [perturbedChernSimons_zero_element, add_sub_add_right_eq_sub] using h3

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- Moving the field back gives the curvature and the gradient. -/
theorem componentsField_symm {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} (t : ℝ)
    (B : Form M) :
    matForm (cofactorField (F t) e)
        (matForm (pathMatrix e F t) (componentsField e F G t B)) =
      starCurvature e B + G t B := by
  rw [componentsField, matForm_transition_symm, matForm_cofactorField_symm]

omit [T2Space M] in
/-- **The energy in a bounded moving metric and that in the fixed are comparable**, with a
constant of the bound. -/
theorem exists_energy_comparison_moving {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : ℝ → OrientedFrame o, IsFramePathBounded e F C →
      ∀ (t : ℝ) (v : Form M), (∀ a, Continuous (v a)) →
      l2Inner e v v ≤ K * ∫ x, velocityDensity (matForm (pathMatrix e F t) v) x
          ∂Manifold.frameVolume (F t).toFun ∧
        ∫ x, velocityDensity (matForm (pathMatrix e F t) v) x
          ∂Manifold.frameVolume (F t).toFun ≤ K * l2Inner e v v := by
  set D : ℝ := 6 * C ^ 3 with hDdef
  refine ⟨(9 * C ^ 2 + 1) * (D + 1), by positivity, fun F hF t v hv => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set T := pathMatrix e F t
  set S := symmMatrix e F t
  have hdet : ∀ {R : M → Matrix (Fin 3) (Fin 3) ℝ} (x : M), (∀ a b, |R x a b| ≤ C) →
      |(R x).det| ≤ D + 1 := fun {R} x hR => by
    have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := R x) hR
    norm_num [hDdef, Nat.factorial] at h ⊢
    linarith
  have hST : ∀ x, |(S x).det| * |(T x).det| = 1 := fun x => by
    rw [← abs_mul, ← Matrix.det_mul, transition_mul_transition_eq_one e (F t) x,
      Matrix.det_one, abs_one]
  set u := fun x => velocityDensity (matForm T v) x
  set ρ := fun x => Manifold.frameRatio e.isFrame (F t).toFun x
  have hρ : ∀ x, ρ x = |(T x).det|⁻¹ := fun x => by
    simp only [ρ, Manifold.frameRatio, ← transition_eq_frameMatrix, T]
  have hu0 : ∀ x, 0 ≤ u x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : ∀ x a b, |T x a b| ≤ C := fun x a b => (hF.entries t x a b).1
  have hS : ∀ x a b, |S x a b| ≤ C := fun x a b => (hF.entries t x a b).2.1
  have hsym : ∀ x, velocityDensity v x ≤ 9 * C ^ 2 * u x := fun x => by
    conv_lhs => rw [← matForm_transition_symm e (F t) v]
    exact velocityDensity_matForm_le (hS x) _
  have hpt : ∀ x, velocityDensity v x ≤ (9 * C ^ 2 + 1) * (D + 1) * (ρ x * u x) ∧
      ρ x * u x ≤ (9 * C ^ 2 + 1) * (D + 1) * velocityDensity v x := fun x => by
    have hTd := hdet x (hT x)
    have hSd := hdet x (hS x)
    have hTpos : 0 < |(T x).det| := abs_pos.2 (det_transition_pos e (F t) x).ne'
    have hρ1 : 1 ≤ (D + 1) * ρ x := by
      rw [hρ, ← div_eq_mul_inv, le_div_iff₀ hTpos, one_mul]
      exact hTd
    have hρ2 : ρ x ≤ D + 1 := by
      rw [hρ, inv_eq_of_mul_eq_one_left (hST x)]
      exact hSd
    have hρ0 : 0 ≤ ρ x := by rw [hρ]; positivity
    have hd0 : 0 ≤ velocityDensity v x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · calc velocityDensity v x ≤ (9 * C ^ 2 + 1) * (1 * u x) := by nlinarith [hsym x, hu0 x]
        _ ≤ (9 * C ^ 2 + 1) * ((D + 1) * ρ x * u x) := by
            gcongr
            exact hu0 x
        _ = _ := by ring
    · calc ρ x * u x ≤ (D + 1) * (9 * C ^ 2 * velocityDensity v x) :=
            mul_le_mul hρ2 (velocityDensity_matForm_le (hT x) v) (hu0 x) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ D + 1 by positivity) hd0]
  have hTv : ∀ a, Continuous (matForm T v a) := fun a => continuous_finsetSum _ fun b _ =>
    ((contMDiff_transition e (F t) a b).continuous).smul (hv b)
  have huc : Continuous u := continuous_finsetSum _ fun a _ => (hTv a).norm.pow 2
  have hvc : Continuous (velocityDensity v) := continuous_finsetSum _ fun a _ => (hv a).norm.pow 2
  have hi : ∀ f : M → ℝ, Continuous f → Integrable f (Manifold.frameVolume e.toFun) := fun f hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  have hρu := hi _
    ((Manifold.contMDiff_frameRatio e.isFrame (F t).isFrame).continuous.mul huc)
  rw [integral_frameVolume_family e F t, ← integral_velocityDensity_eq_l2Inner,
    ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hi _ hvc) (hρu.const_mul _) fun x => (hpt x).1,
    integral_mono hρu ((hi _ hvc).const_mul _) fun x => (hpt x).2⟩

omit [T2Space M] in
/-- **The velocity of a solution pairs with the curvature and gradient to the energy in the moving
metric.** -/
theorem l2Inner_componentsField {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} (t : ℝ)
    (B : Form M) :
    l2Inner e (starCurvature e B + G t B) (componentsField e F G t B) =
      ∫ x, velocityDensity (matForm (pathMatrix e F t) (componentsField e F G t B)) x
        ∂Manifold.frameVolume (F t).toFun := by
  rw [integral_frameVolume_family e F t]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hdet := det_transition_pos e (F t) x
  set v := componentsField e F G t B
  set Z := starCurvature e B + G t B
  have hcof : matForm (cofactorField e (F t)) Z = matForm (pathMatrix e F t) v :=
    (matForm_transition_symm (F t) e _).symm
  have h := sum_inner_matForm_cofactor (T := pathMatrix e F t) v Z x hdet.ne'
  rw [show matForm (fun y => (pathMatrix e F t y).det • (pathMatrix e F t y)ᵀ⁻¹) Z =
    matForm (pathMatrix e F t) v from hcof] at h
  simp only [real_inner_self_eq_norm_sq] at h
  simp only [Manifold.frameRatio, ← transition_eq_frameMatrix, velocityDensity, h,
    abs_of_pos hdet, real_inner_comm (Z _ x)]
  rw [← mul_assoc, inv_mul_cancel₀ hdet.ne', one_mul]

/-- **Bounded frames and gradients are a descent family** of the Chern-Simons functional in the
components of the first frame. -/
theorem isDescentFamily_componentsField {ι : Type*} {F : ι → ℝ → OrientedFrame o}
    {G : ι → ℝ → Form M → Form M} {C L : ℝ} (hC : 0 ≤ C)
    (hF : ∀ n, IsFramePathBounded e (F n) C)
    (hG : ∀ n t B, IsConnection B → ∀ a x, ‖G n t B a x‖ ≤ L) :
    IsDescentFamily P P.zero fun n => componentsField e (F n) (G n) where
  bound V := by
    refine ⟨3 * C * (3 * C * |V|) + L, fun n t B hB hV a x => ?_⟩
    rw [vectorField_zero_element]
    have h := congrFun (congrFun (componentsField_symm (e := e) (F := F n) (G := G n) t B) a) x
    rw [Pi.add_apply, Pi.add_apply, ← sub_eq_iff_eq_add] at h
    rw [← h]
    refine norm_sub_le_of_le ?_ (hG n t B hB a x)
    have hm : ∀ (T : M → Matrix (Fin 3) (Fin 3) ℝ) (W : Form M) (r : ℝ),
        (∀ y a b, |T y a b| ≤ C) → (∀ a y, ‖W a y‖ ≤ r) → ∀ a y, ‖matForm T W a y‖ ≤ 3 * C * r :=
      fun T W r hT hW a y => ((norm_matForm_le (hT y) W a).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => hW b y) hC)).trans_eq (by simp; ring)
    exact hm _ _ _ (fun y a b => ((hF n).entries t y a b).2.2.2.1)
      (hm _ _ _ (fun y a b => ((hF n).entries t y a b).1)
        fun a y => (hV a y).trans (le_abs_self V)) a x
  energy := by
    obtain ⟨K, hK, hcomp⟩ := exists_energy_comparison_moving (e := e) hC
    have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
    have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
      ⟨(isCompact_univ (X := M)).measure_lt_top⟩
    set vol := (Manifold.frameVolume e.toFun).real univ
    have hvol : 0 ≤ vol := measureReal_nonneg
    set c := 1 / (2 * Real.pi ^ 2)
    have hc : 0 < c := by positivity
    refine ⟨c / (2 * K), by positivity, c * (K + 1 / (2 * K) + 3 * (L ^ 2 * K / 2) * vol),
      by positivity, fun n A hA hA' a b hab hflow => ?_⟩
    set v := formVelocity A
    set h := fun s => l2Inner e (v s) (v s)
    set q := fun s => l2Inner e (starCurvature e (A s)) (v s)
    have hh : Continuous h := continuous_energy e hA
    have hq : Continuous q := continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_l2Inner e (isSmoothPath_starCurvature e hA) (isSmoothPath_formVelocity hA)
        s).continuousAt
    have hbound : ∀ s ∈ Icc a b, h s / (2 * K) - 3 * (L ^ 2 * K / 2) * vol ≤ q s ∧
        q s ≤ (K + 1 / (2 * K)) * h s + 3 * (L ^ 2 * K / 2) * vol := fun s hs => by
      set g := G n s (A s)
      have hsv := hflow s hs
      have hvc : ∀ i, Continuous (v s i) := fun i =>
        (isConnection_formVelocity hA hA' s i).1.continuous
      have hFc : ∀ i, Continuous (starCurvature e (A s) i) := fun i =>
        (isConnection_starCurvature (hA' s) i).1.continuous
      have hgc : ∀ i, Continuous (g i) := fun i => by
        have hZ : Continuous ((starCurvature e (A s) + g) i) := by
          rw [← componentsField_symm (e := e) (F := F n) (G := G n) s (A s), ← hsv]
          exact (isConnection_matForm_cofactor (F n s) e (isConnection_matForm e (F n s)
            (isConnection_formVelocity hA hA' s)) i).1.continuous
        simpa using hZ.sub (hFc i)
      have hsum : l2Inner e (starCurvature e (A s) + g) (v s) = q s + l2Inner e g (v s) := by
        simp only [q, l2Inner, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
        exact integral_add (integrable_inner_forms e hFc hvc) (integrable_inner_forms e hgc hvc)
      have hgv : |l2Inner e g (v s)| ≤ h s / (2 * K) + 3 * (L ^ 2 * K / 2) * vol := by
        have hpt : ∀ x, |∑ i, ⟪g i x, v s i x⟫| ≤
            (∑ i, ⟪v s i x, v s i x⟫) / (2 * K) + 3 * (L ^ 2 * K / 2) := fun x => by
          have h1 : ∀ i, |⟪g i x, v s i x⟫| ≤ ‖v s i x‖ ^ 2 / (2 * K) + L ^ 2 * K / 2 := fun i => by
            refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
              (hG n s _ (hA' s) i x) (norm_nonneg _)).trans ?_)
            rw [← sub_nonneg]
            calc (0 : ℝ) ≤ (‖v s i x‖ - L * K) ^ 2 / (2 * K) := by positivity
              _ = _ := by field_simp; ring
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          simp only [Fin.sum_univ_three, real_inner_self_eq_norm_sq, add_div]
          linarith [h1 0, h1 1, h1 2]
        have hvv := integrable_inner_forms e hvc hvc
        refine abs_integral_le_integral_abs.trans ((integral_mono
          (integrable_inner_forms e hgc hvc).abs
          ((hvv.div_const _).add (integrable_const _)) hpt).trans_eq ?_)
        rw [integral_add' (hvv.div_const _) (integrable_const _), integral_div, integral_const,
          smul_eq_mul]
        simp only [h, l2Inner]
        ring
      have hQ := hcomp (F n) (hF n) s (v s) hvc
      have hid := l2Inner_componentsField (e := e) (F := F n) (G := G n) s (A s)
      rw [← hsv] at hid
      rw [hid] at hsum
      obtain ⟨hl, hr⟩ := abs_le.1 hgv
      have hh0 : 0 ≤ h s := l2Inner_self_nonneg _
      have hQl : h s / K ≤ q s + l2Inner e g (v s) := by
        rw [← hsum, div_le_iff₀ hK, mul_comm]
        exact hQ.1
      have h2 : h s / K = h s / (2 * K) + h s / (2 * K) := by field_simp; ring
      have h3 : (K + 1 / (2 * K)) * h s = K * h s + h s / (2 * K) := by ring
      constructor
      · linarith
      · linarith [hQ.2]
    have hdrop : perturbedChernSimons P P.zero (A a) - perturbedChernSimons P P.zero (A b) =
        c * ∫ s in Icc a b, q s := by
      simp only [perturbedChernSimons_zero_element]
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_chernSimons e hA hA' s) ((hq.const_mul (-c)).intervalIntegrable a b)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
        ← integral_Icc_eq_integral_Ioc] at hint
      linarith
    have hi : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Icc a b) := fun f hf =>
      hf.integrableOn_Icc
    have hconst : ∫ _ in Icc a b, 3 * (L ^ 2 * K / 2) * vol =
        3 * (L ^ 2 * K / 2) * vol * (b - a) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm]
    have h0 : 0 ≤ ∫ s in Icc a b, h s := setIntegral_nonneg measurableSet_Icc fun s _ =>
      l2Inner_self_nonneg _
    rw [hdrop]
    constructor
    · have hm := setIntegral_mono_on ((hi _ (hh.div_const _)).sub (hi _ continuous_const))
        (hi _ hq) measurableSet_Icc fun s hs => (hbound s hs).1
      rw [integral_sub' (hi _ (hh.div_const _)) (hi _ continuous_const), integral_div, hconst] at hm
      have := mul_le_mul_of_nonneg_left hm hc.le
      have : 0 ≤ c * (K + 1 / (2 * K)) * (b - a) := mul_nonneg (by positivity) (by linarith)
      rw [show c / (2 * K) * (∫ s in Icc a b, h s) = c * ((∫ s in Icc a b, h s) / (2 * K)) by ring]
      linarith
    · have hm := setIntegral_mono_on (hi _ hq) ((hi _ (hh.const_mul (K + 1 / (2 * K)))).add
        (hi _ continuous_const)) measurableSet_Icc fun s hs => (hbound s hs).2
      rw [integral_add' (hi _ (hh.const_mul _)) (hi _ continuous_const), integral_const_mul,
        hconst] at hm
      have h1 : 0 ≤ c * (3 * (L ^ 2 * K / 2) * vol) * (∫ s in Icc a b, h s) :=
        mul_nonneg (by positivity) h0
      have h2 : 0 ≤ c * (K + 1 / (2 * K)) * (b - a) := mul_nonneg (by positivity) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hm hc.le]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- **A solution in fixed components solves the moving equation.** -/
theorem isMovingSolutionOn_of_componentsField {F : ℝ → OrientedFrame o}
    {G : ℝ → Form M → Form M} {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {S : Set ℝ}
    (hflow : ∀ t ∈ S, formVelocity (fixedComponents e F A) t =
      componentsField e F G t (fixedComponents e F A t)) :
    IsMovingSolutionOn e F G A S where
  conn := hA'
  smooth := hA
  flow t ht := by rw [movingVelocity, hflow t ht, componentsField, matForm_transition_symm]

/-- **Small energy of the components bounds their velocity**, uniformly over a family of frames,
each constant near both ends, and the bounded gradients. -/
theorem exists_components_velocity_le_family {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {c d a b : ℝ} {e₀ e₁ : OrientedFrame o} (h₀ : ∀ σ ∈ Icc c d, ∀ t < a, F σ t = e₀)
    (h₁ : ∀ σ ∈ Icc c d, ∀ t, b < t → F σ t = e₁) {L : ℝ} (hL : 0 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r > 0, ∃ V, ∀ σ ∈ Icc c d, ∀ (G : ℝ → Form M → Form M) (A : ℝ → Form M),
      IsBoundedGradient e G L → IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ t,
      (∀ s, |s - t| ≤ r → ∀ᶠ q in 𝓝 s, formVelocity (fixedComponents e (F σ) A) q =
        componentsField e (F σ) G q (fixedComponents e (F σ) A q)) →
      (∫ s in (t - r)..(t + r), l2Inner e (formVelocity (fixedComponents e (F σ) A) s)
          (formVelocity (fixedComponents e (F σ) A) s)) ≤ ε →
        ∀ i x, ‖formVelocity (fixedComponents e (F σ) A) t i x‖ ≤ V := by
  obtain ⟨C₀, hC₀, hFb⟩ := exists_isFramePathBounded_family hF isCompact_Icc h₀ h₁
  obtain ⟨K, hK, hcomp⟩ := exists_energy_comparison_moving (e := e) hC₀
  obtain ⟨ε, C, hε, hC, hsmall⟩ :=
    exists_moving_velocityDensity_le_of_integral_le hF h₀ h₁ hL
  refine ⟨ε / K, div_pos hε hK, fun r hr => ⟨√(9 * C₀ ^ 2 * (C * ε * ((r ^ 4)⁻¹ + 1) + 1)),
    fun σ hσ G A hG hA hA' t hflow hle i x => ?_⟩⟩
  have hs := isSmoothFramePath_member hF σ
  set B := fixedComponents e (F σ) A
  have hB : IsSmoothPath B := isSmoothPath_fixedComponents hs hA
  have hmv := isSmoothPath_movingVelocity hs hA
  set Q := fun s => ∫ y, velocityDensity (movingVelocity e (F σ) A s) y
    ∂Manifold.frameVolume (F σ s).toFun
  have hQ : Continuous Q := continuous_integral_frameVolume (e := e) (f := F σ)
    hs.smooth (isSmoothFamily_velocityDensity hmv).continuous
  have hle' : (∫ s in (t - r)..(t + r), Q s) ≤ ε := by
    refine (intervalIntegral.integral_mono_on (by linarith) (hQ.intervalIntegrable _ _)
      (((continuous_energy e hB).const_mul K).intervalIntegrable _ _) fun s _ =>
        (hcomp (F σ) (hFb σ hσ) s (formVelocity B s) fun i =>
          (isConnection_formVelocity hB (isConnection_fixedComponents hA')
            s i).1.continuous).2).trans ?_
    rw [intervalIntegral.integral_const_mul, mul_comm, ← le_div_iff₀ hK]
    exact hle
  refine Real.le_sqrt_of_sq_le ((Finset.single_le_sum
    (f := fun i => ‖formVelocity B t i x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans ?_)
  rw [formVelocity_fixedComponents (e := e) (F := F σ) A t]
  refine (velocityDensity_matForm_le (fun a b => ((hFb σ hσ).entries t x a b).2.1) _).trans ?_
  refine mul_le_mul_of_nonneg_left ((hsmall σ hσ G A hG
    (isMovingSolutionOn_of_componentsField hA hA' (S := {q | formVelocity B q =
      componentsField e (F σ) G q (B q)}) fun _ hq => hq) t r hr hflow hle' t x
    (by rw [sub_self, abs_zero]; linarith)).trans ?_) (by positivity)
  gcongr

/-- **The energy of the components of a solution** of bounded frames and gradients, which are the
first frame and the gradient of one perturbation outside an interval, is bounded by the drop and a
constant of the bounds. -/
theorem exists_pathSolution_energy_le (π : P.Element) {C L R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ K C' : ℝ, 0 ≤ K ∧ ∀ (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M),
      IsFramePathBounded e F C → (∀ t B, IsConnection B → ∀ a x, ‖G t B a x‖ ≤ L) →
      (∀ t, R ≤ |t| → F t = e) → (∀ t, R < |t| → G t = P.gradient π) → ∀ α β A,
      IsConnection α → IsConnection β → IsPathSolution e F G α β A → ∀ a b, a ≤ b →
      ∫ t in Icc a b, l2Inner e (formVelocity (fixedComponents e F A) t)
          (formVelocity (fixedComponents e F A) t) ≤
        K * (perturbedChernSimons P π α - perturbedChernSimons P π β + C') := by
  obtain ⟨κ, hκ, C₁, hC₁, hen⟩ := (isDescentFamily_componentsField (P := P)
    (ι := {p : (ℝ → OrientedFrame o) × (ℝ → Form M → Form M) // IsFramePathBounded e p.1 C ∧
      ∀ t B, IsConnection B → ∀ a x, ‖p.2 t B a x‖ ≤ L})
    (F := fun p => p.1.1) (G := fun p => p.1.2) hC (fun p => p.2.1) fun p => p.2.2).energy
  obtain ⟨E, hE⟩ := P.exists_abs_eval_le
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set c := 1 / (2 * Real.pi ^ 2)
  set C' := C₁ * (R - -R) + 2 * (c * (|E| * P.norm π))
  set K := 2 * Real.pi ^ 2 + κ⁻¹
  refine ⟨K, C', by positivity, fun F G hF hGb hFe hGe α β A hα hβ hA a b hab => ?_⟩
  obtain ⟨hA', hAs, hflow, hαs, hβs⟩ := hA
  set B := fixedComponents e F A
  have hB : IsSmoothPath B := isSmoothPath_fixedComponents hF.toIsSmoothFramePath hAs
  have hB' : ∀ t, IsConnection (B t) := isConnection_fixedComponents hA'
  have hBA : ∀ t, R ≤ |t| → B t = A t := fun t ht => by
    simp only [B, fixedComponents, symmMatrix, hFe t ht, transition_self_eq_one, matForm_one]
  set h := fun t => l2Inner e (formVelocity B t) (formVelocity B t)
  have hh : Continuous h := continuous_energy e hB
  have hflowA : ∀ t, R < |t| → formVelocity A t = vectorField P π (A t) := fun t ht =>
    (funext fun i => funext fun x => hflow t i x).trans (pathField_of_lt_abs hFe hGe ht _)
  -- outside the interval it is the energy of the perturbation
  have hside : ∀ p q, p < q → (∀ t ∈ Ioo p q, R < |t|) → ∫ t in Icc p q, h t =
      2 * Real.pi ^ 2 * (perturbedChernSimons P π (A p) - perturbedChernSimons P π (A q)) := by
    intro p q hpq hout
    rw [← integral_Icc_energy hAs hA' hpq.le fun t ht => formVelocity_eq_of_closure hAs hA'
      (S := Ioo p q) (fun s hs => hflowA s (hout s hs)) t (by rw [closure_Ioo hpq.ne]; exact ht),
      integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hev : ∀ᶠ s in 𝓝 t, B s = A s :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds (hout t ht))).mono fun s hs =>
        hBA s hs.le
    simp only [h, show formVelocity B t = formVelocity A t from
      (eventually_formVelocity_iterate_eq hev 1).self_of_nhds]
  have hmid : κ * (∫ t in Icc (-R) R, h t) ≤
      perturbedChernSimons P π (A (-R)) - perturbedChernSimons P π (A R) + C' := by
    have hm := (hen ⟨(F, G), hF, hGb⟩ B hB hB' (-R) R (by linarith) fun t _ =>
      (formVelocity_eq_componentsField_iff hF.toIsSmoothFramePath hAs hA' t).2
        (funext fun i => funext fun x => hflow t i x)).1
    rw [hBA (-R) (by rw [abs_neg, abs_of_nonneg hR]), hBA R (le_abs_self R),
      perturbedChernSimons_zero_element, perturbedChernSimons_zero_element] at hm
    have hev : ∀ X, IsConnection X → |P.eval π X| ≤ |E| * P.norm π := fun X hX =>
      (hE π X hX).trans (mul_le_mul_of_nonneg_right (le_abs_self E) hn)
    have h₁ := abs_le.1 (hev _ (hA' (-R)))
    have h₂ := abs_le.1 (hev _ (hA' R))
    have hc : 0 ≤ c := by positivity
    simp only [perturbedChernSimons, C'] at hm ⊢
    nlinarith [mul_le_mul_of_nonneg_left h₁.2 hc, mul_le_mul_of_nonneg_left h₂.1 hc]
  have hmain : ∀ p q, p < -R → R < q → ∫ t in Icc p q, h t ≤
      K * (perturbedChernSimons P π (A p) - perturbedChernSimons P π (A q) + C') := by
    intro p q hp hq
    have h1 := hside p (-R) hp fun t ht => by linarith [ht.2, neg_le_abs t]
    have h3 := hside R q hq fun t ht => by linarith [ht.1, le_abs_self t]
    have hi : ∀ u v, IntervalIntegrable h volume u v := fun u v => hh.intervalIntegrable u v
    have hcut : ∫ t in Icc p q, h t =
        (∫ t in Icc p (-R), h t) + (∫ t in Icc (-R) R, h t) + ∫ t in Icc R q, h t := by
      simp only [integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hp.le,
        ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hq.le,
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    have h0 : ∀ u v, 0 ≤ ∫ t in Icc u v, h t := fun u v =>
      integral_nonneg fun t => l2Inner_self_nonneg _
    have hκi : κ⁻¹ * (κ * ∫ t in Icc (-R) R, h t) = ∫ t in Icc (-R) R, h t := by field_simp
    have hd1 : 0 ≤ perturbedChernSimons P π (A p) - perturbedChernSimons P π (A (-R)) :=
      nonneg_of_mul_nonneg_right (h1 ▸ h0 p (-R)) (by positivity)
    have hd3 : 0 ≤ perturbedChernSimons P π (A R) - perturbedChernSimons P π (A q) :=
      nonneg_of_mul_nonneg_right (h3 ▸ h0 R q) (by positivity)
    have hd2 := (mul_nonneg hκ.le (h0 (-R) R)).trans hmid
    have hm := mul_le_mul_of_nonneg_left hmid (inv_nonneg.2 hκ.le)
    rw [hκi] at hm
    rw [hcut, h1, h3]
    have hp2 : (0 : ℝ) ≤ 2 * Real.pi ^ 2 := by positivity
    have := mul_nonneg (inv_nonneg.2 hκ.le) (add_nonneg hd1 hd3)
    have := mul_nonneg hp2 hd2
    simp only [K]
    nlinarith
  have hl := tendsto_perturbedChernSimons (P := P) (π := π) (Iic_mem_atBot 0)
    tendsto_abs_atBot_atTop hα hA' hαs
  have hr := tendsto_perturbedChernSimons (P := P) (π := π) (S := Ici 0) (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop hβ hA' hβs
  refine ge_of_tendsto ((((hl.comp tendsto_neg_atTop_atBot).sub hr).add_const C').const_mul K) ?_
  filter_upwards [eventually_gt_atTop R, eventually_ge_atTop (max (-a) b)] with t ht ht'
  refine le_trans (setIntegral_mono_set hh.integrableOn_Icc
    (.of_forall fun s => l2Inner_self_nonneg _)
    (Icc_subset_Icc (by linarith [le_max_left (-a) b])
      (by linarith [le_max_right (-a) b])).eventuallyLE) (hmain (-t) t (by linarith) ht)

end FarTopology.InstantonClosed

end
