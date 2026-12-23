/-
One bound of the gradient of a perturbation for all marked bundles and connections.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.WebFoams.Perturbations.NearHolonomies

/-!
# Bounds of gradients for all bundles at once

A cylinder function changes by at most a multiple of the integral of the change of the connection,
where the factor does not depend on the marked bundle.  So its gradient has a bound for all marked
bundles and connections at once, and so has the curvature of the critical connections of a
perturbed Chern-Simons function.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.norm_toFun_le`: functions that are Lipschitz for the integral
  of the change have bounded gradients.
* `FurtherProofs.Orbifold.Official.exists_norm_toForm_gradient_le`: the bound of the gradients.
* `FurtherProofs.Orbifold.Official.exists_norm_curvature_le`: critical connections.
-/

open scoped ContDiff Manifold NNReal ENNReal Quaternion RealInnerProductSpace Topology
open Filter MeasureTheory Set
open FurtherProofs.InstantonKnot (HasLoopBound Plane exists_hasLoopBound LoopSystem)
open FurtherProofs.InstantonKnot.Official (contDiff_quaternionFunction quaternionFunction
  eval_eq_of_isEmpty exists_loopSystem)

noncomputable section

namespace FurtherProofs.Orbifold

section Gradient

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [CompactSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **A Lipschitz function has a bounded gradient**: if the function changes by at most `C` times
the integral of the change of the connection, then its gradient is at most `C`. -/
theorem SliceTerm.norm_toFun_le (S : SliceTerm F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A B, F.IsConnection A → F.IsConnection B →
      |S.function B - S.function A| ≤ C * ∫ x, ‖B x - A x‖ ∂T.volume)
    {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (x : N) :
    ‖S.toFun A x‖ ≤ C := by
  by_contra! hx
  set σ := S.toFun A
  have hσ : F.IsConnection σ := S.isConnection hA
  have hσc : Continuous fun x => ‖σ x‖ := MetricBundle.IsSmooth.continuous_norm hσ.1
  -- the direction of the gradient where it is large
  set φ : N → ℝ := fun x => Real.smoothTransition (⟪σ x, σ x⟫ - C ^ 2) with hφd
  have hφ : IsSmoothFunction I φ := (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).comp_contMDiff (hσ.1.contMDiff_inner hσ.1)
  have hφ0 (x : N) : 0 ≤ φ x := Real.smoothTransition.nonneg _
  have hφc : Continuous φ := by
    simp only [hφd, real_inner_self_eq_norm_sq]
    exact Real.smoothTransition.continuous.comp ((hσc.pow 2).sub continuous_const)
  have hb := hσ.smul hφ
  set b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun x => φ x • σ x
  have hbn (x : N) : ‖b x‖ = φ x * ‖σ x‖ := by rw [norm_smul, Real.norm_of_nonneg (hφ0 x)]
  -- the derivative in this direction
  have h1 := S.hasDerivAt_function 0 (hA.line hb)
  have h2 : ‖deriv (fun s : ℝ => S.function (A + s • b)) 0‖ ≤ C * ∫ x, ‖b x‖ ∂T.volume := by
    refine norm_deriv_le_of_lip' (mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _))
      (.of_forall fun s => ?_)
    have h3 := h _ _ hA ((hA.line hb).isConnection s)
    simp only [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, norm_smul,
      integral_const_mul] at h3
    simp only [zero_smul, add_zero, sub_zero]
    exact h3.trans_eq (by ring)
  have h3 (x : N) : deriv (fun s : ℝ => (A + s • b) x) 0 = b x := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (A x)).deriv
  rw [h1.deriv] at h2
  simp only [h3, zero_smul, add_zero] at h2
  -- the integral is too large
  have h4 (x : N) : ⟪S.toFun A x, b x⟫ = φ x * ‖σ x‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hi {f : N → ℝ} (hf : Continuous f) : Integrable f T.volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h5 : 0 < ∫ x, φ x * ‖σ x‖ * (‖σ x‖ - C) ∂T.volume := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
      ((hφc.mul hσc).mul (hσc.sub continuous_const)) (HasCompactSupport.of_compactSpace _)
        (fun x => ?_) ?_
    · rcases le_or_gt ‖σ x‖ C with h6 | h6
      · have h7 : φ x = 0 := Real.smoothTransition.zero_of_nonpos (by
          rw [real_inner_self_eq_norm_sq, sub_nonpos]
          exact pow_le_pow_left₀ (norm_nonneg _) h6 2)
        simp [h7]
      · exact mul_nonneg (mul_nonneg (hφ0 x) (norm_nonneg _)) (sub_nonneg.2 h6.le)
    · refine mul_ne_zero (mul_ne_zero (Real.smoothTransition.pos_of_pos ?_).ne'
        (hC.trans_lt hx).ne') (sub_pos.2 hx).ne'
      rw [real_inner_self_eq_norm_sq, sub_pos]
      exact pow_lt_pow_left₀ hx hC two_ne_zero
  have h6 : ∫ x, φ x * ‖σ x‖ * (‖σ x‖ - C) ∂T.volume =
      ∫ x, φ x * ‖σ x‖ ^ 2 ∂T.volume - C * ∫ x, ‖b x‖ ∂T.volume := by
    simp only [hbn]
    rw [← integral_const_mul]
    refine Eq.trans ?_ (integral_sub (f := fun x => φ x * ‖σ x‖ ^ 2)
      (g := fun x => C * (φ x * ‖σ x‖)) (hi (hφc.mul (hσc.pow 2)))
        (hi (continuous_const.mul (hφc.mul hσc))))
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  simp only [h4] at h2
  linarith [Real.le_norm_self (∫ x, φ x * ‖σ x‖ ^ 2 ∂T.volume)]

end Gradient

namespace Official

open BifoldPart GaugeAnalysis InstantonWeb OrbifoldSpace

/-- Smooth functions are Lipschitz on the unit ball. -/
private theorem exists_enorm_sub_le {ι : Type*} [Fintype ι] {f : (ι → ℍ[ℝ]) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ∃ C : ℝ≥0, ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖f x - f y‖ₑ ≤ C * ∑ i, ‖x i - y i‖ₑ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ι → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨C.toNNReal, fun x y hx hy => ?_⟩
  have h1 := (convex_closedBall (0 : ι → ℍ[ℝ]) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) hC (mem_closedBall_zero_iff.2 hy)
      (mem_closedBall_zero_iff.2 hx)
  have h2 : ‖x - y‖ ≤ ∑ i, ‖x i - y i‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => ‖x i - y i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _,
    ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul (Real.le_coe_toNNReal C) h2 (norm_nonneg _)
    NNReal.zero_le_coe))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {K : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {U w : Set M}

/-- **The change of a cylinder function** is bounded by the integral of the change of the
connection, for all bundles at once. -/
theorem exists_enorm_eval_sub_le (D : CylinderDatum A U w) : ∃ C : ℝ≥0, ∀ {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))
    {a b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]},
      (quaternionBundle g ho hA hB).IsConnection a → (quaternionBundle g ho hA hB).IsConnection b →
        ‖D.eval L (B + ofForm g hA P a) - D.eval L (B + ofForm g hA P b)‖ₑ ≤
          C * ∫⁻ x, ‖(a - b) x‖ₑ ∂(metricFrame g ho hA).volume := by
  classical
  rcases Nat.eq_zero_or_pos D.l with hl | hl
  · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
    refine ⟨0, fun {P B} hB L a b _ _ => ?_⟩
    rw [eval_eq_of_isEmpty D L (B + ofForm g hA P a) (B + ofForm g hA P b), sub_self, enorm_zero]
    exact zero_le
  have hO := disjoint_regularPart A
  obtain ⟨χ⟩ := nonempty_discBump D
  set D' := datum hO χ with hD'
  obtain ⟨C₁, hC₁⟩ := exists_enorm_sub_le (contDiff_quaternionFunction D')
  -- the solid tori in the regular part
  have hi := isIsometry_toRegular (I := I) g ho hA
  have hd := contMDiffOn_univ.1 hi.contMDiffOn
  set q : Fin D.l → ℝ × Plane → RegularPart 𝓘(ℝ, Coord 3) (Bifold A) := fun k p =>
    toRegular A (D'.q k p.1 p.2) with hq
  obtain ⟨C₂, hC₂⟩ := exists_hasLoopBound (metricFrame g ho hA).onRegular (q := q)
    (fun k => hd.comp (D'.contMDiff_q k)) (fun k p hp => by
      have h1 : (toRegular A).toOpenPartialHomeomorph.MDifferentiable I 𝓘(ℝ, Coord 3) :=
        ⟨hi.contMDiffOn.mdifferentiableOn (by simp),
          hi.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
      have h2 := mfderiv_comp p (hd.mdifferentiable (by simp) _)
        ((D'.contMDiff_q k).mdifferentiable (by simp) p)
      exact (congrArg (fun L : ℝ × Plane →L[ℝ] Coord 3 => Function.Injective L) h2).mpr
        ((h1.mfderiv_injective (mem_univ _)).comp (D'.immersion_q k p.1 p.2 hp))) (2 * Real.pi)
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  obtain ⟨C₃, hC₃⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    D.contDiff_μ.continuous.continuousOn
  refine ⟨C₃.toNNReal * (C₁ * (3 * C₂) * (D.l * (max 1 (2 * Real.pi).toNNReal * C₂))),
    fun {P B} hB L a b ha hb => ?_⟩
  obtain ⟨V, R, h, hform⟩ := exists_isBundleMap_toRegular g ho hA hB
  have hw := (quaternionBundle g ho hA hB).toMetricBundle.isWindow_onRegular
  set L' := spinLift hO L (marked_eq hO)
  set F := quaternionBundle g ho hA hB
  have hB' {c : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
      P.IsConnection (B + ofForm g hA P c) :=
    GaugeAnalysis.isConnection_add hB (isOneForm_ofForm g ho hA hB hc.1)
  have heval {c : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
      D.eval L (B + ofForm g hA P c) = D'.eval L' (oneForm A _ hO (B + ofForm g hA P c)) :=
    (eval_datum hO χ L ⟨_, (χ.loop ⟨0, hl⟩ 0 0).2⟩ (hB' hc)).symm
  -- the values at a point of the disc
  have hval (y : Plane) (hy : ‖y‖ < 1) :
      ‖D'.value L' (oneForm A _ hO (B + ofForm g hA P a)) y -
        D'.value L' (oneForm A _ hO (B + ofForm g hA P b)) y‖ₑ ≤
          (C₁ * (3 * C₂) : ℝ≥0) * ∑ k, ∫⁻ s in Icc 0 (2 * Real.pi), ‖(a - b) (q k (s, y)).1‖ₑ := by
    obtain ⟨S, hS, hloop, hv⟩ := exists_loopSystem (I := I) (metric hO g) (isOriented_atlas hO ho)
      (fun p => p.convex_domain) (isConnection_oneForm hO hB) D' L' hl hy
    set S' := S.map h rfl
    have hy' : y ∈ S'.core := mem_of_mem_nhds hS
    have h1 {c : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
        D'.value L' (oneForm A _ hO (B + ofForm g hA P c)) y =
          quaternionFunction D' (S'.holonomy (c ∘ RegularPart.val) y) := by
      have h2 := isOneForm_ofForm g ho hA hB hc.1
      have h3 := isOneForm_oneForm hO h2
      have h4 := hv _ ⟨InstantonKnot.Official.isSmooth_toForm _ _ _ _ h3, fun _ _ =>
        FlatModel.spin_re _⟩ y hy'
      rw [InstantonKnot.Official.ofForm_toForm (I := I) (metric hO g) (isOriented_atlas hO ho)
        (fun p => p.convex_domain) (isConnection_oneForm hO hB) h3, ← oneForm_add] at h4
      have h5 := funext (hform _ h2)
      rw [toForm_ofForm g hA P hc.2] at h5
      exact h4.trans (congrArg (fun u => quaternionFunction D' (u y))
        ((S.holonomy_map h rfl (c ∘ RegularPart.val)).trans (congrArg S.holonomy h5.symm)).symm)
    have h2 {c : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
        ‖S'.holonomy (c ∘ RegularPart.val) y‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k =>
        (S'.norm_holonomy k (hw.isConnection_comp hc) hy').le
    rw [h1 ha, h1 hb]
    refine (hC₁ _ _ (h2 ha) (h2 hb)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' (le_refl (C₁ : ℝ≥0∞)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h3 : S'.loop k = q k := funext fun p => congrArg (toRegular A) (hloop k p)
    have h4 := S'.enorm_holonomy_sub_le (h3 ▸ hC₂ k) (hw.isConnection_comp ha)
      (hw.isConnection_comp hb) hy'
    rw [h3] at h4
    exact h4
  have hint {c : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
      Integrable fun y => D'.value L' (oneForm A _ hO (B + ofForm g hA P c)) y * D.μ y := by
    have h1 := isConnection_oneForm hO (hB' hc)
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun y => ?_)
      (HasCompactSupport.intro (isCompact_closedBall (0 : Plane) r) fun y hy => ?_)
    · rcases lt_or_ge ‖y‖ 1 with hy | hy
      · exact ((contDiffAt_value (D := D') (L := L') (Bf := fun _ : ℝ => _) (fun _ => h1)
          (fun i μ => (h1.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 hy).continuousAt.comp
            (x := y) (f := fun y => ((0 : ℝ), y)) (by fun_prop)).mul
              D.contDiff_μ.continuous.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hr.trans_le hy)]
          with z hz
        rw [hμ z (le_of_lt hz), mul_zero]
    · rw [hμ y (not_le.1 fun h => hy (mem_closedBall_zero_iff.2 h)).le, mul_zero]
  have hm : Measurable fun x : Bifold A => ‖(a - b) x‖ₑ := by
    simp only [← ofReal_norm]
    exact ENNReal.measurable_ofReal.comp (ha.sub hb).1.continuous_norm.measurable
  have hloops (k : Fin D.l) : ∫⁻ y in Metric.closedBall (0 : Plane) 1,
      ∫⁻ s in Icc 0 (2 * Real.pi), ‖(a - b) (q k (s, y)).1‖ₑ ≤
        (max 1 (2 * Real.pi).toNNReal * C₂ : ℝ≥0) *
          ∫⁻ x, ‖(a - b) x‖ₑ ∂(metricFrame g ho hA).volume := by
    have h1 := (metricFrame g ho hA).measurePreserving_val
    have h2 := (hC₂ k).eLpNorm_lintegral_le (hm.comp h1.measurable) le_rfl
    simp only [eLpNorm_one_eq_lintegral_enorm, enorm_eq_self, Function.comp_apply] at h2
    rwa [h1.lintegral_comp hm] at h2
  have h1 := integral_sub (hint ha) (hint hb)
  rw [heval ha, heval hb]
  refine (congrArg (‖·‖ₑ) h1.symm).trans_le ((enorm_integral_le_lintegral_enorm _).trans ?_)
  set J := ∫⁻ x, ‖(a - b) x‖ₑ ∂(metricFrame g ho hA).volume
  calc _ ≤ ∫⁻ y in Metric.closedBall (0 : Plane) 1, (C₃.toNNReal * (C₁ * (3 * C₂)) : ℝ≥0) *
        ∑ k, ∫⁻ s in Icc 0 (2 * Real.pi), ‖(a - b) (q k (s, y)).1‖ₑ := by
        rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        refine lintegral_mono fun y => ?_
        rcases lt_or_ge ‖y‖ 1 with hy | hy
        · have hy' : y ∈ Metric.closedBall (0 : Plane) 1 := mem_closedBall_zero_iff.2 hy.le
          rw [indicator_of_mem hy', ← sub_mul, enorm_mul, mul_comm, ENNReal.coe_mul, mul_assoc]
          refine mul_le_mul' ?_ (hval y hy)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hC₃ y hy')
        · rw [hμ y (hr.le.trans hy), mul_zero, mul_zero, sub_zero, enorm_zero]
          exact zero_le
    _ ≤ (C₃.toNNReal * (C₁ * (3 * C₂)) : ℝ≥0) * ∑ k : Fin D.l,
        ((max 1 (2 * Real.pi).toNNReal * C₂ : ℝ≥0) * J) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        refine mul_le_mul_right ?_ _
        rw [lintegral_finsetSum' _ fun k _ => ?_]
        · exact Finset.sum_le_sum fun k _ => hloops k
        · exact (Measurable.lintegral_prod_right' (f := fun p : Plane × ℝ =>
            ‖(a - b) (q k (p.2, p.1)).1‖ₑ) ((hm.comp measurable_subtype_coe).comp
              ((hC₂ k).contMDiff.continuous.measurable.comp measurable_swap))).aemeasurable
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The change of a perturbation** is bounded by the integral of the change of the connection, for
all bundles at once. -/
theorem exists_abs_eval_sub_le (U w : Set M) : ∃ C : CylinderDatum A U w → ℝ≥0,
    ∀ (π : InstantonWeb.Perturbation A U w) {P : BifoldBundle A} {B : FrameOneForm A}
      (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))
      {a b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]},
      (quaternionBundle g ho hA hB).IsConnection a → (quaternionBundle g ho hA hB).IsConnection b →
        |π.eval L (B + ofForm g hA P a) - π.eval L (B + ofForm g hA P b)| ≤
          (List.map (fun t : ℝ × CylinderDatum A U w => |t.1| * C t.2) π).sum *
            ∫ x, ‖(a - b) x‖ ∂(metricFrame g ho hA).volume := by
  choose C hC using exists_enorm_eval_sub_le g ho hA (U := U) (w := w)
  refine ⟨C, fun π P B hB L a b ha hb => ?_⟩
  have h1 (D : CylinderDatum A U w) :
      |D.eval L (B + ofForm g hA P a) - D.eval L (B + ofForm g hA P b)| ≤
        C D * ∫ x, ‖(a - b) x‖ ∂(metricFrame g ho hA).volume := by
    have h2 := (ha.sub hb).1.continuous_norm.integrable_of_hasCompactSupport
      (μ := (metricFrame g ho hA).volume) (HasCompactSupport.of_compactSpace _)
    have h3 := hC D hB L ha hb
    simp only [← ofReal_norm] at h3
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => norm_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg NNReal.zero_le_coe
      (integral_nonneg fun _ => norm_nonneg _))).1 h3
  induction π with
  | nil => simp [InstantonWeb.Perturbation.eval]
  | cons t π ih =>
    have h2 (B' : FrameOneForm A) : InstantonWeb.Perturbation.eval (t :: π) L B' =
        t.1 * t.2.eval L B' + InstantonWeb.Perturbation.eval π L B' := List.sum_cons ..
    rw [h2, h2, List.map_cons, List.sum_cons, add_mul, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 t.2) (abs_nonneg _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem toForm_zero : toForm g hA (0 : FrameOneForm A) = 0 := by
  simpa using toForm_add g hA (0 : FrameOneForm A) 0

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]

include ho in
/-- **The gradients of perturbations are bounded**, for all bundles and connections at once. -/
theorem exists_norm_toForm_gradient_le (U w : Set M) : ∃ C : CylinderDatum A U w → ℝ≥0,
    ∀ (π : InstantonWeb.Perturbation A U w) {P : BifoldBundle A} {B : FrameOneForm A},
      P.IsConnection B → ∀ (L : SpinLift P (U \ (K ∪ w))) (p : Bifold A),
        ‖toForm g hA (π.gradient g L B) p‖ ≤
          (List.map (fun t : ℝ × CylinderDatum A U w => |t.1| * C t.2) π).sum := by
  obtain ⟨C, hC⟩ := exists_abs_eval_sub_le g ho hA U w
  refine ⟨C, fun π P B hB L p => ?_⟩
  have h0 : 0 ≤ (List.map (fun t : ℝ × CylinderDatum A U w => |t.1| * C t.2) π).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      positivity
  obtain ⟨Q, -, hQ⟩ := exists_sliceTerm_eval g ho hA hB L π
  have h1 := isTermOf_smul g ho hA π L hB hQ B hB
  rw [sub_self, toForm_zero] at h1
  have h2 := Q.norm_toFun_le h0 (fun a b ha hb => by
    rw [hQ a ha, hQ b hb]
    exact hC π hB L hb ha) (quaternionBundle g ho hA hB).isConnection_zero p
  rw [← h1]
  have h3 : ((1 / 4 : ℝ) • Q).toFun 0 p = (1 / 4 : ℝ) • Q.toFun 0 p := rfl
  rw [h3, norm_smul]
  norm_num
  linarith [norm_nonneg (Q.toFun 0 p)]

/-- **The curvature of critical connections is bounded**, for all bundles at once. -/
theorem exists_norm_curvature_le (U w : Set M) : ∃ C : CylinderDatum A U w → ℝ≥0,
    ∀ (π : InstantonWeb.Perturbation A U w) {P : BifoldBundle A} {B : FrameOneForm A}
      (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w))), B ∈ criticalForms g π L →
        ∀ i j p, ‖(quaternionBundle g ho hA hB).curvature 0 i j p‖ ≤
          (List.map (fun t : ℝ × CylinderDatum A U w => |t.1| * C t.2) π).sum := by
  obtain ⟨C, hC⟩ := exists_norm_toForm_gradient_le g ho hA U w
  refine ⟨C, fun π P B hB L hc i j p => ?_⟩
  obtain ⟨Q, -, hQ⟩ := exists_isSmoothTerm g ho hA π L hB
  have h1 := ((isCritical_toForm_iff g ho hA hB hQ hB).2 hc).2
  have h2 := hQ B hB
  simp only [sub_self, toForm_zero] at h1 h2
  have h3 (k : Fin 3) : ‖(quaternionBundle g ho hA hB).curvature 0 (k + 1) (k + 2) p‖ ≤
      (List.map (fun t : ℝ × CylinderDatum A U w => |t.1| * C t.2) π).sum := by
    rw [eq_neg_of_add_eq_zero_left (h1 k p), norm_neg, h2]
    exact (PiLp.norm_apply_le _ k).trans (hC π hB L p)
  have h4 : ∀ i j : Fin 3, i = j ∨ ∃ k, i = k + 1 ∧ j = k + 2 ∨ j = k + 1 ∧ i = k + 2 := by decide
  obtain rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h4 i j
  · have h5 : (quaternionBundle g ho hA hB).curvature 0 i i p = 0 :=
      (smul_eq_zero_iff_right (two_ne_zero' ℝ)).1 (by
        rw [two_smul, ← eq_neg_iff_add_eq_zero]
        exact QuaternionBundle.curvature_swap _ _ i i p)
    rw [h5, norm_zero]
    exact (norm_nonneg _).trans (h3 0)
  · exact h3 k
  · rw [QuaternionBundle.curvature_swap, norm_neg]
    exact h3 k

end Official

end FurtherProofs.Orbifold
