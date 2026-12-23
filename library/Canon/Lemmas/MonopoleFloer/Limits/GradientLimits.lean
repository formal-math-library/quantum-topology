/-
The energy of converging lines converges.
-/
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.MonopoleFloer.Limits.HillFamily
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# The energy of converging lines

The norm of the gradient in square mean is continuous in the second order.  So the energy of lines
that converge in this order converges, even if the perturbations only converge up to hills whose
radii tend to zero.  The perturbations may have a weight, which depends on the time and on a
parameter that converges.

## Main results

* `MonopoleFloer.IsPairFlow.exists_continuous_fieldNorm_gradient`: the norm is continuous.
* `MonopoleFloer.TendsToPerturbation.tendsto_integral_gradient_smul`: the energy converges.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

omit [T2Space Y] in
/-- A linear map of the values, in every order. -/
theorem exists_linear_lift {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) (L : SpinorPair →L[ℝ] SpinorPair) (n : ℕ) :
    ∃ P : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair), ∀ v, P (hT.embed n v) =
        hT.embed n (.mk e.isFrame (fun y => L (v y)) (L.contMDiff.comp v.contMDiff)) := by
  let P : FrameFields e.isFrame SpinorPair →ₗ[ℝ] FrameFields e.isFrame SpinorPair :=
    { toFun := fun v => .mk e.isFrame (fun y => L (v y)) (L.contMDiff.comp v.contMDiff)
      map_add' := fun v w => FrameFields.ext' (funext fun y => by simp)
      map_smul' := fun c v => FrameFields.ext' (funext fun y => by simp) }
  have hP : hT.IsScaleBounded n n P := isScaleBounded_of_jetNorm h
    ⟨‖L‖, fun v => FarTopology.InstantonClosed.jetNorm_clm_le e.isFrame L n v.contMDiff⟩
  exact ⟨SolvableOperator.scaleMap hP, SolvableOperator.scaleMap_embed hP⟩

section

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {q : Field Y → Field Y}
  (hq : IsSmoothMap q) {v : ℝ → FrameFields e.isFrame SpinorPair}
  (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t))
include hn hq hv

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The gradients along a smooth path of triples are smooth, also if a part of the perturbation has
a weight. -/
theorem isSmoothFamily_gradient_smul {q₀ : Field Y → Field Y} (hq₀ : IsSmoothMap q₀) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) :
    IsSmoothFamily fun t => gradient e.isFrame u (q₀ + c t • q) (extendedSection.symm ⇑(v t)).2 :=
  IsSmoothFamily.gradient (isSmoothFamily_extendedSection_iff.1
    (by simpa only [LinearEquiv.apply_symm_apply])).2 hn (q := fun t => q₀ + c t • q)
      fun _ hz => isSmoothFamily_add (hq₀.isSmoothFamily_apply hz)
        (isSmoothFamily_smul (hq.isSmoothFamily_apply hz) hc)

/-- The gradients along a smooth path of triples are smooth. -/
theorem isSmoothFamily_gradient_symm :
    IsSmoothFamily fun t => gradient e.isFrame u q (extendedSection.symm ⇑(v t)).2 :=
  IsSmoothFamily.gradient (isSmoothFamily_extendedSection_iff.1
    (by simpa only [LinearEquiv.apply_symm_apply])).2 hn fun _ hz => hq.isSmoothFamily_apply hz

end

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
include hu hu0

/-- The norm of the gradient is continuous in the second order. -/
theorem IsPairFlow.exists_continuous_fieldNorm_gradient {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {q : P → Field Y → Field Y}
    {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (hN : IsPairFlow hT q N) :
    ∃ F : P × Completion (FrameFields e.isFrame SpinorPair) → ℝ, Continuous F ∧
      ∀ ε (v : FrameFields e.isFrame SpinorPair), F (ε, hT.embed 2 v) =
        fieldNorm e.toFun 0 (gradient e.isFrame u (q ε) (extendedSection.symm ⇑v).2) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  let pr (c : ℝ) : SpinorPair →L[ℝ] SpinorPair := extendedValue.toContinuousLinearMap ∘L
    (0 : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] ℝ).prod (((c • ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _)) ∘L ContinuousLinearMap.snd ℝ _ _) ∘L
        extendedValue.symm.toContinuousLinearMap
  obtain ⟨Z, hZ⟩ := exists_linear_lift hj (pr 1) 2
  obtain ⟨R, hR⟩ := exists_linear_lift hj (pr 2) 0
  refine ⟨fun p => ‖R (hT.inclusion (hT.inclusion (N 0 p.1 (Z p.2)) - hT.baseMap (Z p.2)))‖, ?_,
    fun ε v => ?_⟩
  · have h1 : Continuous fun p : P × Completion (FrameFields e.isFrame SpinorPair) => Z p.2 :=
      Z.continuous.comp continuous_snd
    exact (R.continuous.comp (hT.inclusion.continuous.comp ((hT.inclusion.continuous.comp
      ((hN.contDiff 0).continuous.comp (continuous_fst.prodMk h1))).sub
        (hT.baseMap.continuous.comp h1)))).norm
  · let x : Field Y := (extendedSection.symm ⇑v).2
    have hx : IsSmoothField x := (isSmoothExtended_symm v.contMDiff).2
    let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (0, x))
      (contMDiff_extendedSection ⟨contMDiff_const, hx⟩)
    have hz : Z (hT.embed 2 v) = hT.embed 2 z := by
      rw [hZ]
      refine congrArg _ (FrameFields.ext' (funext fun y => ?_))
      show extendedValue (0, (1 : ℝ) • x.1 y, x.2 y) = extendedValue (0, x.1 y, x.2 y)
      rw [one_smul]
    obtain ⟨w, hw, h1⟩ := hN.exists_value ε z
    have h2 : hT.inclusion (hT.inclusion (N 0 ε (Z (hT.embed 2 v))) -
        hT.baseMap (Z (hT.embed 2 v))) = hT.embed 0 w := by
      rw [hz, h1, hT.inclusion_embed, hT.baseMap_embed, ← map_sub, add_sub_cancel_right,
        hT.inclusion_embed]
    show ‖R _‖ = _
    rw [h2, hR, hT.embed_zero, Completion.norm_coe]
    refine (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ fieldNorm e.toFun 0 _ from Real.sqrt_nonneg _)).1 ?_
    have h3 : extendedSection.symm ⇑z = (0, x) := extendedSection.symm_apply_apply _
    set g := gradient e.isFrame u (q ε) x
    rw [h3] at hw
    rw [norm_sq_extendedSection (x := (0, (2 : ℝ) • g.1, g.2)), fieldNorm_zero_sq]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [mul_pow, ← Finset.mul_sum]
      ring
    · have h4 : (extendedSection.symm ⇑w).2 = g := by
        rw [hw, LinearEquiv.symm_apply_apply]
        exact (congrArg (g + ·) orbitDirection_zero).trans (add_zero g)
      funext y
      show extendedValue (0, (2 : ℝ) • (extendedSection.symm ⇑w).2.1 y,
        (extendedSection.symm ⇑w).2.2 y) = extendedValue (0, (2 : ℝ) • g.1 y, g.2 y)
      rw [h4]

variable [ConnectedSpace Y] {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Q : TameFamily e.isFrame u E}
  {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
  (h : TendsToPerturbation Q k q ε δ q')
  {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair} {w : ℝ → FrameFields e.isFrame SpinorPair}
  (hv : ∀ n, FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v n t))
  (hw : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t)) {a b : ℝ}
  (hvw : TendstoUniformlyOn (fun n t => hT.embed 2 (v n t)) (fun t => hT.embed 2 (w t)) atTop
    (uIcc a b))
include hq h hv hw hvw

/-- **The energy of converging lines** converges. -/
theorem TendsToPerturbation.tendsto_integral_gradient_smul {q₀ : Field Y → Field Y}
    (hq₀ : IsTame e.isFrame u q₀) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) :
    Tendsto (fun n => ∫ τ in a..b, fieldNorm e.toFun 0
      (gradient e.isFrame u (q₀ + β (l n, τ) • q' n) (extendedSection.symm ⇑(v n τ)).2) ^ 2) atTop
        (𝓝 (∫ τ in a..b, fieldNorm e.toFun 0
          (gradient e.isFrame u (q₀ + β (l₀, τ) • q) (extendedSection.symm ⇑(w τ)).2) ^ 2)) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨N, hN⟩ := exists_isPairFlow_smul hu hu0 (hT := hT) hq₀ hq Q
  obtain ⟨F, hF, hFv⟩ := hN.exists_continuous_fieldNorm_gradient hu hu0
  have hq' := (h.isTameFamily hu hu0 hq).2
  have hβ' (l : Λ) : ContDiff ℝ ∞ fun t => β (l, t) := hβ.comp (contDiff_prodMk_right l)
  have hc {z : ℝ → Field Y} (hz : IsSmoothFamily z) := continuous_fieldNorm_family e.isFrame hz 0
  obtain ⟨K, hK⟩ := h.exists_fieldNorm_radialTerm_le
  refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (.of_forall fun n => ((hc
    (isSmoothFamily_gradient_smul hn (hq' n).smooth (hv n) hq₀.smooth (hβ' (l n)))).fun_pow
      2).continuousOn)
    (FloerAnalysis.tendstoUniformlyOn_of_tendsto_prod_nhdsWithin isCompact_uIcc subset_rfl
      ((hc (isSmoothFamily_gradient_smul hn hq.smooth hw hq₀.smooth (hβ' l₀))).fun_pow
        2).continuousOn fun t ht => ?_)
  have h1 := FloerAnalysis.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn self_mem_nhdsWithin
    (hj.continuous_embed hw 2).continuousWithinAt hvw (x := t)
  have hβl : Tendsto (fun p : ℕ × ℝ => β (l p.1, p.2)) (atTop ×ˢ 𝓝[uIcc a b] t) (𝓝 (β (l₀, t))) :=
    (hβ.continuous.tendsto (l₀, t)).comp ((hl.comp tendsto_fst).prodMk_nhds
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_snd))
  have h2 := (hF.tendsto _).comp
    ((hβl.prodMk_nhds (h.tendsto_parameter.comp tendsto_fst)).prodMk_nhds h1)
  rw [hFv, map_zero, add_zero] at h2
  have h3 : Tendsto (fun p : ℕ × ℝ => |β (l p.1, p.2)| * (K * δ p.1)) (atTop ×ˢ 𝓝[uIcc a b] t)
      (𝓝 0) := by
    simpa using hβl.abs.mul ((h.tendsto_radius.const_mul K).comp (tendsto_fst (g := 𝓝[uIcc a b] t)))
  refine (tendsto_of_tendsto_of_dist h2
    (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h3)).pow 2
  have hx := (isSmoothExtended_symm (v p.1 p.2).contMDiff).2
  set x := (extendedSection.symm ⇑(v p.1 p.2)).2
  set c := β (l p.1, p.2)
  have h4 : IsSmoothField (radialTerm e.toFun (fun x => k (x / δ p.1 ^ 2)) x) :=
    isSmoothField_apply (isSmoothMap_radialTerm e.isFrame (κ := fun x => k (x / δ p.1 ^ 2))
      (h.contDiff.comp (contDiff_id.div_const _))) hx
  have h5 := isSmoothField_slice (isSmoothFamily_gradient_smul hn
    (isTame_add hu hu0 hq (Q.isTame (ε p.1))).smooth (hv p.1) hq₀.smooth (hβ' (l p.1))) p.2
  have h6 : gradient e.isFrame u (q₀ + c • q' p.1) x =
      gradient e.isFrame u (q₀ + c • (q + Q.map (ε p.1))) x +
        c • radialTerm e.toFun (fun x => k (x / δ p.1 ^ 2)) x := by
    rw [gradient_eq_add, gradient_eq_add e.isFrame u (q₀ + c • (q + _)), h.eq_add, smul_add,
      ← add_assoc]
    exact (add_assoc _ _ _).symm
  set R := radialTerm e.toFun (fun x => k (x / δ p.1 ^ 2)) x
  have h7 (c : ℝ) : IsSmoothField (c • R) := isSmoothField_smul h4 c
  have h8 := fieldNorm_add_le e.isFrame 0 (x := _ + _) ⟨h5.1.add (h7 c).1, h5.2.add (h7 c).2⟩
    (h7 (-c))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK p.1 x) (abs_nonneg c))
  rw [neg_smul, add_neg_cancel_right, ← neg_smul, fieldNorm_smul e.isFrame 0 h4, abs_neg] at h8
  rw [Function.comp_apply, hFv, Real.dist_eq, h6, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.2 h8, sub_le_iff_le_add'.2 ((fieldNorm_add_le e.isFrame 0 h5
    (h7 c)).trans_eq (congrArg _ (fieldNorm_smul e.isFrame 0 h4 c)))⟩

/-- The energy of converging lines converges. -/
theorem TendsToPerturbation.tendsto_integral_gradient :
    Tendsto (fun n => ∫ τ in a..b, fieldNorm e.toFun 0
      (gradient e.isFrame u (q' n) (extendedSection.symm ⇑(v n τ)).2) ^ 2) atTop
        (𝓝 (∫ τ in a..b, fieldNorm e.toFun 0
          (gradient e.isFrame u q (extendedSection.symm ⇑(w τ)).2) ^ 2)) := by
  simpa only [one_smul, zero_add] using h.tendsto_integral_gradient_smul hu hu0 hq hv hw hvw
    (isTame_zero_of_frame hu hu0) (β := fun _ : ℝ × ℝ => 1) contDiff_const
      (tendsto_const_nhds (x := 0))

end MonopoleFloer
