/-
Solutions for moving perturbations persist if the perturbation changes.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.NearbySolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.ChangeTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidNumber
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalLine

/-!
# Rigid lines persist

Let a solution of the Seiberg-Witten equations for a moving perturbation be isolated for given times
of its clocks. If the perturbation changes little, then there is a solution near it with the same
times.

## Main result

* `SeibergWitten.VortexSurface.exists_isFlowOn_change`
-/

open Filter Function Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields boundedFlow diracL isFrameChange_one)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (SolvesPath weightedPaths)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The product with a path of compact support is a continuous functional. -/
private theorem exists_pairing {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {c : ℝ → X} (hc : Continuous c) (hcc : HasCompactSupport c) (R : X →L[ℝ] X) :
    ∃ ℓ : (ℝ →ᵇ X) →L[ℝ] ℝ, ∀ w, ℓ w = ∫ t, ⟪c t, R (w t)⟫ := by
  have hi (w : ℝ →ᵇ X) : Integrable fun t => ⟪c t, R (w t)⟫ :=
    (hc.inner (R.continuous.comp w.continuous)).integrable_of_hasCompactSupport
      (hcc.mono fun t ht h0 => ht (by simp only [h0, inner_zero_left]))
  have hn : Integrable fun t => ‖c t‖ := hc.norm.integrable_of_hasCompactSupport hcc.norm
  refine ⟨LinearMap.mkContinuous
    { toFun := fun w => ∫ t, ⟪c t, R (w t)⟫
      map_add' := fun v w => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add, inner_add_right]
        exact integral_add (hi v) (hi w)
      map_smul' := fun a w => by
        simp only [BoundedContinuousFunction.coe_smul, map_smul, inner_smul_right]
        exact integral_const_mul _ _ } ((∫ t, ‖c t‖) * ‖R‖) fun w => ?_, fun w => rfl⟩
  rw [mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hn.mul_const _) (ae_of_all _ fun t => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (norm_nonneg R))) (norm_nonneg _))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

include hu hu0

/-- The product with a test field as a functional on paths of the second order. -/
private theorem exists_pairing_embed {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) :
    ∃ ℓ : (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) →L[ℝ] ℝ,
      ∀ v : ℝ → FrameFields e.isFrame SpinorPair, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v t)) →
        ∀ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair), (∀ t, w t = hT.embed 2 (v t)) →
          ℓ w = ∫ p : ℝ × Y, ⟪W p.1 p.2, v p.1 p.2⟫ ∂(volume.prod (frameVolume e.toFun)) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have := isFiniteMeasure_frameVolume e.isFrame
  let c (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame (W t) (IsSmoothFunctionFamily.contMDiff hW.1 t)
  have hcs : HasCompactSupport c := by
    refine .intro (hW.2.1.isCompact.image continuous_fst) fun t ht => FrameFields.ext' ?_
    funext y
    exact image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => W p.1 p.2) (x := (t, y))
      fun hy => ht ⟨_, hy, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := exists_pairing
    (c := fun t => (c t : Completion (FrameFields e.isFrame SpinorPair)))
    (h.continuous_embed (p := c) hW.1 0)
    (hcs.mono fun t ht h0 => ht (by simp only [h0, Completion.coe_zero])) (hT.inclusion ^ 2)
  refine ⟨ℓ, fun v hv w hw => ?_⟩
  have hvs := ((h.isSmoothFamily_iff hc).2 hv).continuous
  have h1 : Integrable (fun p : ℝ × Y => ⟪W p.1 p.2, v p.1 p.2⟫)
      (volume.prod (frameVolume e.toFun)) :=
    (hW.1.continuous.inner hvs).integrable_of_hasCompactSupport
      (hW.2.1.mono fun p hp h0 => hp (by simp only [h0, inner_zero_left]))
  rw [hℓ, integral_prod _ h1]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [hw, FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self, Completion.inner_coe,
    FrameFields.inner_def]
  rfl

/-- Sections are bounded by their norm in the second order. -/
private theorem exists_norm_apply_le : ∃ C, 0 ≤ C ∧ ∀ (v : FrameFields e.isFrame SpinorPair) y,
    ‖v y‖ ≤ C * ‖hT.embed 2 v‖ := by
  obtain ⟨C, hC, hle⟩ := FarTopology.InstantonClosed.Cylinder.exists_norm_foldr_le_jetNorm
    (V := SpinorPair) e.isFrame finrank_euclideanSpace_fin
  obtain ⟨D, hD⟩ := (isJetScale_freeOperator hu hu0 hn hT).exists_jetNorm_le 2
  refine ⟨C * |D|, by positivity, fun v y => (hle [] _ v.contMDiff y).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hD v).trans
    (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _))) hC

variable {x y : MonopoleFloer.Field Y} {hx : IsSmoothField x} {hy : IsSmoothField y}
  {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
  (hE : IsExponentialPath hT (pairSection e.isFrame hx) (pairSection e.isFrame hy) fun t =>
    pairSection e.isFrame (isSmoothField_slice hz t))
  (hxi : Injective (freeOperator hn - pairTerm hn isSmoothMap_zero (pairSection e.isFrame hx)))
  (hyi : Injective (freeOperator hn - pairTerm hn isSmoothMap_zero (pairSection e.isFrame hy)))
  {m : ℕ} {b : Fin m → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hbc : ∀ i, HasCompactSupport (b i))
  {η : Fin m → Y → Fin 3 → ℝ} (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i))
  (h : IsRigidWith e.isFrame u (fun i => clockField e.isFrame (b i) (η i)) z)
  {X X' : Lp SpinorPair 2 (frameVolume e.toFun) →L[ℝ] Lp SpinorPair 2 (frameVolume e.toFun)}
  (hX : IsZeroPart MonopoleKnot.sliceSymbol X (sliceOperator hn isSmoothMap_zero hx))
  (hX' : IsZeroPart MonopoleKnot.sliceSymbol X' (sliceOperator hn isSmoothMap_zero hy))
  (h1 : boundedFlow (SeibergWitten.jetValue e.isFrame SpinorPair)
    (diracL e.isFrame MonopoleKnot.sliceSymbol _ isFrameChange_one) X X' = m)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily e.isFrame u E) {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ → E}
  (hε : ∀ i, ContDiff ℝ ∞ (ε i)) (hε0 : ∀ r > 0, ∀ᶠ i in l, ∀ t, ‖ε i t‖ ≤ r)
  {θ : ι → ℝ → MonopoleFloer.Field Y} (hθ : ∀ i, IsSmoothFamily (θ i))
  (hθ0 : ∀ r > 0, ∀ᶠ i in l, ∀ t, fieldNorm e.toFun 2 (θ i t) ≤ r)

include hz hE hxi hyi hb hbc hη h hX hX' h1 hε hε0 hθ hθ0

/-- Small sections that solve the equations near the path `z` and do not change the clocks. -/
private theorem exists_sections :
    ∃ (v : ι → ℝ → FrameFields e.isFrame SpinorPair)
      (R : ι → ℝ → FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair),
      (∀ i t v, ⇑(R i t v) = extendedSection (0,
        quadraticTerm e.isFrame u (extendedSection.symm ⇑v) +
          (θ i t + Q.map (ε i t) (z t + (extendedSection.symm ⇑v).2)))) ∧
      (∀ r > 0, ∀ᶠ i in l, ∀ t, ‖hT.embed 2 (v i t)‖ ≤ r) ∧
      ∀ᶠ i in l, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v i t)) ∧
        (∀ n t, HasDerivAt (fun t => hT.embed n (v i t)) (hT.embed n (freeOperator hn (v i t) -
          pairTerm hn isSmoothMap_zero (pairSection e.isFrame (isSmoothField_slice hz t)) (v i t) -
            R i t (v i t))) t) ∧
        ∀ j, ∫ p : ℝ × Y, ⟪clockField e.isFrame (b j) (η j) p.1 p.2, v i p.1 p.2⟫
          ∂(volume.prod (frameVolume e.toFun)) = 0 := by
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hK := isSmoothTerm_pairTerm hu hu0 hn (isTame_zero_of_frame hu hu0) hT
  have hW (j : Fin m) := isTestField_clockField (he := e.isFrame) (hb j) (hbc j) (hη j)
  obtain ⟨R, N, hR, hN, hNR, hNη⟩ :=
    exists_changeTerms hu hu0 hz hE.toIsConvergingPath Q hε hε0 hθ hθ0
  choose ℓ hℓ using fun j => exists_pairing_embed hu hu0 (hT := hT) (hW j)
  obtain ⟨v, hv0, hv⟩ := hE.exists_nearby hc hK hxi hyi
    (fun r hr g hg hgs => h.eq_zero_of_solvesPath_neg hu hu0 hz hr hg hgs)
    (ℓ := ContinuousLinearMap.pi ℓ) (fun c => by
      obtain ⟨r, hr, v, hv, hs, hvc⟩ := h.exists_solvesPath hu hu0 hW hz hE hxi hyi hX hX' h1 c
      exact ⟨r, hr, v, hv, hs, fun w hw => funext fun j =>
        (hℓ j v (contDiff_embed_of_mem hv) w hw).trans (hvc j)⟩) (fun r hr v hv hs w hw h0 =>
          h.eq_zero_of_solvesPath hu hu0 hz (fun j => (hW j).2.1) hr hv hs fun j =>
            (hℓ j v (contDiff_embed_of_mem hv) w hw).symm.trans (congrFun h0 j)) hN hNR hNη
  refine ⟨v, R, hR, hv0, ?_⟩
  filter_upwards [hv, hv0 1 one_pos] with i h3 h4
  refine ⟨h3.1, h3.2.1, fun j => ?_⟩
  let w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair) :=
    .ofNormedAddCommGroup (fun t => hT.embed 2 (v i t)) (h3.1 2).continuous 1 h4
  rw [← hℓ j (v i) h3.1 w fun _ => rfl]
  exact congrFun (h3.2.2 w fun _ => rfl) j

/-- **Moving lines persist** for small changes of the perturbation. -/
theorem exists_isFlowOn_change (hθ2 : ∀ i t, (θ i t).2 = 0) {a : ℝ → MonopoleFloer.Field Y}
    (ha : ∀ t, (a t).2 = 0)
    (hza : ∀ t, timeDeriv 1 z t = -gradient e.isFrame u (fun _ => a t) (z t)) :
    ∃ z' : ι → ℝ → MonopoleFloer.Field Y,
      (∀ s > 0, ∀ᶠ i in l, IsNearWithin e.isFrame u (fun _ _ => s) (z' i) z) ∧
      ∀ᶠ i in l, IsFlowOn e.isFrame u (fun t x => a t + (θ i t + Q.map (ε i t) x)) univ (z' i) ∧
        ∀ j, curvatureMean e.isFrame u (b j) (η j) (z' i) =
          curvatureMean e.isFrame u (b j) (η j) z := by
  obtain ⟨v, R, hR, hv0, hv⟩ :=
    exists_sections hu hu0 hz hE hxi hyi hb hbc hη h hX hX' h1 Q hε hε0 hθ hθ0
  have hq (i : ι) (t : ℝ) (g : Y → ℂ) (hg : g ∈ gaugeGroup Y) (x : MonopoleFloer.Field Y)
      (hx : IsSmoothField x) : θ i t + Q.map (ε i t) (gaugeField e.isFrame u g x) =
        turnField e.isFrame u g (θ i t + Q.map (ε i t) x) := by
    rw [turnField_add, apply_gaugeField_of_isTame (Q.isTame (ε i t)) hu0 hn hg hx]
    refine congrArg (· + _) (Prod.ext rfl (funext fun y => ?_))
    simp [turnField, hθ2, spinorSMul]
  have key : ∀ᶠ i in l, ∃ z' : ℝ → MonopoleFloer.Field Y,
      (∀ s, (∀ t y, 2 * ‖v i t y‖ ≤ s) → IsNearWithin e.isFrame u (fun _ _ => s) z' z) ∧
      IsFlowOn e.isFrame u (fun t x => a t + (θ i t + Q.map (ε i t) x)) univ z' ∧
      ∀ j, curvatureMean e.isFrame u (b j) (η j) z' =
        curvatureMean e.isFrame u (b j) (η j) z := by
    filter_upwards [hv] with i h3
    obtain ⟨z', h5, h6, h7⟩ := exists_isFlowOn_of_section hu hu0 hz ha hza
      (q := fun t x => θ i t + Q.map (ε i t) x) (hq i) h3.1 (r := R i) (hR i) h3.2.1
    have h8 := ((isJetScale_freeOperator hu hu0 hn hT).isSmoothFamily_iff
      (hasSmoothCore_freeOperator hu hu0 hn hT)).2 h3.1
    have h9 : IsSmoothFamily fun t => (extendedSection.symm ⇑(v i t)).2 :=
      (isSmoothFamily_extendedSection_iff.1
        (by simpa only [LinearEquiv.apply_symm_apply] using h8)).2
    refine ⟨z', h7, h5, fun j => (h6 (b j) (η j)).trans (sub_eq_zero.1 ((curvatureMean_sub e.isFrame
      hu hu0 (hb j).continuous (hbc j) (hη j) hz (isSmoothFamily_add hz h9) (V := fun t => ⇑(v i t))
        fun t y => ?_).trans (h3.2.2 j)))⟩
    conv_rhs => rw [← extendedSection.apply_symm_apply ⇑(v i t), extendedSection_apply]
    funext k
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK]
  obtain ⟨z', hz'⟩ := key.choice
  obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le hu hu0 (hT := hT)
  refine ⟨z', fun s hs => ?_, hz'.mono fun i h => h.2⟩
  filter_upwards [hz', hv0 (s / (2 * (C + 1))) (by positivity)] with i h3 h4
  refine h3.1 s fun t y => ?_
  have h5 := h4 t
  rw [le_div_iff₀ (by positivity)] at h5
  have h6 := hC (v i t) y
  linarith [norm_nonneg (hT.embed 2 (v i t))]

end SeibergWitten.VortexSurface
