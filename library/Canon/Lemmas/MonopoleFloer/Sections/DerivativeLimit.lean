/-
The derivatives of sections of the line bundle of a basepoint are continuous.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.MeanTerm
import Canon.Lemmas.MonopoleFloer.Push.PointLimits
import Canon.Lemmas.MonopoleFloer.Sections.Order
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Sections

/-!
# Limits of the derivatives of sections

If points of the blow-up and variations of them converge in all Sobolev norms and a parameter
converges, then so do the derivatives of a section which depends smoothly on the parameter.

## Main result

* `MonopoleFloer.IsSectionFamily.tendsto_deriv_move`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Filter Set Manifold UniformSpace MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- A function which is nearly linear has nearly this derivative. -/
private theorem norm_deriv_sub_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}
    {a : G} {C : ℝ} (hC : 0 ≤ C) (hf : DifferentiableAt ℝ f 0)
    (h : ∀ᶠ t in 𝓝 0, ‖f t - f 0 - t • a‖ ≤ C * |t|) : ‖deriv f 0 - a‖ ≤ C := by
  have h1 := hf.hasDerivAt.fun_sub ((hasDerivAt_id (0 : ℝ)).smul_const a)
  rw [one_smul] at h1
  refine h1.le_of_lip' hC (h.mono fun t ht => ?_)
  simpa [sub_right_comm] using ht

section Pairs

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {p : Y} {σ : BlownUp Y → ℂ} {c : BlownUp Y}

/-- The derivative of a section along pairs. -/
theorem IsBasepointSection.deriv_move (hσ : IsBasepointSection e (direction he u) p σ)
    (hc : IsConfiguration e c) {v : Tangent Y} (hv : IsTangent e c v) :
    deriv (fun s : ℝ => σ (c.move s v)) 0 = deriv (fun s : ℝ => σ (pairPoint e (c.toPair +
      s • (v.1, v.2.1 • c.spinor + (1 + c.radius) • v.2.2)))) 0 := by
  have hσ' : IsBasepointSection e (direction he u) p fun c : BlownUp Y =>
      σ ⟨c.form, c.radius - 1, c.spinor⟩ := (isBasepointSection_direction_iff he u).2
      ⟨fun c g hg hc => hσ.1 ⟨c.form, c.radius - 1, c.spinor⟩ g hg hc, fun k F hF =>
        hσ.2 k (fun x => ⟨(F x).form, (F x).radius - 1, (F x).spinor⟩)
          ⟨hF.1, hF.2.sub contDiff_const⟩⟩
  have hr : 0 < 1 + c.radius := by linarith [hc.2.1]
  set c' : BlownUp Y := ⟨c.form, 1 + c.radius, c.spinor⟩
  have hc' : IsConfiguration e c' := ⟨hc.1, hr.le, hc.2.2⟩
  have hb : blowUp e c.toPair = c' := blowUp_blowDown (c := c') hc' hr.ne'
  have h := sectionDeriv_liftTangent hσ' (w := fun _ => c.toPair) (k := fun _ => pushTangent c' v)
    ?_ ?_ ?_
  · rw [sectionDeriv, hb, liftTangent_pushTangent he hc' hr.ne' hv.1.2.continuous hv.2] at h
    refine Eq.trans (congrArg (fun f : ℝ → ℂ => deriv f 0) (funext fun s => ?_)) h
    exact congrArg σ (BlownUp.ext rfl (by simp [BlownUp.move, c']; ring) rfl)
  · exact ⟨hc.1.1, ((1 + c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  · exact smul_ne_zero hr.ne' (spinor_ne_zero hc)
  · exact isSmoothField_pushTangent hc'.1 hv.1

end Pairs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : Y}
  {S : F → BlownUp Y → ℂ}

section Oriented

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [ConnectedSpace Y] [T2Space Y] in
/-- The section which moves the pair of a point along a variation. -/
private theorem deriv_move_eq {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e.toFun (direction e.isFrame u) p σ)
    {c : BlownUp Y} (hc : IsConfiguration e.toFun c) (X : FrameFields e.isFrame SpinorPair) :
    deriv (fun s : ℝ => σ (c.move s (toTangent e.toFun c (extendedSection.symm ⇑X).2))) 0 =
      deriv (fun s : ℝ => σ (pairPoint e.toFun (extendedSection.symm
        ⇑(FurtherProofs.MonopoleKnot.pairSection e.isFrame hc.isSmoothField_toPair +
          s • (X + c.radius • spinorPart e X - (c.radius * ⟪spinorField e hc.1.2, X⟫) •
            spinorField e hc.1.2))).2)) 0 := by
  have hx := isSmoothExtended_symm X.contMDiff
  have h1 : ⇑X = extendedSection (extendedSection.symm ⇑X) :=
    (extendedSection.apply_symm_apply _).symm
  rw [hσ.deriv_move hc (isTangent_toTangent e.isFrame hc hx.2)]
  refine congrArg (fun f : ℝ → ℂ => deriv f 0) (funext fun s => congrArg
    (fun x => σ (pairPoint _ x)) ?_)
  rw [FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_sub, FrameFields.coe_add,
    FrameFields.coe_smul, FrameFields.coe_smul, spinorPart_eq h1]
  set x := extendedSection.symm ⇑X
  rw [h1]
  have h2 : ⟪spinorField e hc.1.2, X⟫ = ∫ y, ⟪c.spinor y, x.2.2 y⟫ ∂frameVolume e.toFun :=
    inner_tripleField _ X
  rw [h2]
  simp only [FurtherProofs.MonopoleKnot.pairSection, spinorField, tripleField,
    FrameFields.coe_mk, ← map_smul, ← map_add, ← map_sub, LinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · simp [toTangent]
  · funext y
    simp only [toTangent, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply]
    module

include hu hu0

/-- Derivatives of sections along lines of pairs. -/
private theorem IsSectionFamily.tendsto_deriv (hS : IsSectionFamily e.isFrame u p S) {κ : ℕ → F}
    (hκ : Tendsto κ atTop (𝓝 0)) {v k : ℕ → FrameFields e.isFrame SpinorPair}
    {v₀ k₀ : FrameFields e.isFrame SpinorPair} (h0 : (extendedSection.symm ⇑v₀).2.2 ≠ 0)
    (hv : ∀ n, Tendsto (fun i => hT.embed n (v i)) atTop (𝓝 (hT.embed n v₀)))
    (hk : ∀ n, Tendsto (fun i => hT.embed n (k i)) atTop (𝓝 (hT.embed n k₀))) :
    Tendsto (fun i => deriv (fun t : ℝ => S (κ i) (pairPoint e.toFun
      (extendedSection.symm ⇑(v i + t • k i)).2)) 0) atTop (𝓝 (deriv (fun t : ℝ => S 0
        (pairPoint e.toFun (extendedSection.symm ⇑(v₀ + t • k₀)).2)) 0)) := by
  obtain ⟨n, L, hL, h⟩ := hS.exists_order hu hu0 (hT := hT) h0
  rw [(hL k₀).deriv]
  obtain ⟨m, δ, hδ, hU⟩ := exists_spinor_ne_zero hu hu0 (hT := hT) h0
  have hv' (m : ℕ) : Tendsto (fun i => ‖hT.embed m (v i - v₀)‖) atTop (𝓝 0) := by
    simp_rw [map_sub]
    exact tendsto_iff_norm_sub_tendsto_zero.1 (hv m)
  -- the derivatives exist
  have h1 : ∀ᶠ i in atTop, DifferentiableAt ℝ (fun t : ℝ => S (κ i) (pairPoint e.toFun
      (extendedSection.symm ⇑(v i + t • k i)).2)) 0 := by
    filter_upwards [(hv' m).eventually_lt_const hδ] with i hi
    have hS' : IsSectionFamily e.isFrame u p fun ε => S (κ i + ε) :=
      ⟨fun ε => hS.isBasepointSection _, fun l κ' c hκ' hc =>
        hS.contDiff l _ c (contDiff_const.add hκ') hc⟩
    obtain ⟨_, L', hL', -⟩ := hS'.exists_order hu hu0 (hT := hT) (hU _ hi)
    simpa only [add_zero] using (hL' (k i)).differentiableAt
  have h2 : Tendsto (fun i => deriv (fun t : ℝ => S (κ i) (pairPoint e.toFun
      (extendedSection.symm ⇑(v i + t • k i)).2)) 0 - L (hT.embed (n + 2) (k i))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set B := ‖hT.embed (n + 2) k₀‖ + 1
    have hB : 0 < B := by positivity
    obtain ⟨r, hr, h⟩ := h (ε / (2 * B)) (by positivity)
    filter_upwards [h1, (hv' (n + 2)).eventually_lt_const hr, hκ.norm.eventually_lt_const
      (by simpa using hr), (hk (n + 2)).norm.eventually_lt_const (lt_add_one _)] with i h2 h3 h4 h5
    have h6 : Tendsto (fun t : ℝ => ‖hT.embed (n + 2) (v i + t • k i - v₀)‖) (𝓝 0)
        (𝓝 ‖hT.embed (n + 2) (v i - v₀)‖) := by
      have h6 : Continuous fun t : ℝ =>
          ‖hT.embed (n + 2) (v i - v₀) + t • hT.embed (n + 2) (k i)‖ :=
        (continuous_const.add (continuous_id.smul continuous_const)).norm
      simpa only [← map_smul, ← map_add, zero_smul, add_zero, sub_add_eq_add_sub] using h6.tendsto 0
    rw [dist_zero_right]
    refine (norm_deriv_sub_le (C := ε / (2 * B) * ‖hT.embed (n + 2) (k i)‖) (by positivity) h2
      ?_).trans_lt ?_
    · filter_upwards [h6.eventually_lt_const h3] with t ht
      have h8 := h (κ i) _ (v i) h4 ht h3
      rw [add_sub_cancel_left, map_smul, map_smul, norm_smul, mul_left_comm, mul_comm] at h8
      rwa [zero_smul, add_zero]
    · calc ε / (2 * B) * ‖hT.embed (n + 2) (k i)‖ ≤ ε / (2 * B) * B :=
            mul_le_mul_of_nonneg_left h5.le (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  simpa using h2.add ((L.continuous.tendsto _).comp (hk (n + 2)))

end Oriented

/-- **The derivatives of sections converge** along variations which converge in every order. -/
theorem IsSectionFamily.tendsto_deriv_move {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator (he := he) hn)} (hS : IsSectionFamily he u p S) {κ : ℕ → F}
    (hκ : Tendsto κ atTop (𝓝 0)) {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (hc : ∀ i, IsConfiguration e (c i)) (hc₀ : IsConfiguration e c₀) (h : TendsToPair e c c₀)
    {X : ℕ → FrameFields he SpinorPair} {X₀ : FrameFields he SpinorPair}
    (hX : ∀ n, Tendsto (fun i => hT.embed n (X i)) atTop (𝓝 (hT.embed n X₀))) :
    Tendsto (fun i => deriv (fun s : ℝ => S (κ i) ((c i).move s
      (toTangent e (c i) (extendedSection.symm ⇑(X i)).2))) 0) atTop (𝓝 (deriv (fun s : ℝ => S 0
        (c₀.move s (toTangent e c₀ (extendedSection.symm ⇑X₀).2))) 0)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hP (n : ℕ) : hT.IsScaleBounded n n (spinorPart e) :=
    have ⟨_, h, _⟩ := fieldMul_mem_adjointableTerms hj (contMDiff_const (c := sectionSpinor))
    (h n).1
  have h1 := h.tendsto_embed hj hc hc₀
  have h2 {x : ℕ → FrameFields e.isFrame SpinorPair} {x₀ : FrameFields e.isFrame SpinorPair}
      (h : ∀ n, Tendsto (fun i => hT.embed n (x i)) atTop (𝓝 (hT.embed n x₀))) (n : ℕ) :
      Tendsto (fun i => hT.embed n (spinorPart e (x i))) atTop
        (𝓝 (hT.embed n (spinorPart e x₀))) := by
    simpa only [Function.comp_def, SolvableOperator.scaleMap_embed] using
      ((SolvableOperator.scaleMap (hP n)).continuous.tendsto _).comp (h n)
  have hr {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : 1 + c.radius ≠ 0 := by
    linarith [hc.2.1]
  have h3 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : (1 + c.radius)⁻¹ • spinorPart e
      (FurtherProofs.MonopoleKnot.pairSection e.isFrame hc.isSmoothField_toPair) =
        spinorField e hc.1.2 := by
    refine FrameFields.ext' ?_
    rw [FrameFields.coe_smul, spinorPart_eq (w := (0, c.toPair)) rfl, ← map_smul]
    refine congrArg extendedSection (Prod.ext (smul_zero _) (Prod.ext (smul_zero _) ?_))
    exact inv_smul_smul₀ (hr hc) c.spinor
  have h4 (n : ℕ) : Tendsto (fun i => hT.embed n (spinorField e (hc i).1.2)) atTop
      (𝓝 (hT.embed n (spinorField e hc₀.1.2))) := by
    simpa only [← (hT.embed n).map_smul, h3 hc₀, fun i => h3 (hc i)] using
      ((h.tendsto_radius.const_add 1).inv₀ (hr hc₀)).smul (h2 h1 n)
  have h5 : Tendsto (fun i => ⟪spinorField e (hc i).1.2, X i⟫) atTop
      (𝓝 ⟪spinorField e hc₀.1.2, X₀⟫) := by
    simpa only [hT.embed_zero, Completion.inner_coe] using (h4 0).inner (𝕜 := ℝ) (hX 0)
  simp only [deriv_move_eq (hS.isBasepointSection _) (hc _), deriv_move_eq (hS.isBasepointSection _)
    hc₀]
  refine hS.tendsto_deriv hu hu0 (hT := hT) hκ ?_ h1 fun n => ?_
  · exact smul_ne_zero (hr hc₀) (spinor_ne_zero hc₀)
  · simpa only [map_add, map_smul, map_sub] using ((hX n).add (h.tendsto_radius.smul
      (h2 hX n))).sub ((h.tendsto_radius.mul h5).smul (h4 n))

end MonopoleFloer
