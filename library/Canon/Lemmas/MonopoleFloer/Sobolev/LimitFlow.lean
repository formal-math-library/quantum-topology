/-
Limits of smooth configurations on the cylinder with co-closed slices.
-/
import Canon.Lemmas.MonopoleFloer.Sobolev.ApproximateSolutions
import Canon.Lemmas.MonopoleFloer.Sobolev.SectionValues

/-!
# Limits of approximate solutions

If smooth configurations on the cylinder converge in the second order in the slices, locally
uniformly in the time, and if they solve the monopole equations up to terms which tend to zero, then
the sections of the slices have smooth limits after the gauge transformations which make the forms
co-closed.

## Main results

* `MonopoleFloer.IsExactPart.exists_coclosed`: one configuration after the gauge transformation.
* `MonopoleFloer.IsExactPart.exists_limit`: the limits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Uniformity
open Set Manifold MeasureTheory UniformSpace Module Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {κ : End ℝ (FrameFields e.isFrame SpinorPair)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Limits of sections which follow the vector field up to small terms.** -/
theorem IsExactPart.exists_section (hκ : IsExactPart hT κ)
    {F : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair}
    {N : ℕ → Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair)} (hN : ∀ n, ContDiff ℝ ∞ (N n))
    (hNF : ∀ n v, N n (hT.embed (n + 2) v) = hT.embed (n + 2) (F v))
    {v r : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ k t, HasDerivAt (fun s => hT.embed 2 (v k s)) (hT.embed 2
      (freeOperator hn (v k t) + coclosedVelocity hn κ (v k t) (r k t - F (v k t)))) t)
    {y : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hy : Continuous y)
    (hl : ∀ t, Tendsto (fun p : ℕ × ℝ => hT.embed 2 (v p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (y t)))
    (hr : ∀ t, Tendsto (fun p : ℕ × ℝ => hT.embed 2 (r p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 0)) :
    ∃ w : ℝ → FrameFields e.isFrame SpinorPair, (∀ t, hT.embed 2 (w t) = y t) ∧
      (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (w t)) ∧ ∀ n t, HasDerivAt (fun s => hT.embed n (w s))
        (hT.embed n (freeOperator hn (w t) - coclosedVelocity hn κ (w t) (F (w t)))) t := by
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  choose D E hDE using fun n => exists_coclosedVelocity_lift hu hu0 hκ (Nat.le_add_left 2 n)
  refine SemilinearFlow.exists_smoothSolution hc (F := fun v => coclosedVelocity hn κ v (F v))
    (N := fun n x => D n (N n x) - E n (N n x) x) (fun n => ?_) (fun n v => ?_) (v := v)
    (r := fun k t => coclosedVelocity hn κ (v k t) (r k t)) (fun k t => ?_) hy hl fun t => ?_
  · exact ((D n).contDiff.comp (hN n)).sub (((E n).contDiff.comp (hN n)).clm_apply contDiff_id)
  · rw [hNF, hDE]
  · rw [sub_add_eq_add_sub, add_sub_assoc, ← coclosedVelocity_sub]
    exact hv k t
  · have h1 := (((D 0).continuous.tendsto _).comp (hr t)).sub
      (((E 0).continuous₂.tendsto (0, y t)).comp ((hr t).prodMk_nhds (hl t)))
    exact (h1.congr fun p => (hDE 0 _ _).symm).trans_eq (by simp [Function.uncurry])

/-- The gauge transformation of one configuration after which the slices are co-closed. -/
theorem IsExactPart.exists_coclosed (hκ : IsExactPart hT κ) {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q) {s : ℝ}
    {F : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair}
    (hF : ∀ v, ⇑(F v) = extendedSection (rayField e.isFrame u q s (extendedSection.symm ⇑v)) +
      ⇑(freeOperator hn v)) {c : ℝ → Y → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) {z : ℝ → Field Y}
    (hz : IsSmoothFamily z) {p ρ : ℝ → FrameFields e.isFrame SpinorPair}
    (hp : ∀ t, ⇑(p t) = extendedSection (0, z t)) (hρ : ∀ t, ⇑(ρ t) = extendedSection
      (0, gaugeVelocity e.isFrame u c z t + rayGradient e.isFrame u q s (z t))) :
    ∃ v r : ℝ → FrameFields e.isFrame SpinorPair,
      (∀ t, ⇑(v t) = extendedSection (0, gaugeField e.isFrame u
        (fun y => Complex.exp (coclosedPhase κ c p t y * Complex.I)) (z t))) ∧
      (∀ t, ⇑(r t) = extendedSection (0, turnField e.isFrame u
        (fun y => Complex.exp (coclosedPhase κ c p t y * Complex.I))
          (extendedSection.symm ⇑(ρ t)).2)) ∧
      (∀ t, κ (v t) = 0) ∧
      (∀ t, extendedSection (fun y =>
        (c t y - 2 * deriv (fun s => coclosedPhase κ c p s y) t) / 2, 0) = ⇑(κ (r t - F (v t)))) ∧
      ∀ n t, HasDerivAt (fun s => hT.embed n (v s)) (hT.embed n
        (freeOperator hn (v t) + coclosedVelocity hn κ (v t) (r t - F (v t)))) t := by
  obtain rfl : p = fun t => pairSection e.isFrame (isSmoothField_slice hz t) :=
    funext fun t => FrameFields.ext' (hp t)
  have hps : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      ⇑(pairSection e.isFrame (isSmoothField_slice hz t)) :=
    isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hz⟩
  have hθ := hκ.contMDiff_coclosedPhase hc hu hu0 hps
  set θ := coclosedPhase κ c fun t => pairSection e.isFrame (isSmoothField_slice hz t) with hθ'
  have hW : IsSmoothFamily fun t =>
      gaugeField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (z t) :=
    isSmoothFamily_gaugeField e.isFrame hu hu0 hz (G := fun t y => Complex.exp (θ t y * Complex.I))
      ((show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) from
        (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hθ)
          fun t y => Complex.norm_exp_ofReal_mul_I _
  have hg (t : ℝ) : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice hθ t) 1
  have hr (t : ℝ) := isSmoothField_turnField (he := e.isFrame) hn (hg t)
    (isSmoothExtended_symm (ρ t).contMDiff).2
  have h0 (t : ℝ) : κ (pairSection e.isFrame (isSmoothField_slice hW t)) = 0 :=
    hκ.apply_gaugeField (isSmoothField_slice hz t) (fun y => rfl) (isSmoothField_slice hW t)
  refine ⟨fun t => pairSection e.isFrame (isSmoothField_slice hW t),
    fun t => pairSection e.isFrame (hr t), fun t => rfl, fun t => rfl, h0, ?_⟩
  have h1 (t : ℝ) := hκ.hasDerivAt_pairSection hu hu0 hF hW h0
    (c := fun t y => c t y - 2 * deriv (fun s => θ s y) t) (t := t)
    ((contMDiff_slice hc t).sub (contMDiff_const.mul (contMDiff_slice (contMDiff_timeDeriv hθ) t)))
    (hκ.integral_coclosedPhase hc hu hu0 hps t) (r := pairSection e.isFrame (hr t)) (by
      rw [gaugeVelocity_gaugeField hu0 (contMDiff_slice hc t) hθ hz,
        rayGradient_gaugeField hu hu0 hq (hg t) s (isSmoothField_slice hz t), ← turnField_add,
        pairSection, FrameFields.coe_mk, hρ, LinearEquiv.symm_apply_apply])
  exact ⟨fun t => (h1 t).1, fun n t => (h1 t).2 n⟩

/-- The limits of the sections after the gauge transformations. -/
theorem IsExactPart.exists_limit (hκ : IsExactPart hT κ) {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q) {s : ℝ}
    {F : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair}
    (hF : ∀ v, ⇑(F v) = extendedSection (rayField e.isFrame u q s (extendedSection.symm ⇑v)) +
      ⇑(freeOperator hn v)) {N : ℕ → Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair)} (hN : ∀ n, ContDiff ℝ ∞ (N n))
    (hNF : ∀ n v, N n (hT.embed (n + 2) v) = hT.embed (n + 2) (F v)) {c : ℕ → ℝ → Y → ℝ}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    {c₀ : ℝ → Y → ℝ}
    (hc₀ : TendstoLocallyUniformly (fun n (p : ℝ × Y) => c n p.1 p.2) (fun p => c₀ p.1 p.2) atTop)
    {z : ℕ → ℝ → Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    {p ρ : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hp : ∀ n t, ⇑(p n t) = extendedSection (0, z n t)) (hρ : ∀ n t, ⇑(ρ n t) = extendedSection
      (0, gaugeVelocity e.isFrame u (c n) (z n) t + rayGradient e.isFrame u q s (z n t)))
    {x : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hx : Continuous x)
    (hpx : ∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (p k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 (x t)))
    (hρ0 : ∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (ρ k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 0)) :
    ∃ (v r : ℕ → ℝ → FrameFields e.isFrame SpinorPair) (w : ℝ → FrameFields e.isFrame SpinorPair),
      (∀ n t, ⇑(v n t) = extendedSection (0, gaugeField e.isFrame u
        (fun y => Complex.exp (coclosedPhase κ (c n) (p n) t y * Complex.I)) (z n t))) ∧
      (∀ n t, extendedSection (fun y =>
        (c n t y - 2 * deriv (fun s => coclosedPhase κ (c n) (p n) s y) t) / 2, 0) =
          ⇑(κ (r n t - F (v n t)))) ∧
      (∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (v k.1 k.2)) (atTop ×ˢ 𝓝 t)
        (𝓝 (hT.embed 2 (w t)))) ∧
      (∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (r k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 0)) ∧
      (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (w t)) ∧
      (∀ n t, HasDerivAt (fun s => hT.embed n (w s))
        (hT.embed n (freeOperator hn (w t) - coclosedVelocity hn κ (w t) (F (w t)))) t) ∧
      ∀ t, extendedFunction e (w t) = 0 ∧ κ (w t) = 0 := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  choose v r hv hr hκv hcv hv' using fun n =>
    hκ.exists_coclosed hu hu0 hq hF (hc n) (hz n) (hp n) (hρ n)
  obtain ⟨Φ, Ψ, hΦ, hΨ, hΦΨ⟩ := hκ.exists_gaugeMap hu hu0
  obtain ⟨hm, hm'⟩ := tendsto_meanPhase (e := e) (fun n => (hc n).continuous) hc₀
  have hl (t : ℝ) : Tendsto (fun k : ℕ × ℝ => hT.embed 2 (v k.1 k.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (Φ (meanPhase e c₀ t, x t))) :=
    ((hΦ.tendsto _).comp ((hm' t).prodMk_nhds (hpx t))).congr fun k =>
      ((hΦΨ (hp k.1 k.2) fun y => rfl).1 (hv k.1 k.2)).symm
  have hr0 (t : ℝ) : Tendsto (fun k : ℕ × ℝ => hT.embed 2 (r k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
    have h1 := (isBoundedBilinearMap_apply (𝕜 := ℝ).continuous.tendsto
      (Ψ (meanPhase e c₀ t, x t), 0)).comp (((hΨ.tendsto _).comp
        ((hm' t).prodMk_nhds (hpx t))).prodMk_nhds (hρ0 t))
    rw [map_zero] at h1
    refine h1.congr fun k => ((hΦΨ (hp k.1 k.2) fun y => rfl).2
      (k := (extendedSection.symm ⇑(ρ k.1 k.2)).2) ?_ (hr k.1 k.2)).symm
    rw [hρ, LinearEquiv.symm_apply_apply]
  obtain ⟨w, hw, hws, hw'⟩ := hκ.exists_section hu hu0 hN hNF (fun k t => hv' k 2 t)
    (hΦ.comp (hm.prodMk hx)) hl hr0
  replace hw (t : ℝ) : hT.embed 2 (w t) = Φ (meanPhase e c₀ t, x t) := hw t
  have h0 {A : End ℝ (FrameFields e.isFrame SpinorPair)} (hA : hT.IsScaleBounded 2 2 A)
      (h : ∀ n t, A (v n t) = 0) (t : ℝ) : A (w t) = 0 := by
    have h1 := ((SolvableOperator.scaleMap hA).continuous.tendsto _).comp (hl t)
    simp only [Function.comp_def, SolvableOperator.scaleMap_embed, h, map_zero] at h1
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    rw [← hw, SolvableOperator.scaleMap_embed] at h2
    exact hT.embed_injective 2 (h2.trans (map_zero _).symm)
  refine ⟨v, r, w, hv, hcv, fun t => by rw [hw]; exact hl t, hr0, hws, hw', fun t =>
    ⟨h0 (isScaleBounded_extendedFunction hj 2) (fun n t => FrameFields.ext'
      ((coe_extendedFunction (hv n t)).trans (map_zero extendedSection))) t,
        h0 ((hT.isScaleBounded_id (Nat.le_succ 2)).comp (hκ.isScaleBounded 2)) hκv t⟩⟩

end MonopoleFloer
