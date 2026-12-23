/-
Gauge transformations on the cylinder after which the forms are co-closed in the slices.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.Sobolev.CoclosedFlow

/-!
# Co-closed slices

A smooth configuration on the cylinder has a gauge transformation `exp (i θ)` after which the forms
are co-closed in every slice, and the component of the connection in the direction of the time has
mean zero.

## Main definition

* `MonopoleFloer.coclosedPhase κ c p`: the function `θ`.

## Main results

* `MonopoleFloer.gaugeVelocity_gaugeField`: the equations are gauge equivariant.
* `MonopoleFloer.IsExactPart.apply_gaugeField`, `MonopoleFloer.IsExactPart.integral_coclosedPhase`:
  the two properties.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The velocity is gauge equivariant.** -/
theorem gaugeVelocity_gaugeField (hu0 : ∀ x, u x ≠ 0) {c θ : ℝ → Y → ℝ} {t : ℝ}
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c t))
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    {z : ℝ → Field Y} (hz : IsSmoothFamily z) :
    gaugeVelocity e.isFrame u (fun t y => c t y - 2 * deriv (fun s => θ s y) t)
        (fun t => gaugeField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (z t)) t =
      turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I))
        (gaugeVelocity e.isFrame u c z t) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => deriv (fun s => θ s y) t :=
    (FarTopology.InstantonClosed.contMDiff_timeDeriv hθ).comp (contMDiff_const.prodMk contMDiff_id)
  have h2 : (fun y => (c t y - 2 * deriv (fun s => θ s y) t) / 2) =
      (fun y => c t y / 2) + (1 : ℝ) • fun y => -deriv (fun s => θ s y) t := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [gaugeVelocity, gaugeVelocity, timeDeriv_gaugeField_exp e.isFrame hu0 hθ hz t, turnField_add,
    ← orbitDirection_gaugeField hu0, h2, orbitDirection_add_smul (hc.div_const 2) h1.neg, one_smul]
  abel

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {κ : End ℝ (FrameFields e.isFrame SpinorPair)}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The function of the gauge transformation after which the forms are co-closed is smooth. -/
private theorem contMDiff_of_forall_eq {v : FrameFields e.isFrame SpinorPair} {f : Y → ℝ} {r : ℝ}
    (hf : ∀ y, f y = r - (extendedSection.symm ⇑v).1 y) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
  rw [funext hf]
  exact contMDiff_const.sub (isSmoothExtended_symm v.contMDiff).1

/-- The section of the transform. -/
private theorem IsExactPart.pairSection_gaugeField (hκ : IsExactPart hT κ) {x : Field Y}
    (hx : IsSmoothField x) {f : Y → ℝ} {r : ℝ}
    (hf : ∀ y, f y = r - (extendedSection.symm ⇑(κ (pairSection e.isFrame hx))).1 y)
    (hy : IsSmoothField (gaugeField e.isFrame u (fun y => Complex.exp (f y * Complex.I)) x))
    (hy' : IsSmoothField (turnField e.isFrame u (fun y => Complex.exp (f y * Complex.I)) x)) :
    pairSection e.isFrame hy =
      pairSection e.isFrame hy' + freeOperator hn (κ (pairSection e.isFrame hx)) := by
  set p := pairSection e.isFrame hx with hp
  set ξ := (extendedSection.symm ⇑(κ p)).1 with hξ
  have hfs := contMDiff_of_forall_eq hf
  have h1 : ⇑(κ p) = extendedSection (ξ, 0) := by
    conv_lhs => rw [← hκ.extendedFunction_apply]
    exact coe_extendedFunction (extendedSection.apply_symm_apply _).symm
  have h2 (k : Fin 3) (y : Y) : frameDeriv e.toFun k f y = -frameDeriv e.toFun k ξ y := by
    have h3 := frameDeriv_fun_add e.toFun k (hfs.mdifferentiableAt (x := y) (by simp))
      ((isSmoothExtended_symm (κ p).contMDiff).1.mdifferentiableAt (by simp))
    rw [funext fun y => eq_sub_iff_add_eq.1 (hf y), FrameHodge.frameDeriv_constant] at h3
    exact eq_neg_of_add_eq_zero_left h3.symm
  refine FrameFields.ext' ?_
  rw [FrameFields.coe_add, coe_freeOperator_function h1, pairSection, pairSection,
    FrameFields.coe_mk, FrameFields.coe_mk, ← map_add]
  refine congrArg extendedSection (Prod.ext (by simp) (Prod.ext
    (funext fun y => funext fun k => ?_) (funext fun y => ?_)))
  · simp [gaugeField_exp_fst hfs, h2, orbitDirection, turnField]
  · simp [orbitDirection, spinorSMul, turnField, gaugeField]

/-- **The forms are co-closed** after the gauge transformation. -/
theorem IsExactPart.apply_gaugeField (hκ : IsExactPart hT κ) {x : Field Y} (hx : IsSmoothField x)
    {f : Y → ℝ} {r : ℝ}
    (hf : ∀ y, f y = r - (extendedSection.symm ⇑(κ (pairSection e.isFrame hx))).1 y)
    (hy : IsSmoothField (gaugeField e.isFrame u (fun y => Complex.exp (f y * Complex.I)) x)) :
    κ (pairSection e.isFrame hy) = 0 := by
  have hy' := isSmoothField_turnField (he := e.isFrame) hn
    (by simpa using exp_mem_gaugeGroup (contMDiff_of_forall_eq hf) 1) hx
  have h1 : pairSection e.isFrame hy' - spinorPart e (pairSection e.isFrame hy') =
      pairSection e.isFrame hx - spinorPart e (pairSection e.isFrame hx) := FrameFields.ext' (by
    rw [FrameFields.coe_sub, FrameFields.coe_sub,
      spinorPart_eq (w := (0, _)) (v := pairSection e.isFrame hy') rfl,
      spinorPart_eq (w := (0, x)) (v := pairSection e.isFrame hx) rfl, pairSection, pairSection,
      FrameFields.coe_mk, FrameFields.coe_mk, ← map_sub, ← map_sub]
    refine congrArg extendedSection (Prod.ext (by simp) (Prod.ext rfl (funext fun y => by simp))))
  have h2 := congrArg κ h1
  rw [map_sub, map_sub, hκ.apply_spinorPart, hκ.apply_spinorPart, sub_zero, sub_zero] at h2
  rw [hκ.pairSection_gaugeField hx hf hy hy', map_add, h2, hκ.apply_freeOperator _
    (hκ.integral_eq_zero _), hκ.extendedFunction_apply, add_neg_cancel]

variable (e) in
/-- The primitive of the mean of the functions `c t / 2`. -/
def meanPhase (c : ℝ → Y → ℝ) (t : ℝ) : ℝ :=
  (2 * (frameVolume e.toFun).real univ)⁻¹ * ∫ s in 0..t, ∫ y, c s y ∂frameVolume e.toFun

variable (κ) in
/-- The function `θ` of the gauge transformation `exp (i θ)` after which the forms are co-closed.
The configuration has the component `c` in the direction of the time, and the sections `p`. -/
def coclosedPhase (c : ℝ → Y → ℝ) (p : ℝ → FrameFields e.isFrame SpinorPair) (t : ℝ) (y : Y) : ℝ :=
  meanPhase e c t - (extendedSection.symm ⇑(κ (p t))).1 y

variable {c : ℝ → Y → ℝ} (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
include hc

/-- The primitive of the mean, and its derivative. -/
theorem hasDerivAt_meanPhase : ContDiff ℝ ∞ (meanPhase e c) ∧ ∀ t, HasDerivAt (meanPhase e c)
    ((2 * (frameVolume e.toFun).real univ)⁻¹ * ∫ y, c t y ∂frameVolume e.toFun) t := by
  have hfin := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have h1 : ContDiff ℝ ∞ fun t => ∫ y, c t y ∂frameVolume e.toFun := by
    have h := ParametricManifoldIntegral.contDiffOn_integral (μ := frameVolume e.toFun)
      (w := fun _ => 1) isOpen_univ continuous_const (hc.contMDiffOn (s := univ ×ˢ univ))
    simpa only [one_smul, contDiffOn_univ] using h
  have h2 (t : ℝ) : HasDerivAt (meanPhase e c)
      ((2 * (frameVolume e.toFun).real univ)⁻¹ * ∫ y, c t y ∂frameVolume e.toFun) t :=
    (h1.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul _
  exact ⟨contDiff_infty_iff_deriv.2 ⟨fun t => (h2 t).differentiableAt, by
    rw [funext fun t => (h2 t).deriv]
    exact contDiff_const.mul h1⟩, h2⟩

variable [T2Space Y] [ConnectedSpace Y] (hκ : IsExactPart hT κ)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {p : ℝ → FrameFields e.isFrame SpinorPair}
  (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t))
include hκ hu hu0 hp

/-- The function of the gauge transformation is smooth. -/
theorem IsExactPart.contMDiff_coclosedPhase : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun x : ℝ × Y => coclosedPhase κ c p x.1 x.2 := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hs := hasSmoothCore_freeOperator hu hu0 hn hT
  have h1 : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(κ (p t)) :=
    (hj.isSmoothFamily_iff hs).2 fun n => by
      have h2 (t : ℝ) : hT.embed n (κ (p t)) = SolvableOperator.scaleMap
          ((hT.isScaleBounded_id n.le_succ).comp (hκ.isScaleBounded n)) (hT.embed n (p t)) :=
        (SolvableOperator.scaleMap_embed _ _).symm
      simp only [h2]
      exact (ContinuousLinearMap.contDiff _).comp ((hj.isSmoothFamily_iff hs).1 hp n)
  exact ((hasDerivAt_meanPhase hc).1.contMDiff.comp contMDiff_fst).sub (isSmoothFamily_triple h1).1

/-- **The component in the direction of the time** has mean zero after the gauge transformation. -/
theorem IsExactPart.integral_coclosedPhase (t : ℝ) :
    ∫ y, (c t y - 2 * deriv (fun s => coclosedPhase κ c p s y) t) ∂frameVolume e.toFun = 0 := by
  have hθ := hκ.contMDiff_coclosedPhase hc hu hu0 hp
  have := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  have := isOpenPosMeasure_frameVolume e.isFrame
  set V := (frameVolume e.toFun).real univ with hV
  have hV0 : V ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
  have h1 (t : ℝ) : ∫ y, coclosedPhase κ c p t y ∂frameVolume e.toFun = V * meanPhase e c t := by
    have h2 := (isSmoothExtended_symm (κ (p t)).contMDiff).1.continuous
    simp only [coclosedPhase]
    rw [integral_sub (integrable_const _) (integrable_frameVolume e.isFrame h2),
      hκ.integral_eq_zero, integral_const, sub_zero, smul_eq_mul]
  have h2 := (hasDerivAt_integral e.isFrame hθ t).unique
    ((((hasDerivAt_meanPhase hc).2 t).const_mul V).congr_of_eventuallyEq (.of_forall h1))
  have h3 := (contMDiff_slice (contMDiff_timeDeriv hθ) t).continuous
  have h4 : Continuous (c t) := (hc.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  rw [integral_sub (integrable_frameVolume e.isFrame h4)
    ((integrable_frameVolume e.isFrame h3).const_mul 2), integral_const_mul, h2, ← hV]
  field_simp
  ring

omit [ConnectedSpace Y] hc hp hκ in
/-- The section of a variation after a gauge transformation. -/
private theorem embed_turnField {B : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair)} (hB : IsOrbitProduct hT 2 B)
    {g : FrameFields e.isFrame SpinorPair} {f : Y → ℝ} (hg : (extendedSection.symm ⇑g).1 = f)
    {h : Field Y} (hh : IsSmoothField h)
    (hy : IsSmoothField (turnField e.isFrame u (fun y => Complex.exp (f y * Complex.I)) h)) :
    hT.embed 2 (pairSection e.isFrame hy) =
      NormedSpace.exp (B (hT.embed 2 g)) (hT.embed 2 (pairSection e.isFrame hh)) := by
  refine (hB.exp_apply hu hu0 (f := g) (v := pairSection e.isFrame hh)
    (w := pairSection e.isFrame hy) ?_).symm
  rw [hg, pairSection, pairSection, FrameFields.coe_mk, FrameFields.coe_mk,
    LinearEquiv.symm_apply_apply]
  rfl

omit hc hp in
/-- **The gauge transformations are continuous** in the second order. -/
theorem IsExactPart.exists_gaugeMap :
    ∃ (Φ : ℝ × Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair))
      (Ψ : ℝ × Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair)), Continuous Φ ∧ Continuous Ψ ∧
      ∀ {x : Field Y} {p : FrameFields e.isFrame SpinorPair} {f : Y → ℝ} {r : ℝ},
        ⇑p = extendedSection (0, x) → (∀ y, f y = r - (extendedSection.symm ⇑(κ p)).1 y) →
          (∀ {v : FrameFields e.isFrame SpinorPair}, ⇑v = extendedSection
            (0, gaugeField e.isFrame u (fun y => Complex.exp (f y * Complex.I)) x) →
              hT.embed 2 v = Φ (r, hT.embed 2 p)) ∧
          ∀ {h v : FrameFields e.isFrame SpinorPair} {k : Field Y}, ⇑h = extendedSection (0, k) →
            ⇑v = extendedSection
              (0, turnField e.isFrame u (fun y => Complex.exp (f y * Complex.I)) k) →
                hT.embed 2 v = Ψ (r, hT.embed 2 p) (hT.embed 2 h) := by
  obtain ⟨B, hB⟩ := exists_isOrbitProduct hu hu0 (hT := hT) le_rfl
  have h1 : hT.IsScaleBounded 2 2 κ :=
    (hT.isScaleBounded_id (Nat.le_succ 2)).comp (hκ.isScaleBounded 2)
  have h2 : hT.IsScaleBounded 2 2 (freeOperator hn ∘ₗ κ) :=
    (hT.isScaleBounded_self 2).comp (hκ.isScaleBounded 2)
  let k : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
  let Ψ (p : ℝ × Completion (FrameFields e.isFrame SpinorPair)) :=
    NormedSpace.exp (B (p.1 • hT.embed 2 k - SolvableOperator.scaleMap h1 p.2))
  have hΨ : Continuous Ψ := (continuous_iff_continuousAt.2 fun L =>
    (NormedSpace.exp_analytic (𝕂 := ℝ) L).continuousAt).comp (B.continuous.comp
      ((continuous_fst.smul continuous_const).sub
        ((SolvableOperator.scaleMap h1).continuous.comp continuous_snd)))
  have h4 {x : Field Y} (hx : IsSmoothField x) {f : Y → ℝ} {r : ℝ}
      (hf : ∀ y, f y = r - (extendedSection.symm ⇑(κ (pairSection e.isFrame hx))).1 y) {h : Field Y}
      (hh : IsSmoothField h)
      (hy : IsSmoothField (turnField e.isFrame u (fun y => Complex.exp (f y * Complex.I)) h)) :
      hT.embed 2 (pairSection e.isFrame hy) =
        Ψ (r, hT.embed 2 (pairSection e.isFrame hx)) (hT.embed 2 (pairSection e.isFrame hh)) := by
    have h5 := embed_turnField hu hu0 hB (g := r • k - κ (pairSection e.isFrame hx)) (f := f)
      (funext fun y => by
        have h5 : extendedSection.symm ⇑k = (1, 0) := LinearEquiv.symm_apply_apply _ _
        rw [FrameFields.coe_sub, FrameFields.coe_smul, map_sub, map_smul, h5, hf]
        simp) hh hy
    rw [h5, map_sub, map_smul]
    simp only [Ψ, SolvableOperator.scaleMap_embed]
  have h5 {x : Field Y} {p : FrameFields e.isFrame SpinorPair} (hp : ⇑p = extendedSection (0, x)) :
      ∃ hx : IsSmoothField x, pairSection e.isFrame hx = p := by
    have h6 := (isSmoothExtended_symm p.contMDiff).2
    rw [hp, LinearEquiv.symm_apply_apply] at h6
    exact ⟨h6, FrameFields.ext' hp.symm⟩
  refine ⟨fun p => Ψ p p.2 + SolvableOperator.scaleMap h2 p.2, Ψ, (hΨ.clm_apply continuous_snd).add
    ((SolvableOperator.scaleMap h2).continuous.comp continuous_snd), hΨ, fun {x p f r} hp hf => ?_⟩
  obtain ⟨hx, rfl⟩ := h5 hp
  refine ⟨fun {v} hv => ?_, fun {h v k} hh hv => ?_⟩
  · obtain ⟨hy, rfl⟩ := h5 hv
    have hy' := isSmoothField_turnField (he := e.isFrame) hn
      (by simpa using exp_mem_gaugeGroup (contMDiff_of_forall_eq hf) 1) hx
    have h6 : SolvableOperator.scaleMap h2 (hT.embed 2 (pairSection e.isFrame hx)) =
        hT.embed 2 (freeOperator hn (κ (pairSection e.isFrame hx))) :=
      SolvableOperator.scaleMap_embed h2 _
    rw [hκ.pairSection_gaugeField hx hf hy hy', map_add, h4 hx hf hx hy', ← h6]
  · obtain ⟨hk, rfl⟩ := h5 hh
    obtain ⟨hy, rfl⟩ := h5 hv
    exact h4 hx hf hk hy

end MonopoleFloer
