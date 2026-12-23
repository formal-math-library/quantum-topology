/-
Lines on the blow-up in Coulomb gauge are trajectories.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TimePrimitive
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Limits.CoulombGauge
import Canon.Lemmas.MonopoleFloer.Limits.CoulombRest
import Canon.Lemmas.MonopoleFloer.Limits.Ends
import Canon.Lemmas.MonopoleFloer.Reducible.FixedEquation

/-!
# Lines as trajectories

A line on the blow-up in Coulomb gauge is a trajectory, after gauge transformations which depend on
the time.  If the line converges at both ends, so do the gauge transformations, and the trajectory
runs between critical points.

## Main results

* `MonopoleFloer.IsSmoothLine.exists_isTrajectoryOn`: lines are trajectories on sets of times.
* `MonopoleFloer.IsFiniteLine.exists_tendsSmoothly_primitive`: primitives of the function of a line.
* `MonopoleFloer.IsRatedLine.exists_isTrajectory_of_tendsto`: **lines with limits are trajectories**
  between critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction direction_sq_add_sq_add_sq norm_spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Lines on the blow-up are trajectories** after gauge transformations which depend on the
time. -/
theorem IsSmoothLine.exists_isTrajectoryOn {q : ℝ → Field Y → Field Y}
    (hq : ∀ t, IsTame e.isFrame u (q t)) {I : Set ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun t => coulombField e.isFrame u 1 (q t)) I v)
    (h0 : ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius) :
    ∃ θ : ℝ → Y → ℝ, θ 0 = 0 ∧
      (∀ t y, HasDerivAt (fun s => θ s y) (-(extendedSection.symm ⇑(v t)).1 y) t) ∧
      IsCoulombPath u (fun t => (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).gauge e.isFrame
        u fun y => Complex.exp ((-θ t y : ℝ) * Complex.I)) θ v ∧
      IsTrajectoryOn e.isFrame u q I fun t => (pairPoint e.toFun (extendedSection.symm
        ⇑(v t)).2).gauge e.isFrame u fun y => Complex.exp ((-θ t y : ℝ) * Complex.I) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hξ := (isSmoothLine_iff.1 hv).1
  have h0' (t : ℝ) := ne_zero_of_radius_pairPoint_nonneg (h0 t)
  have hcs := hv.isSmoothTangentPath h0'
  have hcd {t : ℝ} (ht : t ∈ I) := hv.hasDerivAt_pairPoint h0' ht
  have hz (t : ℝ) := (isSmoothExtended_symm (v t).contMDiff).2
  have hcc (t : ℝ) := isConfiguration_pairPoint e.isFrame (hz t) (h0 t)
  obtain ⟨θ, hθ, hθ0, hθd⟩ := FarTopology.InstantonClosed.exists_timePrimitive
    (f := fun t y => -(extendedSection.symm ⇑(v t)).1 y) hξ.neg (g := 0) contMDiff_const
  set c : ℝ → BlownUp Y := fun t => pairPoint e.toFun (extendedSection.symm ⇑(v t)).2
  have hθ' : FarTopology.InstantonClosed.IsSmoothFamily fun t y => -θ t y := hθ.neg
  have hg (t : ℝ) : (fun y => Complex.exp ((-θ t y : ℝ) * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice hθ' t) 1
  have hγ : IsSmoothFamily fun t => gaugeField e.isFrame u
      (fun y => Complex.exp ((-θ t y : ℝ) * Complex.I)) ((c t).form, (c t).spinor) :=
    isSmoothFamily_gaugeField e.isFrame hu hu0 hcs.1
      (G := fun t y => Complex.exp ((-θ t y : ℝ) * Complex.I)) ((show ContDiff ℝ ∞ fun t : ℝ =>
        Complex.exp (t * Complex.I) from (Complex.ofRealCLM.contDiff.mul
          contDiff_const).cexp).comp_contMDiff hθ') fun t y => Complex.norm_exp_ofReal_mul_I _
  refine ⟨θ, funext hθ0, hθd, ⟨hθ, fun t => ?_⟩, ⟨hγ, hcs.2⟩,
    fun t => (hcc t).gauge hn (hg t) hu0, fun t ht => ?_⟩
  · have h1 := gauge_inv_gauge (he := e.isFrame) hu0 (hg t) (c t)
    have h2 : (fun y => (Complex.exp ((-θ t y : ℝ) * Complex.I))⁻¹) =
        fun y => Complex.exp (θ t y * Complex.I) := funext fun y => by
      rw [← Complex.exp_neg]
      simp
    rw [h2] at h1
    rw [h1, toPair_pairPoint e.isFrame (hz t) (ne_zero_of_radius_pairPoint_nonneg (h0 t))]
    refine (extendedSection.apply_symm_apply _).symm.trans (congrArg extendedSection
      (Prod.ext (funext fun y => ?_) rfl))
    exact (neg_eq_iff_eq_neg.2 (hθd t y).deriv).symm
  · set V := blownGradient e.isFrame u (q t) (c t)
    set ξ := (extendedSection.symm ⇑(v t)).1
    have h1 : timeDeriv 1 (fun t => ((coordinates c t).1, (coordinates c t).2.2)) t =
        -((V.1, V.2.2) +
          orbitDirection e.isFrame u ((coordinates c t).1, (coordinates c t).2.2) ξ) := by
      have h1 := hasDerivAt_timeDeriv hcs.1 t
      exact Prod.ext (funext fun y => (h1 y).1.unique ((hcd ht).2 y).1)
        (funext fun y => (h1 y).2.unique ((hcd ht).2 y).2)
    have h2 : (fun y => -deriv (fun s => -θ s y) t) = (0 : Y → ℝ) + (-1 : ℝ) • ξ :=
      funext fun y => by simp [deriv.fun_neg, (hθd t y).deriv, ξ]
    have h3 := timeDeriv_gaugeField_exp e.isFrame hu0 (θ := fun t y => -θ t y) hθ' hcs.1 t
    rw [h1, h2, orbitDirection_add_smul (f := 0) (g := ξ) contMDiff_const (contMDiff_slice hξ t),
      orbitDirection_zero, orbitDirection_gaugeField hu0, zero_add, neg_one_smul, sub_neg_eq_add,
      ← turnField_add, neg_add, neg_add_cancel_right, turnField_neg] at h3
    have h4 := hasDerivAt_timeDeriv hγ t
    rw [blownGradient_gauge hu hu0 (hq t) (hg t) (hcc t).1]
    refine Prod.ext (funext₂ fun y k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · exact (hasDerivAt_pi.1 (h4 y).1 k).deriv.trans (congrFun₂ (congrArg Prod.fst h3) y k)
    · exact (hcd ht).1.deriv.trans (congrArg Neg.neg (add_zero _))
    · exact (h4 y).2.deriv.trans (congrFun (congrArg Prod.snd h3) y)

variable [ConnectedSpace Y] {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
include hq

/-- **Primitives of the function of a line** converge at both ends, if the functional is Morse near
the ends of the line. -/
theorem IsFiniteLine.exists_tendsSmoothly_primitive {Ω : Set (Field Y)}
    (hM : IsMorse e.isFrame u q Ω) {A : ℝ} {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hw : IsFiniteLine u (fun _ => q) A univ w)
    (hΩ : ∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(w t)).2 ∈ Ω)
    {θ : ℝ → Y → ℝ} (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ)
    (hd : ∀ t y, HasDerivAt (fun s => θ s y) (-(extendedSection.symm ⇑(w t)).1 y) t) :
    ∃ θ₀ θ₁ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁ ∧
      TendsSmoothly e.toFun atBot θ θ₀ ∧ TendsSmoothly e.toFun atTop θ θ₁ := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨x, x', hx, hx', μ, hμ, h⟩ := hw.exists_limits hu hu0 (hT := hT) hq hM hΩ
  have hP (n : ℕ) : ∃ L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair), ∀ v : FrameFields e.isFrame SpinorPair,
        L (hT.embed n v) = hT.embed n (pairProjection e v - v) := by
    obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (e := e) hj
      (Z := fun _ => pairValue) contMDiff_const
    exact ⟨SolvableOperator.scaleMap (h1 n).1 - .id ℝ _, fun v => by
      rw [map_sub]
      exact congrArg (· - _) (SolvableOperator.scaleMap_embed (h1 n).1 v)⟩
  choose L hL using hP
  have hp (v : FrameFields e.isFrame SpinorPair) :
      ⇑(pairProjection e v - v) = extendedSection (-(extendedSection.symm ⇑v).1, 0) :=
    (congrArg₂ (· - ·) (coe_pairProjection v) (extendedSection.apply_symm_apply ⇑v).symm).trans
      ((map_sub extendedSection _ _).symm.trans (congrArg extendedSection
        (Prod.ext (zero_sub _) (sub_self _))))
  have h0 {x : FrameFields e.isFrame SpinorPair}
      (hx : pairField e.isFrame u q (extendedSection.symm ⇑x) = 0) (n : ℕ) :
      L n (hT.embed n x) = 0 := by
    have h1 := ((pairField_eq_zero_iff hu hu0 hq (isSmoothExtended_symm x.contMDiff)).1 hx).1
    have h2 : pairProjection e x - x = 0 := FrameFields.ext' (by
      rw [hp, h1, neg_zero]
      exact map_zero extendedSection)
    rw [hL, h2, map_zero]
  have hr : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection (θ t, (0 : Field Y)) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hθ, contMDiff_const, contMDiff_const⟩
  let r (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hr t)
  obtain ⟨Θ, Θ', hΘ⟩ := SemilinearFlow.exists_tendsto_embed
    (hasSmoothCore_freeOperator hu hu0 hn hT) (p := r) (w := fun t => pairProjection e (w t) - w t)
    (fun n => by
      simp only [← hL]
      exact (L n).continuous.comp (hj.continuous_embed hw.isSmoothFamily n))
    (fun n t => hj.hasDerivAt_embed hr (fun y => by
      rw [hp]
      exact hasDerivAt_extendedSection_iff.2
        ⟨hd t y, hasDerivAt_const t _, hasDerivAt_const t _⟩) n) hμ fun n => by
      obtain ⟨C, hC⟩ := h n
      refine ⟨‖L n‖ * C, fun t => ?_⟩
      rw [mul_assoc, ← hL]
      rcases le_total t 0 with ht | ht
      · rw [← sub_zero (L n _), ← h0 hx, ← map_sub]
        exact (L n).le_opNorm_of_le ((hC t).1 ht)
      · rw [← sub_zero (L n _), ← h0 hx', ← map_sub]
        exact (L n).le_opNorm_of_le ((hC t).2 ht)
  have key {l : Filter ℝ} {Θ : FrameFields e.isFrame SpinorPair}
      (hΘ : ∀ n, Tendsto (fun t => hT.embed n (r t)) l (𝓝 (hT.embed n Θ))) :
      TendsSmoothly e.toFun l θ (extendedSection.symm ⇑Θ).1 := by
    have h1 := (tendsSmoothly_triple (hj.tendsSmoothly hΘ)).1
    have h2 (t : ℝ) : (extendedSection.symm ⇑(r t)).1 = θ t :=
      congrArg Prod.fst (extendedSection.symm_apply_apply _)
    simpa only [h2] using h1
  exact ⟨_, _, (isSmoothExtended_symm Θ.contMDiff).1, (isSmoothExtended_symm Θ'.contMDiff).1,
    key fun n => (hΘ n).1, key fun n => (hΘ n).2⟩

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

omit hu hq in
/-- The points of a line converge if the line and the functions do. -/
private theorem tendsToPoint_gauge (hj : IsJetScale hT) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (h0 : ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius) {l : Filter ℝ}
    [l.NeBot] [l.IsCountablyGenerated] {x : FrameFields e.isFrame SpinorPair}
    (hx : ∀ m, Tendsto (fun t => hT.embed m (v t)) l (𝓝 (hT.embed m x))) {θ : ℝ → Y → ℝ}
    (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) {Θ : Y → ℝ}
    (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Θ) (hl : TendsSmoothly e.toFun l θ Θ) :
    0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius ∧
      TendsToPoint e.toFun l (fun t => (pairPoint e.toFun (extendedSection.symm
        ⇑(v t)).2).gauge e.isFrame u fun y => Complex.exp ((-θ t y : ℝ) * Complex.I))
          ((pairPoint e.toFun (extendedSection.symm ⇑x).2).gauge e.isFrame u fun y =>
            Complex.exp ((-Θ y : ℝ) * Complex.I)) := by
  have h1 := (tendsSmoothly_triple (hj.tendsSmoothly hx)).2
  have hz (t : ℝ) := (isSmoothExtended_symm (v t).contMDiff).2
  have hxs := (isSmoothExtended_symm x.contMDiff).2
  have h2 : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius := by
    have h2 := FurtherProofs.MonopoleKnot.tendsto_integral_inner e.isFrame
      (fun t => (hz t).2.continuous) (fun t => (hz t).2.continuous) hxs.2.continuous
      hxs.2.continuous h1.2 h1.2
    simp only [real_inner_self_eq_norm_sq] at h2
    exact ge_of_tendsto' (((Real.continuous_sqrt.tendsto _).comp h2).sub_const 1) h0
  refine ⟨h2, ?_⟩
  have hθ' : FarTopology.InstantonClosed.IsSmoothFamily fun t y => -θ t y := hθ.neg
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have h3 : TendsSmoothly e.toFun l (fun t y => -θ t y) fun y => -Θ y := by
    have h3 := tendsSmoothly_smul e.isFrame (fun t => contMDiff_slice hθ t) hΘ
      (tendsto_const_nhds (x := (-1 : ℝ))) hl
    simp only [neg_one_smul] at h3
    exact h3
  have h4 := tendsToField_gaugeField e.isFrame hn (fun t => hg (contMDiff_slice hθ' t)) (hg hΘ.neg)
    (isSupClose_exp e.isFrame (fun t => contMDiff_slice hθ' t) hΘ.neg
      ((tendsSmoothly_iff_isSupClose e.isFrame (fun t => contMDiff_slice hθ' t) hΘ.neg).1 h3))
    hz hxs h1
  have h5 := tendsToPoint_blowUp e.isFrame
    (fun t => isSmoothField_gaugeField hn (hg (contMDiff_slice hθ' t)) (hz t))
    (isSmoothField_gaugeField hn (hg hΘ.neg) hxs) (fun h => ne_zero_of_radius_pairPoint_nonneg h2
      (funext fun y => norm_eq_zero.1 ((norm_spinorSMul (direction_sq_add_sq_add_sq e.isFrame u
        (hu0 y)) ((hg hΘ.neg).2 y) _).symm.trans (norm_eq_zero.2 (congrFun h y))))) h4
  simp only [blowUp_gaugeField hu0 (hg (contMDiff_slice hθ' _)), blowUp_gaugeField hu0 (hg hΘ.neg)]
    at h5
  exact ⟨h5.1, h5.2.1.sub_const 1, h5.2.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily e.isFrame u E}
  {ι : Type*} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- **Lines with limits are trajectories** between critical points, if the functional is Morse near
the ends. -/
theorem IsRatedLine.exists_isTrajectory_of_tendsto
    (hF : IsCoulombFlow hT b lam J 1 (fun ε => q + Q.map ε) N)
    {Ω : Set (Field Y)} (hM : IsMorse e.isFrame u q Ω) {A L : ℝ}
    {v w : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsRatedLine u q A L q v w)
    (hΩ : ∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(w t)).2 ∈ Ω)
    {x x' : FrameFields e.isFrame SpinorPair}
    (hx : ∀ m, Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m x)))
    (hx' : ∀ m, Tendsto (fun t => hT.embed m (v t)) atTop (𝓝 (hT.embed m x'))) :
    ∃ (γ : _) (θ : _) (a b : CriticalClass e.isFrame u q) (c c' : BlownUp Y),
      IsCoulombPath u γ θ v ∧ θ 0 = 0 ∧ IsCoulombGauge e.isFrame u γ θ ∧
      IsTrajectory e.isFrame u q a b γ ∧ a.IsRepresentedBy e.isFrame u q c ∧
      b.IsRepresentedBy e.isFrame u q c' ∧ ⇑x = extendedSection (0, c.toPair) ∧
      ⇑x' = extendedSection (0, c'.toPair) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hs := hv.toIsSmoothLine
  obtain ⟨θ, hθ0, hθd, hγv, hγ⟩ := hs.exists_isTrajectoryOn hu hu0 (fun _ => hq) hv.radius_nonneg
  obtain ⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩ := hv.isFiniteLine.exists_tendsSmoothly_primitive hu hu0 hq
    hM hΩ hγv.contMDiff fun t y => by
      rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
      exact hθd t y
  obtain ⟨hr, hγx⟩ := tendsToPoint_gauge hu0 hj hv.radius_nonneg hx hγv.contMDiff hθ₀ hl₀
  obtain ⟨hr', hγx'⟩ := tendsToPoint_gauge hu0 hj hv.radius_nonneg hx' hγv.contMDiff hθ₁ hl₁
  have h0 := hF.coulombField_eq_zero_of_tendsto hu hu0 (ε := 0) (v := v)
    (by simpa only [map_zero, add_zero] using hs)
    (fun t => ne_zero_of_radius_pairPoint_nonneg (hv.radius_nonneg t))
    (ne_zero_of_radius_pairPoint_nonneg hr) (ne_zero_of_radius_pairPoint_nonneg hr') (hx 2) (hx' 2)
  rw [map_zero, add_zero] at h0
  have key {x : FrameFields e.isFrame SpinorPair}
      (hr : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius)
      (h0 : coulombField e.isFrame u 1 q (extendedSection.symm ⇑x) = 0) :
      IsCriticalPoint e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2) ∧
        ⇑x = extendedSection (0, (pairPoint e.toFun (extendedSection.symm ⇑x).2).toPair) := by
    obtain ⟨h1, h2, -⟩ := (coulombField_eq_zero_iff hu hu0 hq hr).1 h0
    exact ⟨h2, (extendedSection.apply_symm_apply ⇑x).symm.trans (congrArg extendedSection
      (Prod.ext h1 (toPair_pairPoint e.isFrame (isSmoothExtended_symm x.contMDiff).2
        (ne_zero_of_radius_pairPoint_nonneg hr)).symm))⟩
  obtain ⟨hcx, hxe⟩ := key hr h0.1
  obtain ⟨hcx', hxe'⟩ := key hr' h0.2
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp ((-f y : ℝ) * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf.neg 1
  have ha : CriticalClass.IsRepresentedBy e.isFrame u q (Quot.mk _ ⟨_, hcx⟩) _ := ⟨hcx, rfl⟩
  have hb : CriticalClass.IsRepresentedBy e.isFrame u q (Quot.mk _ ⟨_, hcx'⟩) _ := ⟨hcx', rfl⟩
  have ht := (⟨hγ.isSmoothTangentPath, hγ.isConfiguration,
    fun t => hγ.tangentTimeDeriv_eq t trivial, ⟨_, ha.gauge hu hu0 hq (hg hθ₀), hγx⟩,
    ⟨_, hb.gauge hu hu0 hq (hg hθ₁), hγx'⟩⟩ : IsTrajectory e.isFrame u q _ _ _)
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto (hj.continuous_embed hs.isSmoothFamily 0) (hx' 0)
    (hx 0)
  exact ⟨_, θ, _, _, _, _, hγv, hθ0, hv.isCoulombGauge hu hu0 ht hγv
    ⟨C, fun t => (Completion.norm_coe (v t)).symm.trans_le (hC t)⟩, ht, ha, hb, hxe, hxe'⟩

end MonopoleFloer
