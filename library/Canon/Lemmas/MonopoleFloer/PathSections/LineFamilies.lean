/-
Families of trajectories from families of lines in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSolutions
import Canon.Lemmas.MonopoleFloer.Limits.IntervalTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.LineTrajectories
import Canon.Lemmas.MonopoleFloer.PathSections.ChainRule

/-!
# Families of trajectories from families of lines

A family of lines in Coulomb gauge, smooth in the parameters, the time and the point together, gives
a family of trajectories in temporal gauge.  Its velocities are the variations which the velocities
of the lines are in Coulomb gauge.

## Main results

* `MonopoleFloer.familyVelocity_eq_add_gaugeDirection`: the velocities.
* `MonopoleFloer.exists_isSmoothPathFamily_of_isSmoothLine`: **the families**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul imQCLM imQCLM_apply contMDiff_frameDeriv_family
  contMDiff_family_of_point)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- **Primitives in the time** of smooth families are smooth, if their values at time zero are. -/
theorem contMDiff_of_hasDerivAt {E M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f g : M × ℝ → V}
    (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ f) (h0 : ContMDiff I 𝓘(ℝ, V) ∞ fun x => g (x, 0))
    (hd : ∀ x t, HasDerivAt (fun t => g (x, t)) (f (x, t)) t) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ g := by
  have h1 : ContMDiff ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      fun q : (M × ℝ) × ℝ => (q.1.1, q.1.2 * q.2) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).smul contMDiff_snd)
  refine ((h0.comp contMDiff_fst).add (contMDiff_snd.smul (contMDiff_integral (hf.comp h1)))).congr
    fun x => ?_
  have hc : Continuous fun t => f (x.1, t) := hf.continuous.comp (Continuous.prodMk_right x.1)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x.2)
    (fun t _ => hd x.1 t) (hc.intervalIntegrable _ _)
  have h3 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => f (x.1, t)) x.2
  rw [mul_zero, mul_one, h2] at h3
  exact eq_add_of_sub_eq' h3.symm

section Families

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {z : P → Field Y}

/-- Gauge transformations which depend smoothly on parameters carry smooth families to smooth
families. -/
theorem isSmoothFamily_gaugeField_exp (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hz : IsSmoothFamily z) {θ : P → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : P × Y => θ p.1 p.2) :
    IsSmoothFamily fun p => gaugeField he u (fun y => Complex.exp (θ p y * Complex.I)) (z p) := by
  refine ⟨contMDiff_pi_space.2 fun k => ?_, ?_⟩
  · refine ((contMDiff_pi_space.1 hz.1 k).sub (contMDiff_const (c := (2 : ℝ)).mul
      (contMDiff_frameDeriv_family he k hθ))).congr fun p => ?_
    exact congrFun₂ (gaugeField_exp_fst (f := θ p.1)
      (hθ.comp (contMDiff_const.prodMk contMDiff_id)) (z p.1)) p.2 k
  · refine ((Real.contDiff_cos.contMDiff.comp hθ).smul hz.2).sub
      ((Real.contDiff_sin.contMDiff.comp hθ).smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        hz.2 (contMDiff_family_of_point (imQCLM.contMDiff.comp hn)))) |>.congr fun p => ?_
    simp only [gaugeField, spinorSMul_exp]
    simp [spinorSMul, imQCLM_apply, sub_eq_add_neg]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The points which the pairs of a smooth family record. -/
theorem isSmoothFamily_pairPoint (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    [FiniteDimensional ℝ P] (hz : IsSmoothFamily z) (h0 : ∀ p, 0 ≤ (pairPoint e (z p)).radius) :
    IsSmoothFamily (fun p => ((pairPoint e (z p)).form, (pairPoint e (z p)).spinor)) ∧
      ContDiff ℝ ∞ fun p => (pairPoint e (z p)).radius := by
  have hz' : IsSmoothFamily fun p => ((0, (z p).2) : Field Y) := ⟨contMDiff_const, hz.2⟩
  have h1 := contDiff_fieldInner he hz' hz'
  have h2 (p : P) : fieldInner e (0, (z p).2) (0, (z p).2) =
      ∫ y, ‖(z p).2 y‖ ^ 2 ∂frameVolume e := by simp [fieldInner]
  simp only [h2] at h1
  have h3 (p : P) := integral_norm_sq_pos he
    (hz.2.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff _ _ ∞ (z p).2).continuous
    (ne_zero_of_radius_pairPoint_nonneg (h0 p))
  have h4 := h1.sqrt fun p => (h3 p).ne'
  exact ⟨⟨hz.1, ((h4.inv fun p => (Real.sqrt_pos.2 (h3 p)).ne').contMDiff.comp contMDiff_fst).smul
    hz.2⟩, h4.sub contDiff_const⟩

end Families

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
    ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
      ∀ n, J (hT.embed n v) = hT.embed n w)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)

section Velocity

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ → BlownUp Y} (hF : IsSmoothPathFamily F)
  (hc : ∀ x t, IsConfiguration e.toFun (F x t)) {Θ : (Fin k → ℝ) → ℝ → Y → ℝ}
  (hΘ : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : ((Fin k → ℝ) × ℝ) × Y => Θ p.1.1 p.1.2 p.2) {θ₀ : Y → ℝ} (hΘ0 : ∀ x, Θ x 0 = θ₀)
  {v : (Fin k → ℝ) → ℝ → FrameFields e.isFrame SpinorPair}
  (hv : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
    fun p : ((Fin k → ℝ) × ℝ) × Y => v p.1.1 p.1.2 p.2)
  (hFv : ∀ x, IsCoulombPath u (F x) (Θ x) (v x)) {x a : Fin k → ℝ}
  {z : ℝ → Completion (FrameFields e.isFrame SpinorPair)} {V : ℝ → Tangent Y} {σ : ℝ → ℝ}
  (hV : ∀ t, IsTangent e.toFun (F x t) (V t))
  (hz : IsCoulombVariation hT J (F x) (Θ x) (v x) z V)
  (hd : ∀ t, HasDerivAt (fun r : ℝ => hT.embed 2 (v (x + r • a) t))
    (z t + σ t • J (hT.embed 2 (v x t))) 0)
  (hσ : ∀ t, HasDerivAt σ ⟪J (hT.embed 2 (v x t)), z t⟫ t)

include hu hu0 hJ hF hc hΘ hΘ0 hv hFv hV hz hd hσ

/-- **The velocity of a family of paths** is that of its triples in Coulomb gauge, up to a constant
gauge transformation. -/
theorem familyVelocity_eq_add_gaugeDirection (t : ℝ) : familyVelocity F x a t =
    V t + gaugeDirection (e := e.toFun) e.isFrame u (F x t) fun _ => σ 0 := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨g, f, hg, hf, hf0, -, hfd, hfV⟩ := hz
  choose j hj1 hj2 using fun t => hJ (v x t)
  have hl (t : ℝ) : ContDiff ℝ ∞ fun r : ℝ => (x + r • a, t) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
  have hl' (t : ℝ) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => ((x + p.1 • a, t), p.2) :=
    ((hl t).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  -- the velocity of the triples
  have h1 (t : ℝ) (y : Y) : HasDerivAt (fun r : ℝ => v (x + r • a) t y)
      ((g t + σ t • j t) y) 0 := by
    have h2 := (hT.inclusion ^ 2).hasFDerivAt.comp_hasDerivAt 0 (hd t)
    rw [← hg t, hj2 t 2, ← map_smul, ← map_add, hT.inclusion_pow_embed 0 2, hT.embed_zero] at h2
    exact hj.hasDerivAt_of_coe (hv.comp (hl' t)) (h2.congr_of_eventuallyEq (.of_forall fun r =>
      ((hT.inclusion_pow_embed 0 2 _).trans (hT.embed_zero _)).symm)) y
  have hgj (t : ℝ) : extendedSection.symm ⇑(g t + σ t • j t) = ((extendedSection.symm ⇑(g t)).1,
      (extendedSection.symm ⇑(g t)).2 +
        σ t • orbitDirection e.isFrame u (extendedSection.symm ⇑(v x t)).2 1) := by
    rw [FrameFields.coe_add, FrameFields.coe_smul, map_add, map_smul, hj1,
      LinearEquiv.symm_apply_apply]
    exact Prod.ext (by simp) rfl
  -- the velocity of the functions
  have h2 (t : ℝ) (y : Y) : deriv (fun r : ℝ => Θ (x + r • a) t y) 0 = σ t - σ 0 - f t y := by
    have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ (x + p.1 • a) p.2 y :=
      (hΘ.comp (((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk
        contDiff_snd).contMDiff.prodMk contMDiff_const)).contDiff
    set D : ℝ → ℝ := fun t => deriv (fun r : ℝ => Θ (x + r • a) t y) 0 with hDd
    have hD : D = fun t => fderiv ℝ (fun p : ℝ × ℝ => Θ (x + p.1 • a) p.2 y) (0, t) (1, 0) :=
      funext fun t => ((hG.differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt
        (f := fun r => (r, t)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))).deriv
    have hD' (t : ℝ) : HasDerivAt D (-(extendedSection.symm ⇑(g t)).1 y) t := by
      have h3 : DifferentiableAt ℝ D t := by
        rw [hD]
        exact (((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
      have h4 (r : ℝ) : deriv (fun t => Θ (x + r • a) t y) t =
          -(extendedSection.symm ⇑(v (x + r • a) t)).1 y := by
        rw [(hFv _).coe_eq, LinearEquiv.symm_apply_apply, neg_neg]
      refine h3.hasDerivAt.congr_deriv ((deriv_deriv_comm hG 0 t).symm.trans ?_)
      simp only [h4]
      refine (hasDerivAt_components (h1 t y)).1.neg.deriv.trans (congrArg Neg.neg ?_)
      rw [hgj]
    have h3 (t : ℝ) : HasDerivAt (fun t => D t + f t y - σ t) 0 t :=
      (((hD' t).add (hfd t y)).sub (hσ t)).congr_deriv (by ring)
    have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv)
      t 0
    have h5 : D 0 = 0 := by simp [hDd, hΘ0]
    simp only [h5, hf0, Pi.zero_apply] at h4
    linarith
  -- the velocity of the pairs
  have hζ : IsSmoothTangentPath (coordinates fun r : ℝ => F (x + r • a) t) :=
    ⟨isSmoothFamily_comp hF.1 (hl t), hF.2.comp (hl t)⟩
  have e0 : x + (0 : ℝ) • a = x := by simp
  have h3 := timeDeriv_gaugeField_exp e.isFrame hu0 (θ := fun r => Θ (x + r • a) t)
    (hΘ.comp (hl' t)) (isSmoothFamily_toPair hζ) 0
  have h4 (r : ℝ) : gaugeField e.isFrame u (fun y => Complex.exp (Θ (x + r • a) t y * Complex.I))
      (F (x + r • a) t).toPair = (extendedSection.symm ⇑(v (x + r • a) t)).2 := by
    rw [(hFv _).coe_eq, LinearEquiv.symm_apply_apply, toPair_gauge]
  simp only [h4] at h3
  rw [timeDeriv_toPair hζ 0 rfl, e0] at h3
  have hvs := (isSmoothFamily_triple (v := fun r : ℝ => ⇑(v (x + r • a) t)) (hv.comp (hl' t))).2
  have h5 : timeDeriv 1 (fun r : ℝ => (extendedSection.symm ⇑(v (x + r • a) t)).2) 0 =
      (extendedSection.symm ⇑(g t + σ t • j t)).2 :=
    Prod.ext (funext fun y => (hasDerivAt_timeDeriv hvs 0 y).1.unique
      (hasDerivAt_components (h1 t y)).2.1) (funext fun y => (hasDerivAt_timeDeriv hvs 0 y).2.unique
        (hasDerivAt_components (h1 t y)).2.2)
  have hw : IsTangent e.toFun (F x t) (familyVelocity F x a t) := by
    have h6 := isTangent_tangentTimeDeriv e.isFrame hζ (fun r => hc _ t) 0
    rwa [e0] at h6
  have hG : IsTangent e.toFun (F x t)
      (gaugeDirection (e := e.toFun) e.isFrame u (F x t) fun _ => σ 0) :=
    ⟨isSmoothField_gaugeDirection e.isFrame hn (hc x t).1 contMDiff_const,
      integral_inner_gaugeDirection _ _⟩
  refine eq_of_turnedVariation_eq (he := e.isFrame) (θ := Θ x t) hu0 (hc x t)
    (hΘ.comp ((contMDiff_const (c := (x, t))).prodMk contMDiff_id)) hw
      (by simpa using isTangent_add_smul e.isFrame (hc x t) (hV t) hG 1) ?_
  rw [turnedVariation_add, turnedVariation_gaugeDirection_eq hu0]
  have h6 : (fun y => -deriv (fun r : ℝ => Θ (x + r • a) t y) 0) =
      f t + (σ 0 - σ t) • (1 : Y → ℝ) := funext fun y => by
    simp [h2]
    ring
  have h7 : ((F x t).gauge e.isFrame u fun y => Complex.exp (Θ x t y * Complex.I)).toPair =
      (extendedSection.symm ⇑(v x t)).2 := by
    rw [(hFv x).coe_eq, LinearEquiv.symm_apply_apply]
  have h8 := orbitDirection_add_smul (e := e) (u := u) (x := (extendedSection.symm ⇑(v x t)).2)
    (f := 0) (g := 1) contMDiff_const contMDiff_const (σ 0)
  rw [h5, hgj, h6, orbitDirection_add_smul (FarTopology.InstantonClosed.contMDiff_slice hf t)
    (g := 1) contMDiff_const] at h3
  have h9 : (fun _ : Y => σ 0) = 0 + σ 0 • (1 : Y → ℝ) := funext fun y => by simp
  rw [h7, h9, h8, orbitDirection_zero, zero_add, ← hfV]
  refine (eq_add_of_sub_eq h3.symm).trans ?_
  module

end Velocity

include hu hu0 hJ hq

/-- **Families of trajectories** from families `v` of lines in Coulomb gauge: if the velocity of the
lines is the variation `V` in Coulomb gauge, up to the velocity of constant gauge transformations,
then it is `V` on the blow-up, up to a constant gauge transformation. -/
theorem exists_isSmoothPathFamily_of_isSmoothLine {k : ℕ}
    {v : (Fin k → ℝ) → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ((Fin k → ℝ) × ℝ) × Y => v p.1.1 p.1.2 p.2)
    (hs : ∀ x, IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) univ (v x))
    (h0 : ∀ x t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v x t)).2).radius)
    {θ₀ : Y → ℝ} (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀) :
    ∃ (F : (Fin k → ℝ) → ℝ → BlownUp Y) (Θ : (Fin k → ℝ) → ℝ → Y → ℝ), IsSmoothPathFamily F ∧
      (∀ x, Θ x 0 = θ₀ ∧ IsCoulombPath u (F x) (Θ x) (v x) ∧
        IsTrajectoryOn e.isFrame u (fun _ => q) univ (F x)) ∧
      ∀ (x a : Fin k → ℝ) {z : ℝ → Completion (FrameFields e.isFrame SpinorPair)}
        {V : ℝ → Tangent Y} {σ : ℝ → ℝ}, (∀ t, IsTangent e.toFun (F x t) (V t)) →
        IsCoulombVariation hT J (F x) (Θ x) (v x) z V →
        (∀ t, HasDerivAt (fun r : ℝ => hT.embed 2 (v (x + r • a) t))
          (z t + σ t • J (hT.embed 2 (v x t))) 0) →
        (∀ t, HasDerivAt σ ⟪J (hT.embed 2 (v x t)), z t⟫ t) → ∀ t, familyVelocity F x a t =
          V t + gaugeDirection (e := e.toFun) e.isFrame u (F x t) fun _ => σ 0 := by
  let w (p : (Fin k → ℝ) × ℝ) : Extended Y := extendedSection.symm ⇑(v p.1 p.2)
  have hw : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ((Fin k → ℝ) × ℝ) × Y => ((w p.1).1 p.2, (w p.1).2.1 p.2, (w p.1).2.2 p.2) :=
    extendedValue.symm.contDiff.contMDiff.comp hv
  have hξ := contDiff_fst.contMDiff.comp hw
  have hz : IsSmoothFamily fun p => (w p).2 :=
    ⟨(contDiff_fst.comp contDiff_snd).contMDiff.comp hw,
      (contDiff_snd.comp contDiff_snd).contMDiff.comp hw⟩
  obtain ⟨hc, hcr⟩ := isSmoothFamily_pairPoint e.isFrame hz fun p => h0 p.1 p.2
  choose θ hθ0 hθd hθv hθt using fun x => (hs x).exists_isTrajectoryOn hu hu0 (fun _ => hq) (h0 x)
  have hθ : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ((Fin k → ℝ) × ℝ) × Y => θ p.1.1 p.1.2 p.2 := by
    have h1 : ContMDiff ((𝓘(ℝ, Fin k → ℝ).prod (𝓡 3)).prod 𝓘(ℝ))
        (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) ∞
        fun p : ((Fin k → ℝ) × Y) × ℝ => ((p.1.1, p.2), p.1.2) :=
      ((contMDiff_fst.comp contMDiff_fst).prodMk_space contMDiff_snd).prodMk
        (contMDiff_snd.comp contMDiff_fst)
    have h2 := contMDiff_of_hasDerivAt (g := fun p : ((Fin k → ℝ) × Y) × ℝ => θ p.1.1 p.2 p.1.2)
      (hξ.comp h1).neg (by simpa only [hθ0] using! contMDiff_const) fun p t => hθd p.1 t p.2
    exact h2.comp (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (contDiff_snd.contMDiff.comp contMDiff_fst))
  set Θ : (Fin k → ℝ) → ℝ → Y → ℝ := fun x t y => θ x t y + θ₀ y with hΘd
  have hΘ : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ((Fin k → ℝ) × ℝ) × Y => Θ p.1.1 p.1.2 p.2 := hθ.add (hθ₀.comp contMDiff_snd)
  have hexp {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hΘt (x : Fin k → ℝ) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Θ x t) :=
    hΘ.comp ((contMDiff_const (c := (x, t))).prodMk contMDiff_id)
  have hθt' (x : Fin k → ℝ) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ x t) :=
    hθ.comp ((contMDiff_const (c := (x, t))).prodMk contMDiff_id)
  let F (x : Fin k → ℝ) (t : ℝ) : BlownUp Y := (pairPoint e.toFun (w (x, t)).2).gauge e.isFrame u
    fun y => Complex.exp ((-Θ x t y : ℝ) * Complex.I)
  have hF (x : Fin k → ℝ) (t : ℝ) : F x t = ((pairPoint e.toFun (w (x, t)).2).gauge e.isFrame u
      fun y => Complex.exp ((-θ x t y : ℝ) * Complex.I)).gauge e.isFrame u
        fun y => Complex.exp ((-θ₀ y : ℝ) * Complex.I) := by
    rw [gauge_gauge_point hu0 (hexp hθ₀.neg) (hexp (hθt' x t).neg)]
    refine congrArg (BlownUp.gauge e.isFrame u · _) (funext fun y => ?_)
    rw [← Complex.exp_add]
    simp [hΘd]
    ring_nf
  have hFs : IsSmoothPathFamily F := ⟨isSmoothFamily_gaugeField_exp hn hc hΘ.neg, hcr⟩
  have hFt (x : Fin k → ℝ) : IsTrajectoryOn e.isFrame u (fun _ => q) univ (F x) := by
    rw [funext (hF x)]
    exact (hθt x).gauge hu hu0 (fun _ => hq) (hexp hθ₀.neg)
  have hFΘ (x : Fin k → ℝ) (t : ℝ) : (F x t).gauge e.isFrame u
      (fun y => Complex.exp (Θ x t y * Complex.I)) = pairPoint e.toFun (w (x, t)).2 := by
    have h1 := gauge_inv_gauge (he := e.isFrame) hu0 (hexp (hΘt x t).neg)
      (pairPoint e.toFun (w (x, t)).2)
    simp only [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg] at h1
    exact h1
  have hFv (x : Fin k → ℝ) : IsCoulombPath u (F x) (Θ x) (v x) := by
    refine ⟨hΘ.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd),
      fun t => ?_⟩
    rw [hFΘ, toPair_pairPoint e.isFrame (isSmoothExtended_symm (v x t).contMDiff).2
      (ne_zero_of_radius_pairPoint_nonneg (h0 x t))]
    refine (extendedSection.apply_symm_apply _).symm.trans (congrArg extendedSection
      (Prod.ext (funext fun y => ?_) rfl))
    exact (neg_eq_iff_eq_neg.2 ((hθd x t y).add_const _).deriv).symm
  have hΘ0 (x : Fin k → ℝ) : Θ x 0 = θ₀ := funext fun y => by simp [hΘd, hθ0]
  exact ⟨F, Θ, hFs, fun x => ⟨hΘ0 x, hFv x, hFt x⟩, fun x a z V σ hV hz hd hσ t =>
    familyVelocity_eq_add_gaugeDirection hu hu0 hJ hFs (fun x => (hFt x).isConfiguration) hΘ hΘ0 hv
      hFv hV hz hd hσ t⟩

end MonopoleFloer
