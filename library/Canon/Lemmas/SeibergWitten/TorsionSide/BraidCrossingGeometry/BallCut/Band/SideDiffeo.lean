/-
Diffeomorphisms of a solid torus which make its toroidal coordinates linear on a ball.
-/
import Canon.Lemmas.Analysis.SupportedLinearisation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.TorusChart
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The toroidal coordinates made linear on a ball

A diffeomorphism of the solid torus, supported in a ball about the core point of angle `0` and
commuting with the rotations and the reflection about the core, after which the toroidal chart is
a homothety on a smaller ball.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.IsAxial`: commuting with the symmetries about the core.
* `SeibergWitten.TorsionSide.BallCut.chartBall`: the coordinates of a ball about angle `0`.

## Main results

* `SeibergWitten.TorsionSide.BallCut.IsAxial.exists_pos_smul`: the directions from the core are
  kept.
* `SeibergWitten.TorsionSide.BallCut.exists_sideDiffeo`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

/-- A self map of the solid torus commutes with the rotations and the reflection about the
core. -/
def IsAxial (Q : Circle × ℂ → Circle × ℂ) : Prop :=
  (∀ (a u : Circle) (v : ℂ), Q (a, u * v) = ((Q (a, v)).1, u * (Q (a, v)).2)) ∧
    ∀ (a : Circle) (v : ℂ),
      Q (a, (starRingEnd ℂ) v) = ((Q (a, v)).1, (starRingEnd ℂ) (Q (a, v)).2)

theorem IsAxial.comp {P Q : Circle × ℂ → Circle × ℂ} (hP : IsAxial P) (hQ : IsAxial Q) :
    IsAxial (P ∘ Q) := by
  refine ⟨fun a u v => ?_, fun a v => ?_⟩ <;> simp only [Function.comp_apply]
  · rw [hQ.1, hP.1, Prod.mk.eta]
  · rw [hQ.2, hP.2, Prod.mk.eta]

/-- **A diffeomorphism commuting with the symmetries, the identity far from the core, keeps the
directions from the core.** -/
theorem IsAxial.exists_pos_smul {Q : Circle × ℂ → Circle × ℂ} (hQ : IsAxial Q)
    (hinj : Function.Injective Q) (hcont : Continuous Q) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ q : Circle × ℂ, R ≤ ‖q.2‖ → Q q = q) (a : Circle) (v : ℂ) :
    ∃ k : ℝ, 0 < k ∧ (Q (a, v)).2 = k • v := by
  have hneg : ∀ w, Q (a, -w) = ((Q (a, w)).1, -(Q (a, w)).2) := fun w => by
    simpa using hQ.1 a (-1) w
  rcases eq_or_ne v 0 with rfl | hv
  · refine ⟨1, one_pos, ?_⟩
    have h := congrArg Prod.snd (hneg 0)
    rw [neg_zero] at h
    simpa using self_eq_neg.1 h
  have him : ∀ r : ℝ, (Q (a, r)).2.im = 0 := fun r => by
    have h := congrArg (fun q : Circle × ℂ => q.2.im) (hQ.2 a r)
    simp only [Complex.conj_ofReal, Complex.conj_im] at h
    linarith
  have hne : ∀ r : ℝ, 0 < r → (Q (a, r)).2.re ≠ 0 := fun r hr h => by
    have h0 : (Q (a, r)).2 = 0 := Complex.ext h (him r)
    have h1 := hneg r
    rw [h0, neg_zero, ← h0, Prod.mk.eta] at h1
    have h2 : -(r : ℂ) = r := congrArg Prod.snd (hinj h1)
    exact hr.ne' (Complex.ofReal_eq_zero.1 (neg_eq_self.1 h2))
  have hpos : ∀ r : ℝ, 0 < r → 0 < (Q (a, r)).2.re := fun r hr => by
    by_contra h
    have hc : ContinuousOn (fun t : ℝ => (Q (a, t)).2.re) (Ioi 0) :=
      (Complex.continuous_re.comp (continuous_snd.comp (hcont.comp
        (continuous_const.prodMk Complex.continuous_ofReal)))).continuousOn
    have hR' : (Q (a, (R : ℂ))).2.re = R := by
      rw [hfar _ (by simp [abs_of_pos hR])]
      simp
    obtain ⟨t, ht, ht'⟩ := isPreconnected_Ioi.intermediate_value₂ (g := fun _ => (0 : ℝ))
      (mem_Ioi.2 hr) (mem_Ioi.2 hR) hc continuousOn_const (not_lt.1 h)
      (hR.le.trans_eq hR'.symm)
    exact hne t ht ht'
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨(Q (a, (‖v‖ : ℝ))).2.re / ‖v‖, div_pos (hpos _ hn) hn, ?_⟩
  have he : (Circle.exp v.arg : ℂ) * (‖v‖ : ℂ) = v := by
    rw [Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have h := congrArg Prod.snd (hQ.1 a (Circle.exp v.arg) (‖v‖ : ℂ))
  simp only [he] at h
  have hre : (Q (a, (‖v‖ : ℂ))).2 = ((Q (a, (‖v‖ : ℂ))).2.re : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  rw [h, Complex.real_smul, hre, Complex.ofReal_re, Complex.ofReal_div]
  conv_rhs => arg 2; rw [← he]
  have hn' : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  field_simp

/-- The coordinates of size `δ` of a ball about the core point of angle `0`. -/
def chartBall (δ : ℝ) (X : ℝ × ℂ) : Circle × ℂ :=
  (Circle.exp (δ * X.1), δ • X.2)

theorem injOn_chartBall {δ : ℝ} (hδ : 0 < δ) :
    InjOn (chartBall δ) {X | |X.1| < Real.pi / δ} := fun X hX Y hY h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext ?_ (smul_right_injective ℂ hδ.ne' h2)
  have hm : ∀ Z : ℝ × ℂ, |Z.1| < Real.pi / δ → δ * Z.1 ∈ Ioc (-Real.pi) Real.pi := fun Z hZ => by
    rw [lt_div_iff₀ hδ, mul_comm] at hZ
    have := abs_lt.1 (show |δ * Z.1| < Real.pi by rwa [abs_mul, abs_of_pos hδ])
    exact ⟨this.1, this.2.le⟩
  have e : Complex.arg (Circle.exp (δ * X.1) : ℂ) = Complex.arg (Circle.exp (δ * Y.1) : ℂ) :=
    congrArg (fun a : Circle => Complex.arg (a : ℂ)) h1
  rw [Circle.arg_exp (hm X hX).1 (hm X hX).2, Circle.arg_exp (hm Y hY).1 (hm Y hY).2] at e
  exact mul_left_cancel₀ hδ.ne' e

theorem norm_snd_lt_of_mem_chartBall {δ : ℝ} (hδ : 0 < δ) {X : ℝ × ℂ} (hX : sizeSq X ≤ 4) :
    ‖(chartBall δ X).2‖ ≤ 2 * δ := by
  have h : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 4 := hX
  have h2 : ‖X.2‖ ≤ 2 := by nlinarith [norm_nonneg X.2, sq_nonneg X.1]
  show ‖δ • X.2‖ ≤ 2 * δ
  rw [norm_smul, Real.norm_of_nonneg hδ.le]
  nlinarith

/-- **The toroidal chart made a homothety on a ball.** -/
theorem exists_sideDiffeo {c s : ℝ} (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ (Q : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)) (κ : ℝ),
      0 < κ ∧ IsAxial Q ∧ (∀ q ∉ chartBall δ '' {X | sizeSq X ≤ 4}, Q q = q) ∧
        ∀ X, sizeSq X ≤ 9 / 4 → 0 < torusChartDen c s (Q (chartBall δ X)) ∧
          torusChartMap c s (Q (chartBall δ X)) = κ • X := by
  let e : WithLp 2 (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ
  have hnorm : ∀ x, ‖x‖ ^ 2 = sizeSq (e x) := fun x => by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rfl
  let g : ℝ × ℂ → ℝ × ℂ := fun X => torusChartMap c s (chartBall δ X)
  let f : WithLp 2 (ℝ × ℂ) → WithLp 2 (ℝ × ℂ) := fun x => e.symm (g (e x))
  let d : ℝ × ℂ → ℝ := fun X => torusChartDen c s (chartBall δ X)
  have hre : ∀ θ : ℝ, (Circle.exp θ : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ : ℝ, (Circle.exp θ : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hd : d = fun X : ℝ × ℂ => coreRadius (δ • X.2) -
      (Real.cos (δ * X.1) * (c ^ 2 - s ^ 2) + Real.sin (δ * X.1) * (2 * c * s)) := by
    funext X
    simp [d, torusChartDen, chartBall, -Circle.coe_exp, hre, him]
  have hg : g = fun X : ℝ × ℂ =>
      (((c * Real.cos (δ * X.1) + s * Real.sin (δ * X.1) - c * coreRadius (δ • X.2)) / d X,
        (s / d X) • δ • X.2) : ℝ × ℂ) := by
    funext X
    simp [g, d, torusChartMap, chartBall, -Circle.coe_exp, hre, him]
  have hRs : ContDiff ℝ ∞ fun X : ℝ × ℂ => coreRadius (δ • X.2) :=
    contDiff_coreRadius.comp (contDiff_snd.const_smul δ)
  have hcos : ContDiff ℝ ∞ fun X : ℝ × ℂ => Real.cos (δ * X.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hsin : ContDiff ℝ ∞ fun X : ℝ × ℂ => Real.sin (δ * X.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have hdc : ContDiff ℝ ∞ d := by
    rw [hd]
    exact hRs.sub ((hcos.mul contDiff_const).add (hsin.mul contDiff_const))
  have hd0 : d 0 = 2 * s ^ 2 := by
    rw [hd]
    simp [coreRadius]
    linarith
  have hd0' : d 0 ≠ 0 := by
    rw [hd0]
    positivity
  let U : Set (WithLp 2 (ℝ × ℂ)) := {x | 0 < d (e x)}
  have hUo : IsOpen U := isOpen_lt continuous_const (hdc.continuous.comp e.continuous)
  have hU0 : (0 : WithLp 2 (ℝ × ℂ)) ∈ U := by
    show 0 < d (e 0)
    rw [map_zero, hd0]
    positivity
  have hgs : ∀ X, d X ≠ 0 → ContDiffAt ℝ ∞ g X := fun X hX => by
    rw [hg]
    exact ((((contDiff_const.mul hcos).add (contDiff_const.mul hsin)).sub
      (contDiff_const.mul hRs)).contDiffAt.div hdc.contDiffAt hX).prodMk
        ((contDiffAt_const.div hdc.contDiffAt hX).smul (contDiff_snd.const_smul δ).contDiffAt)
  have hfs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x := eventually_of_mem (hUo.mem_nhds hU0) fun x hx =>
    e.symm.contDiff.contDiffAt.comp x ((hgs _ (ne_of_gt hx)).comp x e.contDiff.contDiffAt)
  have hg0 : g 0 = 0 := by
    rw [hg]
    simp [coreRadius]
  have hf0 : f 0 = 0 := by simp [f, hg0]
  set k := δ / (2 * s) with hk
  have hk0 : k ≠ 0 := by positivity
  let A : WithLp 2 (ℝ × ℂ) ≃L[ℝ] WithLp 2 (ℝ × ℂ) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 k hk0)
  have hg' : HasFDerivAt g (k • ContinuousLinearMap.id ℝ (ℝ × ℂ)) 0 := by
    have hRd : HasFDerivAt (fun X : ℝ × ℂ => coreRadius (δ • X.2)) (0 : ℝ × ℂ →L[ℝ] ℝ) 0 := by
      have h1 : HasFDerivAt (fun X : ℝ × ℂ => ‖δ • X.2‖ ^ 2) (0 : ℝ × ℂ →L[ℝ] ℝ) 0 :=
        (((hasFDerivAt_snd (p := (0 : ℝ × ℂ))).const_smul δ).norm_sq).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp)
      exact ((h1.const_add 1).sqrt (by simp)).congr_fderiv (by simp)
    have hlin : HasFDerivAt (fun X : ℝ × ℂ => δ * X.1)
        (δ • ContinuousLinearMap.fst ℝ ℝ ℂ) 0 :=
      ((hasFDerivAt_fst (p := (0 : ℝ × ℂ))).const_smul δ).congr_of_eventuallyEq
        (Eventually.of_forall fun X => rfl)
    have hnum : HasFDerivAt (fun X : ℝ × ℂ =>
        c * Real.cos (δ * X.1) + s * Real.sin (δ * X.1) - c * coreRadius (δ • X.2))
        ((s * δ) • ContinuousLinearMap.fst ℝ ℝ ℂ) 0 :=
      (((hlin.cos.const_mul c).add (hlin.sin.const_mul s)).sub (hRd.const_mul c)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp; ring)
    have hdd := (hdc.differentiable (by simp) (0 : ℝ × ℂ)).hasFDerivAt
    rw [hg]
    have hinv := (hasDerivAt_inv hd0').comp_hasFDerivAt (0 : ℝ × ℂ) hdd
    simp only [div_eq_mul_inv]
    refine (HasFDerivAt.prodMk (hnum.mul hinv)
      ((hinv.const_mul s).smul
        ((hasFDerivAt_snd (p := (0 : ℝ × ℂ))).const_smul δ))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    ext1
    · simp [hd0, coreRadius, k]
      field_simp
    · simp [hd0, coreRadius, k]
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      field_simp
  have hA : HasFDerivAt f (A : WithLp 2 (ℝ × ℂ) →L[ℝ] WithLp 2 (ℝ × ℂ)) 0 := by
    have hg'' : HasFDerivAt g (k • ContinuousLinearMap.id ℝ (ℝ × ℂ)) (e 0) := by
      rwa [map_zero]
    refine (e.symm.hasFDerivAt.comp 0 (hg''.comp 0 e.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    show e.symm (k • e v) = k • v
    rw [map_smul, e.symm_apply_apply]
  obtain ⟨G, κ, hκ, hfar, -, hlin, hcomm⟩ := SupportedLinearisation.exists_supported_linearisation
    hfs hf0 hA (hUo.mem_nhds hU0) (show (0 : ℝ) < 3 / 2 by norm_num)
        (show (3 / 2 : ℝ) < 2 by norm_num)
  -- the squeeze into the chart
  obtain ⟨ν, σ, hν, hσ, hνb, hνl, hνr, hνc, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℝ) (show (0 : ℝ) ≤ 2 by norm_num)
        (show (2 : ℝ) < 3 by norm_num)
  let S : PartialDiffeomorph 𝓘(ℝ, WithLp 2 (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) (WithLp 2 (ℝ × ℂ)) (ℝ × ℂ) ∞ :=
  { toFun := fun x => (δ * ν (e x).1, δ • (e x).2)
    invFun := fun y => e.symm (σ (δ⁻¹ * y.1), δ⁻¹ • y.2)
    source := univ
    target := {y | |δ⁻¹ * y.1| < 3}
    map_source' := fun x _ => by
      show |δ⁻¹ * (δ * ν (e x).1)| < 3
      rw [inv_mul_cancel_left₀ hδ.ne']
      exact hνb _
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => by
      simp only
      rw [inv_mul_cancel_left₀ hδ.ne', hνl, inv_smul_smul₀ hδ.ne', Prod.mk.eta,
        e.symm_apply_apply]
    right_inv' := fun y hy => by
      simp only [e.apply_symm_apply]
      rw [hνr _ hy, mul_inv_cancel_left₀ hδ.ne', smul_inv_smul₀ hδ.ne']
    open_source := isOpen_univ
    open_target := isOpen_lt (continuous_const.mul continuous_fst).abs continuous_const
    contMDiffOn_toFun := ((contDiff_const.mul (hν.comp (contDiff_fst.comp e.contDiff))).prodMk
      ((contDiff_snd.comp e.contDiff).const_smul δ)).contMDiff.contMDiffOn
    contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 (e.symm.contDiff.comp_contDiffOn
      ((hσ.comp (contDiff_const.mul contDiff_fst).contDiffOn fun y hy =>
        mem_ball_zero_iff.2 hy).prodMk (contDiff_snd.const_smul δ⁻¹).contDiffOn)) }
  let q : WithLp 2 (ℝ × ℂ) → Circle × ℂ := fun x => chartBall δ (ν (e x).1, (e x).2)
  have hqd : IsLocalDiffeomorph 𝓘(ℝ, WithLp 2 (ℝ × ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ q := fun x => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, WithLp 2 (ℝ × ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun x => ((δ * ν (e x).1, δ • (e x).2) : ℝ × ℂ)) x := by
      simp only [← modelWithCornersSelf_prod]
      erw [chartedSpaceSelf_prod]
      exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ S (mem_univ x)
    exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) h1
      ((Manifold.isLocalDiffeomorph_circleExp.prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) _)
  have hπ : ∀ x, |ν x| < Real.pi / δ := fun x => (hνb x).trans_le
    ((le_div_iff₀ hδ).2 (by nlinarith [Real.pi_gt_three]))
  have hqi : Function.Injective q := fun x y h => by
    have h' := injOn_chartBall hδ (hπ _) (hπ _) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact e.injective (Prod.ext ((congrArg σ h1).trans (hνl _) |>.symm.trans (hνl _)).symm h2)
  have hq2 : ∀ x, sizeSq (e x) ≤ 4 → q x = chartBall δ (e x) := fun x hx => by
    show chartBall δ (ν (e x).1, (e x).2) = _
    rw [hνc _ ?_]
    have h : (e x).1 ^ 2 + ‖(e x).2‖ ^ 2 ≤ 4 := hx
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg ‖(e x).2‖], by nlinarith [sq_nonneg ‖(e x).2‖]⟩
  obtain ⟨Q, hQq, hQout⟩ := Manifold.exists_diffeomorph_comp_eq hqi hqd
    (isCompact_closedBall (0 : WithLp 2 (ℝ × ℂ)) 2) G fun z hz =>
      hfar z (le_of_lt (by simpa using hz))
  have hball : ∀ x, ‖x‖ ≤ 2 ↔ sizeSq (e x) ≤ 4 := fun x => by
    rw [← hnorm, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_le_sq₀ (norm_nonneg _) (by norm_num)]
  refine ⟨Q, κ * k, mul_pos hκ (by positivity), ?_, fun p hp => ?_, fun X hX => ?_⟩
  · -- the symmetries
    have key : ∀ (L : ℂ ≃ₗᵢ[ℝ] ℂ) (a : Circle) (v : ℂ),
        Q (a, L v) = ((Q (a, v)).1, L (Q (a, v)).2) := by
      intro L a v
      let L' : WithLp 2 (ℝ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℂ) :=
        (LinearIsometryEquiv.refl ℝ ℝ).withLpProdCongr 2 L
      have hL' : ∀ x, e (L' x) = ((e x).1, L (e x).2) := fun x => rfl
      have hden : ∀ (b : Circle) (w : ℂ), torusChartDen c s (b, L w) = torusChartDen c s (b, w) :=
        fun b w => by simp [torusChartDen, coreRadius]
      have hfL : ∀ x ∈ U, f (L' x) = L' (f x) := fun x _ => by
        apply e.injective
        rw [hL']
        simp only [f, e.apply_symm_apply, g, torusChartMap, chartBall, hL']
        rw [← map_smul, hden]
        simp [coreRadius, map_smul, norm_smul, -Complex.real_smul]
      have hqL : ∀ x, q (L' x) = ((q x).1, L (q x).2) := fun x => by
        simp [q, hL', chartBall, map_smul, -Complex.real_smul]
      by_cases hr : (a, v) ∈ range q
      · obtain ⟨x, hx⟩ := hr
        rw [← hx, hQq, ← hqL, show (a, L v) = q (L' x) by rw [hqL, hx], hQq, hcomm L' hfL]
      · rw [hQout _ hr, hQout]
        rintro ⟨x, hx⟩
        refine hr ⟨L'.symm x, ?_⟩
        have h := hqL (L'.symm x)
        rw [L'.apply_symm_apply, hx] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext h1.symm (L.injective h2.symm)
    exact ⟨fun a u v => key (rotation u) a v, fun a v => key Complex.conjLIE a v⟩
  · by_cases hr : p ∈ range q
    · obtain ⟨x, rfl⟩ := hr
      rw [hQq, hfar x]
      by_contra h
      exact hp ⟨e x, (hball x).1 (not_le.1 h).le, (hq2 x ((hball x).1 (not_le.1 h).le)).symm⟩
    · exact hQout p hr
  · have hx : ‖e.symm X‖ ≤ 3 / 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), hnorm, e.apply_symm_apply]
      linarith
    obtain ⟨hGU, -, hG⟩ := hlin _ hx
    have hd4 : sizeSq (e (G (e.symm X))) ≤ 4 := by
      refine (hball _).1 (not_lt.1 fun h => ?_)
      have h1 := congrArg G.symm (hfar _ h.le)
      rw [G.symm_apply_apply, G.symm_apply_apply] at h1
      rw [h1] at h
      linarith
    rw [← show q (e.symm X) = chartBall δ X by
      rw [hq2 _ (by rw [e.apply_symm_apply]; linarith), e.apply_symm_apply], hQq, hq2 _ hd4]
    refine ⟨hGU, ?_⟩
    have h := congrArg e hG
    simp only [f, e.apply_symm_apply] at h
    rw [show torusChartMap c s (chartBall δ (e (G (e.symm X)))) = g (e (G (e.symm X))) from rfl, h,
      map_smul]
    show κ • e (k • e.symm X) = _
    rw [map_smul, e.apply_symm_apply, smul_smul]

end SeibergWitten.TorsionSide.BallCut

end
