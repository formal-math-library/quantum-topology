/-
The linearised flow equation of monopole Floer theory on the blow-up and its simplest solutions.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorGradient

/-!
# Solutions of the linearised flow equation

The vector field on the blow-up is smooth across the boundary, and so it obeys the chain rule along
all smooth paths.  Hence the velocity of a flow line solves the linearised equation along it, on the
boundary as well as off it.  By gauge equivariance the infinitesimal gauge transformations which do
not depend on the time solve it too.

## Main results

* `MonopoleFloer.tangentTimeDeriv_blownGradient`: the chain rule.
* `MonopoleFloer.linearisedFlow_velocity`, `MonopoleFloer.linearisedFlow_gaugeDirection`: solutions
  of the linearised equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- The derivative of a function of three numbers along a curve, if it does not depend on the second
one where the first one is zero. -/
private theorem hasDerivAt_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ × ℝ × ℝ → V} (hF : Differentiable ℝ F) (h0 : ∀ b c, F (0, b, c) = F (0, 0, c))
    {ρ : ℝ → ℝ} {d : ℝ} (hρ : HasDerivAt ρ d 0) : HasDerivAt (fun s => F (s, s, ρ s))
      (deriv (fun s => F (s, 0, ρ 0 + s * d)) 0) 0 := by
  have h (a b c : ℝ → ℝ) {a' b' c' : ℝ} (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
      (hc : HasDerivAt c c' 0) : HasDerivAt (fun s => F (a s, b s, c s))
        (fderiv ℝ F (a 0, b 0, c 0) (a', b', c')) 0 :=
    (hF _).hasFDerivAt.comp_hasDerivAt 0 (ha.prodMk (hb.prodMk hc))
  have h1 := h id id ρ (hasDerivAt_id 0) (hasDerivAt_id 0) hρ
  have h2 := h id (fun _ => 0) (fun s => ρ 0 + s * d) (hasDerivAt_id 0) (hasDerivAt_const _ _)
    (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add _)
  have h3 := h (fun _ => 0) id (fun _ => ρ 0) (hasDerivAt_const _ _) (hasDerivAt_id 0)
    (hasDerivAt_const _ _)
  simp only [id, h0, zero_mul, add_zero, one_mul] at h1 h2 h3
  rw [h2.deriv]
  refine h1.congr_deriv ?_
  rw [show ((1 : ℝ), (1 : ℝ), d) = (1, 0, d) + (0, 1, 0) by simp, map_add,
    h3.unique (hasDerivAt_const _ _), add_zero]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The vector field on the blow-up is smooth**, also across the boundary. -/
theorem isSmoothFamily_blownGradient {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {z : P → Field Y} (hz : IsSmoothFamily z) {r : P → ℝ}
    (hr : ContDiff ℝ ∞ r) :
    IsSmoothFamily (fun p => (((blownGradient he u q ⟨(z p).1, r p, (z p).2⟩).1,
        (blownGradient he u q ⟨(z p).1, r p, (z p).2⟩).2.2) : Field Y)) ∧
      ContDiff ℝ ∞ fun p => (blownGradient he u q ⟨(z p).1, r p, (z p).2⟩).2.1 := by
  have hS := contMDiff_spinorGradient_family hu hu0 hq hz hr
  have h1 : ContDiff ℝ ∞ fun p => rate he u q ⟨(z p).1, r p, (z p).2⟩ := by
    have h := contDiff_fieldInner he (z := fun p => ((0, (z p).2) : Field Y))
      (w := fun p => (0, spinorGradient he u q ⟨(z p).1, r p, (z p).2⟩)) ⟨contMDiff_const, hz.2⟩
      ⟨contMDiff_const, hS⟩
    simpa [fieldInner, rate] using h
  have h2 := (isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth
    (he := he)).isSmoothFamily_apply (z := fun p => ((z p).1, r p • (z p).2))
      ⟨hz.1, (isSmoothFamily_smul hz hr).2⟩
  exact ⟨⟨h2.1, hS.sub ((h1.contMDiff.comp contMDiff_fst).smul hz.2)⟩, h1.mul hr⟩

/-- **The chain rule** for the vector field on the blow-up. -/
theorem tangentTimeDeriv_blownGradient {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) (t : ℝ) :
    tangentTimeDeriv (fun s => blownGradient he u q (γ s)) t =
      hessian he u q (γ t) (tangentTimeDeriv (coordinates γ) t) := by
  set z : ℝ → Field Y := fun s => ((γ s).form, (γ s).spinor)
  have hz : IsSmoothFamily z := hγ.1
  have hv : timeDeriv 1 z t = ((tangentTimeDeriv (coordinates γ) t).1,
      (tangentTimeDeriv (coordinates γ) t).2.2) := by
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_pi fun k =>
      (contDiff_pi.1 (contDiff_of_isSmoothFamily hz y).1 k).differentiable (by simp) t) rfl
  obtain ⟨w, hw, h1, h2⟩ := exists_isSmoothFamily_eq_add_smul (isSmoothFamily_shift hz t)
  simp only [timeDeriv_shift, zero_add, hv] at h1 h2
  set v := tangentTimeDeriv (coordinates γ) t
  have hρ : HasDerivAt (fun s => (γ (s + t)).radius) v.2.1 0 := by
    have h := (hγ.2.differentiable (by simp) (0 + t)).hasDerivAt.comp_add_const 0 t
    rwa [zero_add] at h
  set Z : ℝ × ℝ × ℝ → Field Y := fun p => z t + p.1 • w p.2.1 with hZd
  have hZ : IsSmoothFamily Z := isSmoothFamily_add (isSmoothFamily_const (isSmoothField_slice hz t))
    (isSmoothFamily_smul (isSmoothFamily_comp hw contDiff_snd.fst) contDiff_fst)
  set C : ℝ × ℝ × ℝ → BlownUp Y := fun p => ⟨(Z p).1, p.2.2, (Z p).2⟩
  obtain ⟨hG, hG'⟩ := isSmoothFamily_blownGradient hu hu0 hq hZ (r := fun p => p.2.2)
    contDiff_snd.snd
  have e1 (s : ℝ) : C (s, s, (γ (s + t)).radius) = γ (s + t) :=
    BlownUp.ext (congrArg Prod.fst (h1 s)).symm rfl (congrArg Prod.snd (h1 s)).symm
  have e2 (s : ℝ) : C (s, 0, (γ (0 + t)).radius + s * v.2.1) = (γ t).move s v := by
    rw [zero_add]
    exact BlownUp.ext (by simp [C, Z, h2, z, BlownUp.move]) rfl
      (by simp [C, Z, h2, z, BlownUp.move])
  have e3 (b c : ℝ) : C (0, b, c) = C (0, 0, c) := by simp [C, Z]
  have hc (y : Y) := contDiff_of_isSmoothFamily hG y
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : BlownUp Y → V}
      (hf : ContDiff ℝ ∞ fun p => f (C p)) :
      deriv (fun s => f (γ s)) t = deriv (fun s => f ((γ t).move s v)) 0 := by
    have h := (hasDerivAt_curve (hf.differentiable (by simp)) (fun b c => congrArg f (e3 b c))
      hρ).deriv
    simp only [e1, e2] at h
    rw [← h, deriv_comp_add_const (fun s => f (γ s)) t, zero_add]
  exact Prod.ext (funext fun y => funext fun k => key (f := fun c => (blownGradient he u q c).1 y k)
    (contDiff_pi.1 (hc y).1 k)) (Prod.ext (key (f := fun c => (blownGradient he u q c).2.1) hG')
      (funext fun y => key (f := fun c => (blownGradient he u q c).2.2 y) (hc y).2))

/-- **The velocity of a flow line** solves the linearised equation. -/
theorem linearisedFlow_velocity {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) :
    linearisedFlow he u q γ (tangentTimeDeriv (coordinates γ)) = 0 := by
  funext t
  rw [linearisedFlow, ← tangentTimeDeriv_blownGradient hu hu0 hq hγ, funext hf]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · exact (congrArg (· + _) deriv.fun_neg).trans (neg_add_cancel _)
  · exact (congrArg (· + _) deriv.fun_neg).trans (neg_add_cancel _)
  · exact (congrArg (· + _) deriv.fun_neg).trans (neg_add_cancel _)

/-- **The derivative of the vector field along a gauge orbit.** -/
theorem hessian_gaugeDirection {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    hessian he u q c (gaugeDirection (e := e) he u c f) = (0, 0, fun y =>
      f y • spinorSMul (direction he u y) Complex.I ((blownGradient he u q c).2.2 y)) := by
  have hn := contMDiff_direction he u hu hu0
  set X := blownGradient he u q c
  set γ : ℝ → BlownUp Y := fun s => ⟨(orbitPath he u (c.form, c.spinor) f s).1, c.radius,
    (orbitPath he u (c.form, c.spinor) f s).2⟩
  have hγ : IsSmoothFamily fun s => (((γ s).form, (γ s).spinor) : Field Y) :=
    isSmoothFamily_orbitPath hf hn hc
  have h0 : γ 0 = c := BlownUp.ext (by simp [γ, orbitPath]) rfl (by simp [γ, orbitPath])
  have h1 : tangentTimeDeriv (coordinates γ) 0 = gaugeDirection (e := e) he u c f := by
    have h := timeDeriv_orbitPath (he := he) (u := u) (f := f) (c.form, c.spinor)
    rw [timeDeriv_one] at h
    refine Prod.ext ((funext fun y => ?_).trans (Prod.mk.inj h).1)
      (Prod.ext (deriv_const _ _) (Prod.mk.inj h).2)
    exact (deriv_pi fun k => (contDiff_pi.1 (contDiff_of_isSmoothFamily hγ y).1 k).differentiable
      (by simp) 0).symm
  have h2 (s : ℝ) : blownGradient he u q (γ s) = (X.1, X.2.1, fun y =>
      Real.cos (s * f y) • X.2.2 y +
        Real.sin (s * f y) • spinorSMul (direction he u y) Complex.I (X.2.2 y)) := by
    have h3 : γ s = c.gauge (e := e) he u fun y => Complex.exp ((s * f y : ℝ) * Complex.I) := by
      simp only [γ, BlownUp.gauge, gaugeField_exp hf]
    rw [h3, blownGradient_gauge hu hu0 hq (exp_mem_gaugeGroup hf s) hc]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => spinorSMul_exp _ _ _))
  have h3 := tangentTimeDeriv_blownGradient hu hu0 hq (γ := γ) ⟨hγ, contDiff_const⟩ 0
  rw [h0, h1, funext h2] at h3
  rw [← h3]
  refine Prod.ext (funext fun y => funext fun k => deriv_const _ _)
    (Prod.ext (deriv_const _ _) (funext fun y => ?_))
  have h4 : HasDerivAt (fun s : ℝ => s * f y) (f y) 0 := hasDerivAt_mul_const (f y)
  exact ((h4.cos.smul_const _).add (h4.sin.smul_const _)).deriv.trans (by simp)

/-- **Infinitesimal gauge transformations** which do not depend on the time solve the linearised
equation. -/
theorem linearisedFlow_gaugeDirection {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) {f : Y → ℝ}
    (h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    linearisedFlow he u q γ (fun t => gaugeDirection (e := e) he u (γ t) f) = 0 := by
  funext t
  rw [linearisedFlow, hessian_gaugeDirection hu hu0 hq (isSmoothField_slice hγ.1 t) h]
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
  · exact (congrArg (· + _) (funext fun y => funext fun k => deriv_const _ _)).trans (add_zero _)
  · exact (congrArg (· + _) (deriv_const _ _)).trans (add_zero _)
  · have h1 := ((((contDiff_of_isSmoothFamily hγ.1 y).2.differentiable (by simp)
      t).hasDerivAt.mul_const ((Complex.I.re : ℍ[ℝ]) - Complex.I.im • SeibergWitten.imQ
        (direction he u y))).const_smul (f y)).deriv
    have h2 : deriv (fun s => (γ s).spinor y) t = -(blownGradient he u q (γ t)).2.2 y :=
      congrFun (congrArg (fun v : Tangent Y => v.2.2) (hf t)) y
    refine (congrArg (· + _) h1).trans ?_
    change f y • (deriv (fun s => (γ s).spinor y) t * _) + f y • (_ * _) = (0 : ℍ[ℝ])
    rw [h2, neg_mul, smul_neg, neg_add_cancel]

end MonopoleFloer
