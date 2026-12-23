/-
The half space off the axis, modulo a homothety, as the circle times an annulus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The quotient of the space off the axis by a homothety

The space `ℝ × ℂ` less its axis is the circle times the upper half plane, and the homothety of
ratio `q > 1` acts on the half plane alone.  The coordinate `exp (2 π i log ξ / log q)` makes the
quotient of the half plane the annulus `exp (-2 π² / log q) < ‖w‖ < 1`.  So a map of the space
invariant under the homothety, injective up to it and a local diffeomorphism on an invariant open
set, gives on the part off the axis an injective local diffeomorphism of an open subset of the
circle times the annulus.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.annulusCoord`: the coordinate on the half plane.

## Main results

* `SeibergWitten.TorsionSide.BallCut.annulusCoord_eq_iff`: its fibres are the orbits.
* `SeibergWitten.TorsionSide.BallCut.exists_annulusCoord_eq`: it covers the annulus.
* `SeibergWitten.TorsionSide.BallCut.exists_annulusBase`: the map of the circle times the annulus.
-/

open scoped Manifold ContDiff Topology
open Set Filter Complex

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

variable {q : ℝ} {ξ : ℂ}

/-- The coordinate of the quotient of the upper half plane by the homothety of ratio `q`. -/
def annulusCoord (q : ℝ) (ξ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * Complex.log ξ / Real.log q)

theorem norm_annulusCoord (q : ℝ) (ξ : ℂ) :
    ‖annulusCoord q ξ‖ = Real.exp (-(2 * Real.pi * ξ.arg) / Real.log q) := by
  rw [annulusCoord, Complex.norm_exp]
  congr 1
  rw [Complex.div_ofReal_re]
  simp [Complex.log_im]

/-- The upper half plane goes into the annulus. -/
theorem annulusCoord_mem_annulus (hq : 1 < q) (hξ : 0 < ξ.im) :
    Real.exp (-(2 * Real.pi ^ 2) / Real.log q) < ‖annulusCoord q ξ‖ ∧
      ‖annulusCoord q ξ‖ < 1 := by
  have hL := Real.log_pos hq
  have h0 : 0 < ξ.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hξ.le) fun h =>
      hξ.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have h1 : ξ.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi ξ) fun h => hξ.ne' (Complex.arg_eq_pi_iff.1 h).2
  rw [norm_annulusCoord]
  refine ⟨Real.exp_lt_exp.2 ((div_lt_div_iff_of_pos_right hL).2 ?_), Real.exp_lt_one_iff.2 ?_⟩
  · nlinarith [Real.pi_pos]
  · exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hL

/-- The homothety keeps the coordinate. -/
theorem annulusCoord_zpow_mul (hq : 1 < q) (k : ℤ) (hξ : ξ ≠ 0) :
    annulusCoord q (((q ^ k : ℝ) : ℂ) * ξ) = annulusCoord q ξ := by
  have hq0 : 0 < q := one_pos.trans hq
  have hL : ((Real.log q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hq).ne'
  rw [annulusCoord, annulusCoord, Complex.log_ofReal_mul (zpow_pos hq0 k) hξ, Real.log_zpow,
    Complex.ofReal_mul, Complex.ofReal_intCast,
    show 2 * (Real.pi : ℂ) * I * ((k : ℂ) * (Real.log q : ℂ) + Complex.log ξ) /
        (Real.log q : ℂ) =
      2 * (Real.pi : ℂ) * I * Complex.log ξ / (Real.log q : ℂ) + k * (2 * Real.pi * I) by
      field_simp
      ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Two points of the half plane have one coordinate when they differ by the homothety. -/
theorem annulusCoord_eq_iff (hq : 1 < q) {ξ' : ℂ} (hξ : ξ ≠ 0) (hξ' : ξ' ≠ 0) :
    annulusCoord q ξ = annulusCoord q ξ' ↔ ∃ k : ℤ, ξ' = ((q ^ k : ℝ) : ℂ) * ξ := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ (annulusCoord_zpow_mul hq k hξ).symm⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hL : ((Real.log q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hq).ne'
  have hlog : Complex.log ξ' = ((Real.log (q ^ (-n)) : ℝ) : ℂ) + Complex.log ξ := by
    rw [Real.log_zpow, Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_neg]
    field_simp at hn
    linear_combination -hn
  refine ⟨-n, ?_⟩
  calc ξ' = Complex.exp (Complex.log ξ') := (Complex.exp_log hξ').symm
    _ = ((q ^ (-n) : ℝ) : ℂ) * ξ := by
      rw [hlog, Complex.exp_add, Complex.exp_log hξ, ← Complex.ofReal_exp,
        Real.exp_log (zpow_pos (one_pos.trans hq) _)]

/-- The derivative of the coordinate. -/
theorem hasDerivAt_annulusCoord (q : ℝ) (hξ : 0 < ξ.im) :
    HasDerivAt (annulusCoord q)
      (annulusCoord q ξ * (2 * Real.pi * I * ξ⁻¹ / Real.log q)) ξ :=
  (((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inr hξ.ne'))).const_mul _).div_const
    _).cexp

/-- The coordinate is a local diffeomorphism of the half plane. -/
theorem isLocalDiffeomorphAt_annulusCoord (hq : 1 < q) (hξ : 0 < ξ.im) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (annulusCoord q) ξ := by
  refine Manifold.isLocalDiffeomorphAt_of_analyticAt ?_ ?_
  · exact (((analyticAt_const.mul (analyticAt_clog (Complex.mem_slitPlane_iff.2
      (Or.inr hξ.ne')))).div_const)).cexp
  · rw [(hasDerivAt_annulusCoord q hξ).deriv]
    have h0 : ξ ≠ 0 := fun h => by simp [h] at hξ
    exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero
      (mul_ne_zero (by simp [Real.pi_ne_zero]) (inv_ne_zero h0))
      (Complex.ofReal_ne_zero.2 (Real.log_pos hq).ne'))

/-- The representative in the half plane of a point of the annulus. -/
private def annulusLift (q : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Real.log q * Complex.log w / (2 * Real.pi * I))

private theorem annulusLift_spec (hq : 1 < q) {w : ℂ}
    (hw : Real.exp (-(2 * Real.pi ^ 2) / Real.log q) < ‖w‖) (hw1 : ‖w‖ < 1) :
    0 < (annulusLift q w).im ∧ annulusCoord q (annulusLift q w) = w := by
  have hL := Real.log_pos hq
  have h0 : 0 < ‖w‖ := (Real.exp_pos _).trans hw
  set a : ℂ := Real.log q * Complex.log w / (2 * Real.pi * I) with ha
  have ha' : a = ((Real.log q / (2 * Real.pi) : ℝ) : ℂ) * (-I * Complex.log w) := by
    rw [ha]
    push_cast
    field_simp
    linear_combination (Real.log q * Complex.log w) * I_sq
  have him : a.im = -(Real.log q * Real.log ‖w‖) / (2 * Real.pi) := by
    rw [ha', Complex.im_ofReal_mul]
    simp [Complex.log_re]
    ring
  have hlow := (Real.log_lt_log (Real.exp_pos _) hw)
  rw [Real.log_exp, div_lt_iff₀ hL] at hlow
  have hneg : Real.log ‖w‖ < 0 := Real.log_neg h0 hw1
  have hpos : 0 < a.im := by
    rw [him]
    exact div_pos (by nlinarith) (by positivity)
  have hlt : a.im < Real.pi := by
    rw [him, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [annulusLift, ← ha, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  · rw [annulusCoord, annulusLift, ← ha,
      Complex.log_exp (by linarith [Real.pi_pos]) hlt.le, ha,
      show 2 * (Real.pi : ℂ) * I * (Real.log q * Complex.log w / (2 * Real.pi * I)) /
        (Real.log q : ℂ) = Complex.log w by
        have : ((Real.log q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
        field_simp,
      Complex.exp_log (norm_pos_iff.1 h0)]

/-- The half plane covers the annulus. -/
theorem exists_annulusCoord_eq (hq : 1 < q) {w : ℂ}
    (hw : Real.exp (-(2 * Real.pi ^ 2) / Real.log q) < ‖w‖) (hw1 : ‖w‖ < 1) :
    ∃ ξ : ℂ, 0 < ξ.im ∧ annulusCoord q ξ = w :=
  ⟨_, annulusLift_spec hq hw hw1⟩

/-- The point of the space at a point of the circle times the half plane. -/
private def halfTurn (p : Circle × ℂ) : ℝ × ℂ :=
  (p.2.re, p.2.im • (p.1 : ℂ))

private theorem halfTurn_zpow_mul (q : ℝ) (k : ℤ) (b : Circle) (ξ : ℂ) :
    halfTurn (b, ((q ^ k : ℝ) : ℂ) * ξ) = q ^ k • halfTurn (b, ξ) :=
  Prod.ext (Complex.re_ofReal_mul _ _) <| by
    show (((q ^ k : ℝ) : ℂ) * ξ).im • (b : ℂ) = q ^ k • ξ.im • (b : ℂ)
    rw [Complex.im_ofReal_mul, mul_smul]

private theorem halfTurn_inj {p p' : Circle × ℂ} (hp : 0 < p.2.im) (hp' : 0 < p'.2.im)
    (h : halfTurn p = halfTurn p') : p = p' := by
  have h2 : p.2.im • (p.1 : ℂ) = p'.2.im • (p'.1 : ℂ) := congrArg Prod.snd h
  have hn : p.2.im = p'.2.im := by
    simpa [norm_smul, Circle.norm_coe, abs_of_pos hp, abs_of_pos hp'] using congrArg norm h2
  rw [← hn] at h2
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ hp.ne' h2))
    (Complex.ext (congrArg Prod.fst h) hn)

/-- The point of the circle times the half plane at a point of the space off the axis. -/
private def halfTurnInv (X : ℝ × ℂ) : Circle × ℂ :=
  (Circle.exp X.2.arg, ⟨X.1, ‖X.2‖⟩)

private theorem halfTurn_halfTurnInv (X : ℝ × ℂ) : halfTurn (halfTurnInv X) = X := by
  refine Prod.ext rfl ?_
  show ‖X.2‖ • (Circle.exp X.2.arg : ℂ) = X.2
  rw [Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

private theorem isLocalDiffeomorphAt_halfTurn {p : Circle × ℂ} (hp : 0 < p.2.im) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞ halfTurn p := by
  let U : TopologicalSpace.Opens (ℝ × ℂ) :=
    ⟨{X | X.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩
  let e : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) (Circle × ℂ) (ℝ × ℂ) ∞ :=
  { toFun := halfTurn
    invFun := halfTurnInv
    source := {p | 0 < p.2.im}
    target := U
    map_source' := fun p (hp : 0 < p.2.im) =>
      smul_ne_zero hp.ne' (Circle.coe_ne_zero p.1)
    map_target' := fun X hX => norm_pos_iff.2 hX
    left_inv' := fun p hp =>
      halfTurn_inj (norm_pos_iff.2 (smul_ne_zero hp.ne' (Circle.coe_ne_zero p.1))) hp
        (halfTurn_halfTurnInv _)
    right_inv' := fun X _ => halfTurn_halfTurnInv X
    open_source := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
    open_target := U.2
    contMDiffOn_toFun := by
      have hfst : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ (Prod.fst : Circle × ℂ → Circle) :=
        contMDiff_fst
      have hsnd : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.snd : Circle × ℂ → ℂ) :=
        contMDiff_snd
      have h : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((p.2.re, p.2.im • p.1) : ℝ × ℂ) :=
        (Complex.reCLM.contDiff.comp contDiff_snd).prodMk
          ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_fst)
      exact (h.contMDiff.comp
        ((contMDiff_coe_sphere.comp hfst).prodMk_space hsnd)).contMDiffOn
    contMDiffOn_invFun := by
      intro X hX
      have hX' : X.2 ≠ 0 := hX
      refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
      · have hs : ∀ u : U, ‖(u : ℝ × ℂ).2‖⁻¹ • (u : ℝ × ℂ).2 ∈ Metric.sphere (0 : ℂ) 1 :=
          fun u => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) u.2)
        have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞
            fun u : U => ‖(u : ℝ × ℂ).2‖⁻¹ • (u : ℝ × ℂ).2 := fun u =>
          (contMDiffAt_subtype_iff (f := fun Y : ℝ × ℂ => ‖Y.2‖⁻¹ • Y.2) (x := u)).2
            ((((contDiffAt_snd.norm ℝ u.2).inv (norm_ne_zero_iff.2 u.2)).smul
              contDiffAt_snd).contMDiffAt)
        have h' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 1) ∞ fun u : U => (halfTurnInv u).1 := by
          refine (hsm.codRestrict_sphere hs).congr fun u => Subtype.ext ?_
          show (Circle.exp (u : ℝ × ℂ).2.arg : ℂ) = ‖(u : ℝ × ℂ).2‖⁻¹ • (u : ℝ × ℂ).2
          rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.2 u.2), Circle.coe_exp, Complex.real_smul,
            Complex.norm_mul_exp_arg_mul_I]
        exact (contMDiffAt_subtype_iff (U := U) (f := fun Y => (halfTurnInv Y).1)
          (x := ⟨X, hX⟩)).1 (h' ⟨X, hX⟩)
      · refine ContDiffAt.contMDiffAt ?_
        exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp X
          (contDiffAt_fst.prodMk (contDiffAt_snd.norm ℝ hX')) }
  exact ⟨e, hp, fun _ _ => rfl⟩

/-- **The quotient of the space off the axis by a homothety is the circle times an annulus.**  A
map invariant under the homothety, injective up to it and a local diffeomorphism on an invariant
open set, gives an injective local diffeomorphism of an open subset of the circle times the
annulus, with the same image as the part off the axis. -/
theorem exists_annulusBase {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {J : ℝ × ℂ → Y} {Ω : Set (ℝ × ℂ)} (hq : 1 < q)
    (hΩ : IsOpen Ω) (hinv : ∀ X, q • X ∈ Ω ↔ X ∈ Ω) (hper : ∀ X, J (q • X) = J X)
    (hinj : ∀ X ∈ Ω, ∀ X' ∈ Ω, J X = J X' → ∃ k : ℤ, X' = q ^ k • X)
    (hloc : ∀ X ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J X) :
    ∃ (J' : Circle × ℂ → Y) (D : Set (Circle × ℂ)), IsOpen D ∧ InjOn J' D ∧
      (∀ p ∈ D, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ J' p ∧
        Real.exp (-(2 * Real.pi ^ 2) / Real.log q) < ‖p.2‖ ∧ ‖p.2‖ < 1) ∧
      J' '' D = J '' {X | X ∈ Ω ∧ X.2 ≠ 0} ∧
      ∀ (b : Circle) (ξ : ℂ), 0 < ξ.im →
        (((b, annulusCoord q ξ) ∈ D ↔ (ξ.re, ξ.im • (b : ℂ)) ∈ Ω) ∧
          J' (b, annulusCoord q ξ) = J (ξ.re, ξ.im • (b : ℂ))) := by
  have hq0 : q ≠ 0 := (one_pos.trans hq).ne'
  have hpow : ∀ (k : ℤ) (X : ℝ × ℂ), (q ^ k • X ∈ Ω ↔ X ∈ Ω) ∧ J (q ^ k • X) = J X := by
    intro k
    induction k using Int.induction_on with
    | zero => intro X; simp
    | succ i ih =>
      intro X
      rw [zpow_add_one₀ hq0, ← smul_smul]
      exact ⟨(ih _).1.trans (hinv X), (ih _).2.trans (hper X)⟩
    | pred i ih =>
      intro X
      have h : q ^ (-(i : ℤ) - 1) • X = q ^ (-(i : ℤ)) • q⁻¹ • X := by
        rw [smul_smul, zpow_sub_one₀ hq0]
      have hX : q • q⁻¹ • X = X := smul_inv_smul₀ hq0 X
      rw [h]
      refine ⟨(ih _).1.trans ?_, (ih _).2.trans ?_⟩
      · rw [← hinv, hX]
      · rw [← hper, hX]
  set J' : Circle × ℂ → Y := fun p => J (halfTurn (p.1, annulusLift q p.2)) with hJ'
  set D : Set (Circle × ℂ) := {p | Real.exp (-(2 * Real.pi ^ 2) / Real.log q) < ‖p.2‖ ∧
    ‖p.2‖ < 1 ∧ halfTurn (p.1, annulusLift q p.2) ∈ Ω} with hD
  have hkey : ∀ (b : Circle) (ξ : ℂ), 0 < ξ.im →
      (((b, annulusCoord q ξ) ∈ D ↔ halfTurn (b, ξ) ∈ Ω) ∧
        J' (b, annulusCoord q ξ) = J (halfTurn (b, ξ))) := by
    intro b ξ hξ
    obtain ⟨h1, h2⟩ := annulusCoord_mem_annulus hq hξ
    obtain ⟨h3, h4⟩ := annulusLift_spec hq h1 h2
    obtain ⟨k, hk⟩ := (annulusCoord_eq_iff hq (fun h => by simp [h] at hξ)
      (fun h => by simp [h] at h3)).1 h4.symm
    have hlift : halfTurn (b, annulusLift q (annulusCoord q ξ)) = q ^ k • halfTurn (b, ξ) := by
      rw [hk, halfTurn_zpow_mul]
    refine ⟨⟨fun h => ?_, fun h => ⟨h1, h2, ?_⟩⟩, ?_⟩
    · exact (hpow k _).1.1 (hlift ▸ h.2.2)
    · exact hlift.symm ▸ (hpow k _).1.2 h
    · show J (halfTurn (b, annulusLift q (annulusCoord q ξ))) = _
      rw [hlift, (hpow k _).2]
  -- every point of `D` is the coordinate of a point of the half plane
  have hrep : ∀ p ∈ D, ∃ ξ, 0 < ξ.im ∧ annulusCoord q ξ = p.2 ∧ halfTurn (p.1, ξ) ∈ Ω :=
    fun p hp => ⟨_, (annulusLift_spec hq hp.1 hp.2.1).1, (annulusLift_spec hq hp.1 hp.2.1).2,
      hp.2.2⟩
  have hnhds : ∀ (b : Circle) (ξ : ℂ), 0 < ξ.im →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (Prod.map id (annulusCoord q)) (b, ξ) := fun b ξ hξ =>
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph b).prodMap
      (isLocalDiffeomorphAt_annulusCoord hq hξ)
  have hev : ∀ (b : Circle) (ξ : ℂ), 0 < ξ.im → ∀ᶠ u : Circle × ℂ in 𝓝 (b, ξ), 0 < u.2.im :=
    fun b ξ hξ => (Complex.continuous_im.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds hξ)
  refine ⟨J', D, isOpen_iff_mem_nhds.2 fun p hp => ?_, fun p hp p' hp' h => ?_, fun p hp => ?_,
    ?_, hkey⟩
  · obtain ⟨ξ, hξ, hξp, hξΩ⟩ := hrep p hp
    have hc := (isLocalDiffeomorphAt_halfTurn (p := (p.1, ξ)) hξ).contMDiffAt.continuousAt
    rw [show p = Prod.map id (annulusCoord q) (p.1, ξ) from Prod.ext rfl hξp.symm,
      ← (hnhds p.1 ξ hξ).map_nhds_eq', mem_map]
    filter_upwards [hev p.1 ξ hξ, hc.eventually (hΩ.mem_nhds hξΩ)] with u hu huΩ
    exact (hkey u.1 u.2 hu).1.2 huΩ
  · obtain ⟨ξ, hξ, hξp, hξΩ⟩ := hrep p hp
    obtain ⟨ξ', hξ', hξp', hξΩ'⟩ := hrep p' hp'
    rw [← Prod.mk.eta (p := p), ← hξp, (hkey p.1 ξ hξ).2, ← Prod.mk.eta (p := p'), ← hξp',
      (hkey p'.1 ξ' hξ').2] at h
    obtain ⟨k, hk⟩ := hinj _ hξΩ _ hξΩ' h
    rw [← halfTurn_zpow_mul] at hk
    have hkim : 0 < (((q ^ k : ℝ) : ℂ) * ξ).im := by
      rw [Complex.im_ofReal_mul]
      exact mul_pos (zpow_pos (one_pos.trans hq) k) hξ
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (halfTurn_inj (p := (p'.1, ξ')) (p' := (p.1, ((q ^ k : ℝ) : ℂ) * ξ)) hξ' hkim hk)
    refine Prod.ext h1.symm ?_
    rw [← hξp, ← hξp']
    exact (annulusCoord_eq_iff hq (fun h => by simp [h] at hξ)
      (fun h => by simp [h] at hξ')).2 ⟨k, h2⟩
  · refine ⟨?_, hp.1, hp.2.1⟩
    obtain ⟨ξ, hξ, hξp, hξΩ⟩ := hrep p hp
    rw [show p = Prod.map id (annulusCoord q) (p.1, ξ) from Prod.ext rfl hξp.symm]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hnhds p.1 ξ hξ)
      (j' := J ∘ halfTurn) ?_ ?_
    · exact IsLocalDiffeomorphAt.comp (𝓡 3) Y (isLocalDiffeomorphAt_halfTurn hξ)
        (hloc _ hξΩ)
    · filter_upwards [hev p.1 ξ hξ] with u hu
      exact (hkey u.1 u.2 hu).2
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨hp.2.2, smul_ne_zero (annulusLift_spec hq hp.1 hp.2.1).1.ne'
        (Circle.coe_ne_zero _)⟩, rfl⟩
    · rintro ⟨X, ⟨hX, hX2⟩, rfl⟩
      have him : 0 < (halfTurnInv X).2.im := norm_pos_iff.2 hX2
      refine ⟨((halfTurnInv X).1, annulusCoord q (halfTurnInv X).2), ?_, ?_⟩
      · rw [(hkey _ _ him).1, Prod.mk.eta, halfTurn_halfTurnInv]
        exact hX
      · rw [(hkey _ _ him).2, Prod.mk.eta, halfTurn_halfTurnInv]

end SeibergWitten.TorsionSide.BallCut

end
