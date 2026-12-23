/-
A field of the window which the twist moves along a segment of fields without zeros.
-/
import Canon.Lemmas.Kirby.CrossingCircle.TwistTube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A field of the window adapted to the twist

The twist keeps the height and, away from the axis, turns each circle about it.  A field which
commutes with the rotations about the axis and points up near the axis is carried by the twist to
one which is joined to it by a line of fields without zeros.  Such is the field `(1, i z)`, changed
near the crossing circle to minus the radial field of a tube of the circle with a cut-off
longitudinal part.

## Main results

* `Kirby.CrossingCircle.twist_line_ne_zero`: the line has no zeros.
* `Kirby.CrossingCircle.exists_twistModelField`: the field.
-/

open Set Function Complex Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Kirby.CrossingCircle

/-- Away from the axis the twist turns the circles. -/
theorem twist_eq_turn_of_le {p : ℝ × ℂ} (h : 9 / 5 ≤ ‖p.2‖ ^ 2) :
    twist p = (p.1, turn p.1 (‖p.2‖ ^ 2) * p.2) := by
  simp [twist, shrink, cutoff_of_ge h]

/-- The twist keeps the first component of a vector. -/
theorem fderiv_twist_apply_fst {p : ℝ × ℂ} (hp : p ∉ crossingCircle) (v : ℝ × ℂ) :
    (fderiv ℝ twist p v).1 = v.1 := by
  have h := ((contDiffAt_twist hp).differentiableAt (by simp)).hasFDerivAt
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp p h).unique
    (hasFDerivAt_fst : HasFDerivAt (fun x : ℝ × ℂ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p)
  exact DFunLike.congr_fun h1 v

/-- **The line between a symmetric field and its image by the twist has no zeros.**  The field
points up near the axis and commutes with the rotations about it away from the axis. -/
theorem twist_line_ne_zero {Y : ℝ × ℂ → ℝ × ℂ} (hY : ∀ p ∈ core, Y p ≠ 0)
    (hup : ∀ p ∈ core, ‖p.2‖ ^ 2 < 2 → (Y p).1 = 1)
    (hrot : ∀ p ∈ core, 2 ≤ ‖p.2‖ ^ 2 → ∀ a : ℂ, ‖a‖ = 1 →
      Y (p.1, a * p.2) = ((Y p).1, a * (Y p).2))
    {p : ℝ × ℂ} (hp : p ∈ core) (hc : p ∉ crossingCircle) (s : ℝ) :
    (1 - s) • fderiv ℝ twist p (Y p) + s • Y (twist p) ≠ 0 := by
  intro h0
  have h1 := congrArg Prod.fst h0
  simp only [Prod.fst_add, Prod.smul_fst, fderiv_twist_apply_fst hc, smul_eq_mul,
    Prod.fst_zero] at h1
  rcases lt_or_ge (‖p.2‖ ^ 2) 2 with hq | hq
  · have hx : twist p ∈ core :=
      ⟨by simpa using hp.1, mem_closedBall_zero_iff.2
        ((norm_twist_le p).trans (mem_closedBall_zero_iff.1 hp.2))⟩
    have hq' : ‖(twist p).2‖ ^ 2 < 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_twist_le p) 2).trans_lt hq
    rw [hup p hp hq, hup _ hx hq'] at h1
    linarith
  set q := ‖p.2‖ ^ 2 with hqdef
  set a := turn p.1 q with ha
  have htw : twist p = (p.1, a * p.2) := twist_eq_turn_of_le (by linarith)
  rw [htw, hrot p hp hq a (norm_turn _ _)] at h1 h0
  simp only at h1
  have hu : (Y p).1 = 0 := by linarith
  -- the derivative of the turn
  have hpair : ((p.1, q) : ℝ × ℝ) ≠ (0, 9) := turnPair_ne hc
  set A := fderiv ℝ (fun x : ℝ × ℝ => turn x.1 x.2) (p.1, q)
  have hA : HasFDerivAt (fun x : ℝ × ℝ => turn x.1 x.2) A (p.1, q) :=
    ((contDiffAt_turn hpair).differentiableAt (by simp)).hasFDerivAt
  have hperp : ∀ v, ⟪a, A v⟫ = 0 := fun v => by
    have h2 := hA.norm_sq
    rw [show (fun x : ℝ × ℝ => ‖turn x.1 x.2‖ ^ 2) = fun _ => (1 : ℝ) from
      funext fun x => by simp [norm_turn]] at h2
    have h3 := DFunLike.congr_fun (h2.unique (hasFDerivAt_const _ _)) v
    have h4 : 2 * ⟪a, A v⟫ = 0 := by simpa [a, -Complex.inner] using h3
    linarith
  have hsq : HasFDerivAt (fun x : ℝ × ℂ => ‖x.2‖ ^ 2)
      ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hasFDerivAt_id p.2).norm_sq.comp p hasFDerivAt_snd
  have hd : HasFDerivAt (fun x : ℝ × ℂ => turn x.1 (‖x.2‖ ^ 2) * x.2)
      (a • ContinuousLinearMap.snd ℝ ℝ ℂ +
        p.2 • A.comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) p :=
    (hA.comp p (hasFDerivAt_fst.prodMk hsq)).mul hasFDerivAt_snd
  have hev : twist =ᶠ[𝓝 p] fun x => (x.1, turn x.1 (‖x.2‖ ^ 2) * x.2) := by
    filter_upwards [(continuous_snd.norm.pow 2).continuousAt.eventually_const_lt
      (show (9 / 5 : ℝ) < ‖p.2‖ ^ 2 by linarith)] with x hx
    exact twist_eq_turn_of_le hx.le
  rw [((hasFDerivAt_fst.prodMk hd).congr_of_eventuallyEq hev).fderiv] at h0
  set v := (Y p).2 with hv
  set D := A ((Y p).1, 2 * ⟪p.2, v⟫)
  have h2 : a * v + ((1 - s : ℝ) : ℂ) * (p.2 * D) = 0 := by
    refine Eq.trans ?_ (congrArg Prod.snd h0)
    simp [D, v, Complex.real_smul]
    ring_nf
  have hmul : ∀ x y z : ℂ, ⟪x * z, y * z⟫ = ‖z‖ ^ 2 * ⟪x, y⟫ := fun x y z => by
    simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hzv : ⟪p.2, v⟫ = 0 := by
    have h3 := congrArg (fun x => ⟪a * p.2, x⟫) h2
    simp only [← Complex.real_smul, inner_add_right, real_inner_smul_right, inner_zero_right] at h3
    rw [mul_comm p.2 D, hmul a D, hperp, mul_comm a p.2, mul_comm a v, hmul p.2 v a,
      show ‖a‖ = 1 from norm_turn _ _] at h3
    simpa using h3
  have hD : D = 0 := by
    show A _ = 0
    rw [hu, hzv, mul_zero]
    exact map_zero A
  rw [hD, mul_zero, mul_zero, add_zero, mul_eq_zero] at h2
  exact hY p hp (Prod.ext hu (h2.resolve_left (turn_ne_zero _ _)))

section Tube

variable {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)

/-- The tube with the disc coordinate changed by `φ`. -/
private def tubeVia (φ : ℂ → ℂ) (x : ℝ × ℂ) : ℝ × ℂ := tubeCoord (x.1, φ x.2)

include hφ in
private theorem contDiff_tubeVia : ContDiff ℝ ∞ (tubeVia φ) :=
  contDiff_tubeCoord.comp (contDiff_fst.prodMk (hφ.comp contDiff_snd))

private theorem tubeVia_add (t θ : ℝ) (w : ℂ) :
    tubeVia φ (t + θ, w) = ((tubeVia φ (t, w)).1, exp (θ * I) * (tubeVia φ (t, w)).2) := by
  refine Prod.ext rfl ?_
  simp only [tubeVia, tubeCoord]
  push_cast
  rw [add_mul, exp_add]
  ring

include hφ in
/-- Derivatives commute with the rotations. -/
private theorem fderiv_tubeVia_add (t θ : ℝ) (w : ℂ) (v : ℝ × ℂ) :
    fderiv ℝ (tubeVia φ) (t + θ, w) v =
      ((fderiv ℝ (tubeVia φ) (t, w) v).1,
        exp (θ * I) * (fderiv ℝ (tubeVia φ) (t, w) v).2) := by
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ (exp (θ * I))).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hK : ∀ x, HasFDerivAt (tubeVia φ) (fderiv ℝ (tubeVia φ) x) x := fun x =>
    ((contDiff_tubeVia hφ).differentiable (by simp) x).hasFDerivAt
  have h1 : HasFDerivAt (fun x => L (tubeVia φ x))
      (L.comp (fderiv ℝ (tubeVia φ) (t, w))) (t, w) := L.hasFDerivAt.comp _ (hK _)
  have h2 : HasFDerivAt (fun x : ℝ × ℂ => tubeVia φ (x + (θ, 0)))
      (fderiv ℝ (tubeVia φ) ((t, w) + (θ, 0))) (t, w) := by
    have h2' := (hK _).comp (t, w) ((hasFDerivAt_id (𝕜 := ℝ) (t, w)).add_const ((θ, 0) : ℝ × ℂ))
    simpa [Function.comp_def] using h2'
  have hfun : (fun x : ℝ × ℂ => tubeVia φ (x + (θ, 0))) = fun x => L (tubeVia φ x) :=
    funext fun ⟨a, b⟩ => by simpa [L] using tubeVia_add a θ b
  rw [hfun] at h2
  simpa [L] using DFunLike.congr_fun (h2.unique h1) v

include hφ in
/-- Along the circle the tube turns, and across it it does not. -/
private theorem inner_fderiv_tubeVia (x : ℝ × ℂ) (v : ℝ × ℂ) :
    ⟪I * (tubeVia φ x).2, (fderiv ℝ (tubeVia φ) x v).2⟫ = v.1 * ‖(tubeVia φ x).2‖ ^ 2 := by
  obtain ⟨t, w⟩ := x
  obtain ⟨c, b⟩ := v
  set z := (tubeVia φ (t, w)).2 with hz
  set B : ℂ → ℝ := fun y => √((halfPlane (discCoord (φ y))).2)
  let ℓ : ℝ × ℂ →L[ℝ] ℝ :=
    (innerSL ℝ (I * z)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hline : HasDerivAt (fun s : ℝ => ((t, w) : ℝ × ℂ) + s • (c, b)) (c, b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((c, b) : ℝ × ℂ)).const_add (t, w)
  have hF : HasFDerivAt (tubeVia φ) (fderiv ℝ (tubeVia φ) (t, w))
      (((t, w) : ℝ × ℂ) + (0 : ℝ) • (c, b)) := by
    simpa using ((contDiff_tubeVia hφ).differentiable (by simp) (t, w)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => ℓ (tubeVia φ ((t, w) + s • (c, b))))
      (ℓ (fderiv ℝ (tubeVia φ) (t, w) (c, b))) 0 := by
    simpa [Function.comp_def] using
      ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF.comp_hasDerivAt (0 : ℝ) hline)
  have hform : ∀ s : ℝ, ℓ (tubeVia φ ((t, w) + s • (c, b))) =
      B w * B (w + s • b) * Real.sin (s * c) := fun s => by
    simp only [ℓ, hz, tubeVia, tubeCoord, B, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Complex.inner, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [show s * c = (t + s * c) - t by ring, Real.sin_sub]
    ring_nf
  simp only [hform] at h1
  have hB : DifferentiableAt ℝ (fun s : ℝ => B w * B (w + s • b)) 0 := by
    refine DifferentiableAt.const_mul ?_ _
    have hin : ContDiff ℝ ∞ fun s : ℝ => discCoord (φ (w + s • b)) :=
      contDiff_discCoord.comp (hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hd : ContDiffAt ℝ ∞ (fun s : ℝ => (halfPlane (discCoord (φ (w + s • b)))).2) 0 :=
      (ContDiffAt.comp (g := halfPlane) (0 : ℝ) (contDiffAt_halfPlane (norm_discCoord_lt _))
        hin.contDiffAt).snd
    have hpos : 0 < (halfPlane (discCoord (φ (w + (0 : ℝ) • b)))).2 := by
      have := abs_le.1 (halfPlane_bounds (norm_discCoord_lt (φ (w + (0 : ℝ) • b)))).2
      linarith
    exact (hd.differentiableAt (by simp)).sqrt hpos.ne'
  have h2 := hB.hasDerivAt.mul (((hasDerivAt_id (0 : ℝ)).mul_const c).sin)
  simp only [id, zero_smul, add_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero, zero_add,
    one_mul] at h2
  have h3 : ℓ (fderiv ℝ (tubeVia φ) (t, w) (c, b)) = B w * B w * c := h1.unique h2
  refine h3.trans ?_
  rw [hz]
  simp only [tubeVia, tubeCoord, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one, sq_abs, B]
  ring

variable (hinj : Injective φ) (hd : ∀ w, Injective (fderiv ℝ φ w))

include hφ hd in
private theorem fderiv_tubeVia_injective (x : ℝ × ℂ) : Injective (fderiv ℝ (tubeVia φ) x) := by
  have h : HasFDerivAt (fun y : ℝ × ℂ => (y.1, φ y.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ φ x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    hasFDerivAt_fst.prodMk
      ((hφ.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd)
  rw [show tubeVia φ = tubeCoord ∘ fun y : ℝ × ℂ => (y.1, φ y.2) from rfl,
    ((contDiff_tubeCoord.differentiable (by simp) _).hasFDerivAt.comp x h).fderiv]
  exact (fderiv_tubeCoord_injective _).comp fun a b hab =>
    Prod.ext (congrArg Prod.fst hab :) (hd _ (congrArg Prod.snd hab :))

include hφ hd in
private theorem isLocalInverse_tubeVia (x : ℝ × ℂ) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ), ⇑e = tubeVia φ ∧ x ∈ e.source ∧
      ContDiffAt ℝ ∞ e.symm (tubeVia φ x) := by
  have hi := fderiv_tubeVia_injective hφ hd x
  let A : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (tubeVia φ) x).toLinearMap hi).toContinuousLinearEquiv
  have hf : HasFDerivAt (tubeVia φ) (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) x := by
    rw [show (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) = fderiv ℝ (tubeVia φ) x from
      ContinuousLinearMap.ext fun v => rfl]
    exact ((contDiff_tubeVia hφ).differentiable (by simp) x).hasFDerivAt
  have hc := (contDiff_tubeVia hφ).contDiffAt (x := x)
  exact ⟨hc.toOpenPartialHomeomorph _ hf (by simp),
    ContDiffAt.toOpenPartialHomeomorph_coe hc hf (by simp),
    ContDiffAt.mem_toOpenPartialHomeomorph_source hc hf (by simp),
    ContDiffAt.to_localInverse hc hf (by simp)⟩

include hinj in
private theorem tubeVia_eq {x y : ℝ × ℂ} (h : tubeVia φ x = tubeVia φ y) :
    ∃ k : ℤ, y = (x.1 + k * (2 * Real.pi), x.2) := by
  obtain ⟨hw, k, hk⟩ := tubeCoord_injective h
  exact ⟨-k, Prod.ext (by push_cast; linarith [show x.1 - y.1 = _ from hk]) (hinj hw).symm⟩

/-- The field along the tube: cut off along the circle, radial across it. -/
private def tubeField (φ : ℂ → ℂ) (c : ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  fderiv ℝ (tubeVia φ) (invFun (tubeVia φ) p)
    (c (invFun (tubeVia φ) p).2, -(invFun (tubeVia φ) p).2)

include hφ hinj in
private theorem tubeField_tubeVia (c : ℂ → ℝ) (x : ℝ × ℂ) :
    tubeField φ c (tubeVia φ x) = fderiv ℝ (tubeVia φ) x (c x.2, -x.2) := by
  obtain ⟨t, w⟩ := x
  obtain ⟨k, hk⟩ := tubeVia_eq hinj
    (invFun_eq (f := tubeVia φ) ⟨(t, w), rfl⟩).symm
  have he : exp (((k * (2 * Real.pi) : ℝ) : ℂ) * I) = 1 := by
    push_cast
    rw [mul_assoc]
    exact exp_int_mul_two_pi_mul_I k
  rw [tubeField, hk, fderiv_tubeVia_add hφ, he]
  simp

end Tube

/-- The distance from the crossing circle, squared, in height and squared radius. -/
private def circleGap (p : ℝ × ℂ) : ℝ := p.1 ^ 2 + (‖p.2‖ ^ 2 - 9) ^ 2

private theorem continuous_circleGap : Continuous circleGap :=
  (continuous_fst.pow 2).add (((continuous_snd.norm.pow 2).sub continuous_const).pow 2)

private theorem mem_crossingCircle_of_circleGap {p : ℝ × ℂ} (h : circleGap p = 0) :
    p ∈ crossingCircle := by
  unfold circleGap at h
  have h1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg (‖p.2‖ ^ 2 - 9)]
  have h2 : (‖p.2‖ ^ 2 - 9) ^ 2 = 0 := by linarith
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1,
    by nlinarith [norm_nonneg p.2, pow_eq_zero_iff two_ne_zero |>.1 h2]⟩

/-- **A field of the window adapted to the twist.**  It is `H` outside the core, near the
crossing circle minus the radial field of the tube with disc coordinate changed by `φ` with a
longitudinal part, and it and its image by the twist are joined by a line without zeros. -/
theorem exists_twistModelField {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ)
    (hd : ∀ w, Injective (fderiv ℝ φ w)) (hφ0 : φ 0 = 0) {c : ℂ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc0 : c 0 = 1) (hc1 : ∀ w, 0 ≤ c w) {H : ℝ × ℂ → ℝ × ℂ} (hH : ContDiffOn ℝ ∞ H window)
    (hH0 : ∀ p ∈ window, H p ≠ 0) (hH1 : ∀ p ∈ core, H p = (1, I * p.2)) :
    ∃ Y : ℝ × ℂ → ℝ × ℂ, ContDiffOn ℝ ∞ Y window ∧ (∀ p ∈ window, Y p ≠ 0) ∧
      (∀ p ∉ core, Y p = H p) ∧
      (∃ δ > 0, ∀ x : ℝ × ℂ, ‖x.2‖ < δ → Y (tubeCoord (x.1, φ x.2)) =
        fderiv ℝ (fun y : ℝ × ℂ => tubeCoord (y.1, φ y.2)) x (c x.2, -x.2)) ∧
      ∀ p ∈ core, p ∉ crossingCircle → ∀ s : ℝ,
        (1 - s) • fderiv ℝ twist p (Y p) + s • Y (twist p) ≠ 0 := by
  have hU : IsOpen (range (tubeVia φ)) := by
    refine isOpen_iff_mem_nhds.2 fun _ ⟨x, hx⟩ => hx ▸ ?_
    obtain ⟨e, he, hxe, -⟩ := isLocalInverse_tubeVia hφ hd x
    exact mem_of_superset ((e.open_target).mem_nhds (he ▸ e.map_source hxe))
      fun y hy => ⟨e.symm y, by rw [← he]; exact e.right_inv hy⟩
  have hcircle : crossingCircle ⊆ range (tubeVia φ) := fun p ⟨h1, h2⟩ => by
    refine ⟨(arg p.2, 0), ?_⟩
    rw [tubeVia, hφ0, tubeCoord_zero]
    refine Prod.ext h1.symm ?_
    conv_rhs => rw [← norm_mul_exp_arg_mul_I p.2, h2]
    push_cast
    rfl
  obtain ⟨ε, hε, hε1, hεU⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ p, circleGap p ≤ ε → p ∈ range (tubeVia φ) ∧ p ∈ core := by
    have hcore : ∀ p, circleGap p ≤ 1 / 2 → p ∈ core := fun p hp => by
      unfold circleGap at hp
      refine ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (‖p.2‖ ^ 2 - 9)]) one_pos.le),
        mem_closedBall_zero_iff.2 ?_⟩
      by_contra h4
      nlinarith [sq_nonneg p.1, norm_nonneg p.2,
        mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 4) (not_le.1 h4)]
    rcases (core \ range (tubeVia φ)).eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, by norm_num, le_rfl, fun p hp => ⟨by_contra fun h =>
        (he ▸ ⟨hcore p hp, h⟩ : p ∈ (∅ : Set (ℝ × ℂ))), hcore p hp⟩⟩
    obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_core.diff hU).exists_isMinOn hne
      continuous_circleGap.continuousOn
    have hpos : 0 < circleGap p₀ := lt_of_le_of_ne
      (by unfold circleGap; positivity) fun h =>
        hp₀.2 (hcircle (mem_crossingCircle_of_circleGap h.symm))
    refine ⟨min (circleGap p₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      fun p hp => ⟨?_, hcore p (hp.trans (min_le_right _ _))⟩⟩
    by_contra h
    have := hmin ⟨hcore p (hp.trans (min_le_right _ _)), h⟩
    linarith [hp.trans (min_le_left _ _), show circleGap p₀ ≤ circleGap p from this]
  let χ : ℝ × ℂ → ℝ := fun p => Real.smoothTransition (2 - 2 * circleGap p / ε)
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_const.mul ((contDiff_fst.pow 2).add
      (((contDiff_snd.norm_sq ℝ).sub contDiff_const).pow 2))).div_const _))
  have hχ : ∀ p, χ p ≠ 0 → circleGap p < ε := fun p hp => by
    by_contra h
    refine hp (Real.smoothTransition.zero_of_nonpos ?_)
    rw [not_lt] at h
    rw [sub_nonpos, le_div_iff₀ hε]
    linarith
  let R := tubeField φ c
  let Y : ℝ × ℂ → ℝ × ℂ := fun p => (1 - χ p) • H p + χ p • R p
  have hYH : ∀ p, χ p = 0 → Y p = H p := fun p hp => by simp [Y, hp]
  have hR : ∀ x, R (tubeVia φ x) = fderiv ℝ (tubeVia φ) x (c x.2, -x.2) :=
    tubeField_tubeVia hφ hinj c
  have hnorm : ∀ p ∈ range (tubeVia φ), 7 ≤ ‖p.2‖ ^ 2 := by
    rintro _ ⟨x, rfl⟩
    rw [tubeVia, norm_sq_tubeCoord]
    linarith [(abs_le.1 (halfPlane_bounds (norm_discCoord_lt (φ x.2))).2).1]
  have hY0 : ∀ p ∈ window, Y p ≠ 0 := fun p hp h0 => by
    rcases eq_or_ne (χ p) 0 with hz | hz
    · exact hH0 p hp ((hYH p hz).symm.trans h0)
    obtain ⟨⟨x, rfl⟩, hcp⟩ := hεU p (hχ p hz).le
    simp only [Y, hH1 _ hcp, hR] at h0
    have hb := inner_fderiv_tubeVia hφ x (c x.2, -x.2)
    have h1 := congrArg (fun v : ℝ × ℂ => ⟪I * (tubeVia φ x).2, v.2⟫) h0
    simp only [Prod.snd_add, Prod.smul_snd, inner_add_right, real_inner_smul_right, hb,
      Prod.snd_zero, inner_zero_right, real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I,
      one_mul] at h1
    have hq : 0 < ‖(tubeVia φ x).2‖ ^ 2 := by linarith [hnorm _ (mem_range_self x)]
    set k := χ (tubeVia φ x)
    have hk0 : 0 < k := lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm hz)
    have hk1 : k ≤ 1 := Real.smoothTransition.le_one _
    have h2 : (1 - k) + k * c x.2 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hq.ne'
      rw [← h1]
      ring
    have hk : k = 1 := by nlinarith [mul_nonneg hk0.le (hc1 x.2)]
    simp only [hk, sub_self, zero_smul, one_smul, zero_add] at h0
    have h3 := fderiv_tubeVia_injective hφ hd x (h0.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h3
    rw [h3.2, hc0] at h3
    exact one_ne_zero h3.1
  refine ⟨Y, fun p hp => ?_, hY0, fun p hp => hYH p (by_contra fun h => hp (hεU p (hχ p h).le).2),
    ?_, fun p hp hcp s => twist_line_ne_zero (fun y hy => hY0 y (core_subset_window hy))
      (fun y hy hq => ?_) (fun y hy hq a ha => ?_) hp hcp s⟩
  · have hHp := hH.contDiffAt (isOpen_window.mem_nhds hp)
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hpU : p ∈ range (tubeVia φ)
    · obtain ⟨x, rfl⟩ := hpU
      obtain ⟨e, he, hxe, hes⟩ := isLocalInverse_tubeVia hφ hd x
      refine ((contDiffAt_const.sub hχs.contDiffAt).smul hHp).add (hχs.contDiffAt.smul ?_)
      have hS : ContDiff ℝ ∞ fun y : ℝ × ℂ => fderiv ℝ (tubeVia φ) y (c y.2, -y.2) :=
        ((contDiff_tubeVia hφ).fderiv_right (by simp)).clm_apply
          ((hc.comp contDiff_snd).prodMk contDiff_snd.neg)
      refine (hS.contDiffAt.comp _ hes).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds (he ▸ e.map_source hxe)] with y hy
      have : tubeVia φ (e.symm y) = y := by rw [← he]; exact e.right_inv hy
      conv_lhs => rw [← this]
      exact hR _
    · refine hHp.congr_of_eventuallyEq ?_
      filter_upwards [continuous_circleGap.continuousAt.eventually_const_lt
        (lt_of_not_ge fun h => hpU (hεU p h).1 : ε < circleGap p)] with y hy
      exact hYH y (by_contra fun h => (hχ y h).asymm hy)
  · have h0 : ∀ t, circleGap (tubeVia φ (t, 0)) = 0 := fun t => by
      simp [circleGap, tubeVia, hφ0, tubeCoord_zero]
      norm_num
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), circleGap (tubeVia φ (0, w)) < ε / 2 :=
      ((continuous_circleGap.comp ((contDiff_tubeVia hφ).continuous.comp
        (continuous_const.prodMk continuous_id))).continuousAt).eventually_lt_const (by
          show circleGap (tubeVia φ ((0 : ℝ), (0 : ℂ))) < ε / 2
          rw [h0]
          linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hg : circleGap (tubeVia φ x) < ε / 2 := by
      have hh := hball (y := x.2) (by rwa [dist_zero_right])
      have hx' := tubeVia_add (φ := φ) 0 x.1 x.2
      rw [zero_add] at hx'
      rw [show x = (x.1, x.2) from rfl, hx', circleGap, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      exact hh
    have hk : χ (tubeVia φ x) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_sub_comm, div_le_iff₀ hε]
      linarith
    show (1 - χ (tubeVia φ x)) • H _ + χ (tubeVia φ x) • R _ = _
    rw [hk, sub_self, zero_smul, one_smul, zero_add]
    exact hR x
  · rw [hYH y (by_contra fun h => ?_), hH1 y hy]
    linarith [hnorm y (hεU y (hχ y h).le).1]
  · have hy' : (y.1, a * y.2) ∈ core := ⟨hy.1, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, ha, one_mul]; exact mem_closedBall_zero_iff.1 hy.2)⟩
    have hgap : circleGap (y.1, a * y.2) = circleGap y := by simp [circleGap, ha]
    have hχa : χ (y.1, a * y.2) = χ y := by simp only [χ, hgap]
    have hRa : χ y ≠ 0 → R (y.1, a * y.2) = ((R y).1, a * (R y).2) := fun hz => by
      obtain ⟨x, rfl⟩ := (hεU y (hχ y hz).le).1
      have hexp : exp ((arg a : ℝ) * I) = a := by
        conv_rhs => rw [← norm_mul_exp_arg_mul_I a, ha, ofReal_one, one_mul]
      have hxa := tubeVia_add (φ := φ) x.1 (arg a) x.2
      rw [hexp] at hxa
      rw [← hxa, hR, hR, fderiv_tubeVia_add hφ, hexp]
    simp only [Y, hχa, hH1 y hy, hH1 _ hy']
    rcases eq_or_ne (χ y) 0 with hz | hz
    · simp [hz, mul_left_comm]
    · rw [hRa hz]
      refine Prod.ext rfl ?_
      simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
      ring

end Kirby.CrossingCircle

end
