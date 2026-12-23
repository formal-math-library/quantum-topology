/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Canon.Teichmuller.TwistCoordinate
import Mathlib.Analysis.Real.Cardinality

/-!
# Closed geodesics of hyperbolic deck transformations

In coordinates in which a deck transformation is a dilation the imaginary axis covers the closed
geodesic in the free homotopy class of the loops of the transformation, and it is the only one,
up to the deck group, the shifts along the axis and, for the lines in its image, the half turn.

## Main statements

* `Teichmuller.IsUniformization.exists_geodesic_loop`: the closed geodesic.
* `Teichmuller.IsUniformization.exists_eq_of_geodesic_loop`: it is unique.
* `Teichmuller.IsUniformization.exists_eq_of_line_subset`: the lines in its image.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller

/-- The real part of a radial point. -/
theorem radialPoint_re (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (radialPoint R s).re = R * (Real.sinh s / Real.cosh s) := rfl

/-- The height of a radial point. -/
theorem radialPoint_im (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (radialPoint R s).im = R / Real.cosh s := rfl

/-- The axis. -/
theorem exists_eq_radialPoint {w : ℍ} (hw : w.re = 0) :
    w = radialPoint ⟨w.im, w.im_pos⟩ 0 :=
  UpperHalfPlane.ext (Complex.ext (by simp [radialPoint, hw]) (by simp [radialPoint]))

/-- Dilations shift the radial points. -/
theorem dil_smul_radialPoint (t : ℝ) (R : {R : ℝ // 0 < R}) (s : ℝ) :
    dil t • radialPoint R s =
      radialPoint ⟨Real.exp (2 * t) * R, mul_pos (Real.exp_pos _) R.2⟩ s := by
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · rw [coe_re, coe_re, dil_smul_re, radialPoint_re, radialPoint_re]
    ring
  · rw [coe_im, coe_im, dil_smul_im, radialPoint_im, radialPoint_im]
    ring

/-- The half turn reverses the axis and exchanges its sides. -/
theorem axisFlip_smul_radialPoint (R : {R : ℝ // 0 < R}) (s : ℝ) :
    axisFlip • radialPoint R s = radialPoint ⟨(R : ℝ)⁻¹, inv_pos.2 R.2⟩ (-s) := by
  apply UpperHalfPlane.ext
  rw [axisFlip_smul_coe, div_eq_iff (radialPoint R s).ne_zero]
  have hR := R.2.ne'
  have hc := (Real.cosh_pos s).ne'
  have h := Real.cosh_sq_sub_sinh_sq s
  refine Complex.ext ?_ ?_ <;> simp [radialPoint, Real.sinh_neg] <;> field_simp
  · linarith
  · ring

/-- Coordinates of a moved point of the axis. -/
theorem smul_radialPoint_zero_re_im (g : SL(2, ℝ)) (R : {R : ℝ // 0 < R}) :
    (g • radialPoint R 0).re = (g 0 1 * g 1 1 + g 0 0 * g 1 0 * (R : ℝ) ^ 2) /
        (g 1 1 ^ 2 + g 1 0 ^ 2 * (R : ℝ) ^ 2) ∧
      (g • radialPoint R 0).im = R / (g 1 1 ^ 2 + g 1 0 ^ 2 * (R : ℝ) ^ 2) := by
  have hd := sl2_det g
  constructor
  · rw [← coe_re, sl2_smul_coe, Complex.div_re, ← add_div]
    simp [radialPoint, Complex.normSq_apply]
    congr 1 <;> ring
  · rw [sl2_smul_im]
    simp [radialPoint]
    congr 1
    ring

/-- The denominator in these coordinates is positive. -/
theorem denom_radialPoint_pos (g : SL(2, ℝ)) (R : {R : ℝ // 0 < R}) :
    0 < g 1 1 ^ 2 + g 1 0 ^ 2 * (R : ℝ) ^ 2 := by
  have h := (g • radialPoint R 0).im_pos
  rw [(smul_radialPoint_zero_re_im g R).2] at h
  exact (div_pos_iff_of_pos_left R.2).1 h

/-- **A map that keeps two points of the axis on it** is a dilation or a half turn after one. -/
theorem exists_dil_of_axis {g : SL(2, ℝ)} {R R' : {R : ℝ // 0 < R}} (hne : R ≠ R')
    (h : (g • radialPoint R 0).re = 0) (h' : (g • radialPoint R' 0).re = 0) :
    ∃ t : ℝ, (∀ z : ℍ, g • z = dil t • z) ∨ ∀ z : ℍ, g • z = axisFlip • dil t • z := by
  rw [(smul_radialPoint_zero_re_im g _).1, div_eq_zero_iff,
    or_iff_left (denom_radialPoint_pos g _).ne'] at h h'
  have hsq : (R : ℝ) ^ 2 - (R' : ℝ) ^ 2 ≠ 0 := fun e => hne <| Subtype.ext <|
    (pow_left_inj₀ R.2.le R'.2.le two_ne_zero).1 (by linarith)
  have hac : g 0 0 * g 1 0 = 0 :=
    mul_right_cancel₀ hsq (by rw [zero_mul]; linear_combination h - h')
  have hbd : g 0 1 * g 1 1 = 0 := by linear_combination h - (R : ℝ) ^ 2 * hac
  have hd := sl2_det g
  rcases mul_eq_zero.1 hac with ha | hc
  · have hd0 : g 1 1 = 0 := (mul_eq_zero.1 hbd).resolve_left fun hb => by simp [ha, hb] at hd
    have hc : g 1 0 ≠ 0 := fun hc => by simp [ha, hc] at hd
    refine ⟨Real.log (g 1 0 ^ 2) / 2, Or.inr fun z => UpperHalfPlane.ext ?_⟩
    rw [axisFlip_smul_coe, dil_smul_coe, sl2_smul_coe, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (by positivity), ha, hd0]
    have hb : g 0 1 = -1 / g 1 0 := by
      rw [eq_div_iff hc]
      rw [ha, zero_mul, zero_sub] at hd
      linarith
    rw [hb]
    push_cast
    field_simp [z.ne_zero, Complex.ofReal_ne_zero.2 hc]
    ring
  · have hb : g 0 1 = 0 := (mul_eq_zero.1 hbd).resolve_right fun hd0 => by simp [hc, hd0] at hd
    have ha : g 0 0 ≠ 0 := fun ha => by simp [ha, hc] at hd
    refine ⟨Real.log (g 0 0 ^ 2) / 2, Or.inl fun z => UpperHalfPlane.ext ?_⟩
    rw [dil_smul_coe, sl2_smul_coe, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity),
      hc, hb]
    have hd' : g 1 1 = 1 / g 0 0 := by
      rw [eq_div_iff ha]
      rw [hb, zero_mul, sub_zero] at hd
      linarith
    rw [hd']
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 ha]
    ring

/-- A map that intertwines two dilations in the same direction is a dilation. -/
theorem exists_dil_of_intertwine {g : SL(2, ℝ)} {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (h : ∀ R : {R : ℝ // 0 < R}, g • dil (L' / 2) • radialPoint R 0 =
      dil (L / 2) • g • radialPoint R 0) :
    L' = L ∧ ∃ t : ℝ, ∀ z : ℍ, g • z = dil t • z := by
  have e1 : ∀ R : {R : ℝ // 0 < R},
      Real.exp L' * (g 1 1 ^ 2 + g 1 0 ^ 2 * (R : ℝ) ^ 2) =
        Real.exp L * (g 1 1 ^ 2 + g 1 0 ^ 2 * (Real.exp L' * R) ^ 2) ∧
      (g 0 1 * g 1 1 + g 0 0 * g 1 0 * (Real.exp L' * R) ^ 2) *
          (g 1 1 ^ 2 + g 1 0 ^ 2 * (R : ℝ) ^ 2) =
        Real.exp L * (g 0 1 * g 1 1 + g 0 0 * g 1 0 * (R : ℝ) ^ 2) *
          (g 1 1 ^ 2 + g 1 0 ^ 2 * (Real.exp L' * R) ^ 2) := by
    intro R
    have e := h R
    have hre := congrArg UpperHalfPlane.re e
    have him := congrArg UpperHalfPlane.im e
    rw [dil_smul_radialPoint] at hre him
    simp only [dil_smul_re, dil_smul_im, (smul_radialPoint_zero_re_im g _).1,
      (smul_radialPoint_zero_re_im g _).2, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hre him
    have hA := (denom_radialPoint_pos g R).ne'
    have hB := (denom_radialPoint_pos g
      ⟨Real.exp L' * R, mul_pos (Real.exp_pos _) R.2⟩).ne'
    simp only at hB
    rw [← mul_div_assoc, div_eq_div_iff hB hA] at hre him
    refine ⟨mul_left_cancel₀ R.2.ne' ?_, hre⟩
    linear_combination him
  have h1 := (e1 ⟨1, one_pos⟩).1
  have h2 := (e1 ⟨2, two_pos⟩).1
  simp only at h1 h2
  have hc : g 1 0 = 0 := by
    by_contra hc
    have e : Real.exp L' * (g 1 0 ^ 2 * 3) = Real.exp L' * (g 1 0 ^ 2 * 3) *
        (Real.exp L * Real.exp L') := by linear_combination h2 - h1
    have h3 : 1 < Real.exp L * Real.exp L' :=
      one_lt_mul (Real.one_le_exp hL.le) (Real.one_lt_exp_iff.2 hL')
    have : Real.exp L * Real.exp L' = 1 :=
      mul_left_cancel₀ (by positivity : Real.exp L' * (g 1 0 ^ 2 * 3) ≠ 0) (by rw [mul_one]; exact e.symm)
    linarith
  have hd := sl2_det g
  rw [hc, mul_zero, sub_zero] at hd
  have hd0 : g 1 1 ≠ 0 := right_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  simp only [hc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    mul_eq_mul_right_iff, pow_eq_zero_iff, hd0, or_false, Real.exp_eq_exp] at h1
  have h3 := (e1 ⟨1, one_pos⟩).2
  simp only [hc, mul_zero, zero_mul, add_zero, mul_one, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h3
  have hb : g 0 1 * g 1 1 = 0 := by
    by_contra hb
    have : Real.exp L = 1 := mul_right_cancel₀ (mul_ne_zero hb (pow_ne_zero 2 hd0))
      (by linear_combination -h3)
    exact hL.ne' ((Real.exp_eq_one_iff L).1 this)
  obtain ⟨t, ht | ht⟩ := exists_dil_of_axis (g := g) (R := ⟨1, one_pos⟩) (R' := ⟨2, two_pos⟩)
    (by simp [Subtype.ext_iff]) (by simp [(smul_radialPoint_zero_re_im g _).1, hc, hb])
    (by simp [(smul_radialPoint_zero_re_im g _).1, hc, hb])
  · exact ⟨h1, t, ht⟩
  · exfalso
    have := (smul_radialPoint_zero_re_im g ⟨1, one_pos⟩).2
    have e2 := (smul_radialPoint_zero_re_im g ⟨2, two_pos⟩).2
    rw [ht, dil_smul_radialPoint, axisFlip_smul_radialPoint, radialPoint_im, neg_zero,
      Real.cosh_zero, div_one] at this e2
    simp only [hc, mul_one, one_div, mul_inv_rev] at this e2
    have := Real.exp_pos (2 * t)
    field_simp at *
    linarith

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S} {Δ : Subgroup SL(2, ℝ)}

/-- A periodic map descends to the circle, with a parameter. -/
theorem exists_continuous_descend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × ℝ → Y} (hf : Continuous f) (hper : ∀ x s, f (x, s + 1) = f (x, s)) :
    ∃ K : C(X × Circle, Y), ∀ x (s : ℝ), K (x, Circle.exp (2 * Real.pi * s)) = f (x, s) := by
  have he : IsOpenQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) := by
    refine ⟨fun u => ?_, by fun_prop, Circle.isCoveringMap_exp.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
    exact ⟨θ / (2 * Real.pi), congrArg Circle.exp (by field_simp)⟩
  have hq := (IsOpenQuotientMap.id (X := X)).prodMap he
  have hwell : ∀ x (s s' : ℝ),
      Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * s') → f (x, s) = f (x, s') := by
    intro x s s' e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have hm' : s = s' + m := by
      have := Real.pi_pos
      nlinarith
    have hp : Function.Periodic (fun s => f (x, s)) 1 := hper x
    simpa [hm'] using hp.int_mul m s'
  obtain ⟨r, hr⟩ := he.surjective.hasRightInverse
  refine ⟨⟨fun y => f (y.1, r y.2), hq.isQuotientMap.continuous_iff.2 ?_⟩, fun x s => ?_⟩
  · exact hf.congr fun y => (hwell _ _ _ (hr _)).symm
  · exact hwell _ _ _ (hr _)

/-- **The closed geodesic.**  In coordinates `g` in which the element of a loop is the dilation by
`exp L`, the loop is homotopic to the one that runs along the axis at constant speed. -/
theorem IsUniformization.exists_geodesic_loop (hp : IsUniformization Δ p) [T2Space S]
    {c : C(Circle, S)} {l : C(ℝ, ℍ)} (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s)))
    {M : SL(2, ℝ)} (hM : M ∈ Δ) (h : M • l 0 = l 1) {g : SL(2, ℝ)} {L : ℝ}
    (hg : ∀ z : ℍ, M • g • z = g • dil (L / 2) • z) :
    ∃ γ : C(Circle, S), γ.Homotopic c ∧ ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) =
      p (g • radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0) := by
  have hturn : ∀ s, l (s + 1) = M • l s := hp.lift_add_one hl hM h
  let w : ℝ → ℍ := fun s => g⁻¹ • l s
  have hw : ∀ s, w (s + 1) = dil (L / 2) • w s := fun s => by
    simp only [w, hturn]
    rw [inv_smul_eq_iff, ← hg, smul_inv_smul]
  let W : I × ℝ → ℍ := fun x =>
    ⟨⟨(1 - x.1) * ((w x.2).re / (w x.2).im) *
        Real.exp ((1 - x.1) * Real.log (w x.2).im + x.1 * (L * x.2)),
      Real.exp ((1 - x.1) * Real.log (w x.2).im + x.1 * (L * x.2))⟩, Real.exp_pos _⟩
  have hwc : Continuous w := (continuous_const_smul g⁻¹).comp l.continuous
  have hWc : Continuous W := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have hexp : Continuous fun x : I × ℝ =>
        Real.exp ((1 - (x.1 : ℝ)) * Real.log (w x.2).im + x.1 * (L * x.2)) := by
      refine Real.continuous_exp.comp (Continuous.add ?_ (by fun_prop))
      exact (by fun_prop : Continuous fun x : I × ℝ => 1 - (x.1 : ℝ)).mul
        ((continuous_im.comp (hwc.comp continuous_snd)).log fun x => (w x.2).im_ne_zero)
    exact (Complex.continuous_ofReal.comp ((((by fun_prop : Continuous fun x : I × ℝ =>
      1 - (x.1 : ℝ)).mul ((continuous_re.comp (hwc.comp continuous_snd)).div
        (continuous_im.comp (hwc.comp continuous_snd)) fun x => (w x.2).im_ne_zero))).mul hexp)
      |>.add ((Complex.continuous_ofReal.comp hexp).mul
        (continuous_const (y := Complex.I)))).congr fun x =>
        Complex.ext (by simp [W, Complex.exp_re, Complex.exp_im])
          (by simp [W, Complex.exp_re, Complex.exp_im])
  have hWper : ∀ (t : I) s, W (t, s + 1) = dil (L / 2) • W (t, s) := fun t s => by
    have e : (1 - (t : ℝ)) * Real.log (w (s + 1)).im + t * (L * (s + 1)) =
        L + ((1 - (t : ℝ)) * Real.log (w s).im + t * (L * s)) := by
      rw [hw, dil_smul_im, Real.log_mul (Real.exp_pos _).ne' (w s).im_ne_zero, Real.log_exp]
      ring
    refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
    · rw [coe_re, coe_re, dil_smul_re]
      change (1 - (t : ℝ)) * ((w (s + 1)).re / (w (s + 1)).im) * _ = _
      rw [e, hw, dil_smul_re, dil_smul_im, mul_div_mul_left _ _ (Real.exp_pos _).ne',
        Real.exp_add, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      change _ = Real.exp L * ((1 - (t : ℝ)) * ((w s).re / (w s).im) * _)
      ring
    · rw [coe_im, coe_im, dil_smul_im]
      change Real.exp _ = _
      rw [e, Real.exp_add, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      rfl
  obtain ⟨K, hK⟩ := exists_continuous_descend (f := fun x => p (g • W x))
    (hp.2.1.continuous.comp ((continuous_const_smul g).comp hWc)) fun t s => by
      simp only [hWper, ← hg, hp.apply_smul hM]
  have h0 : ∀ u, K (0, u) = c u := fun u => by
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
    obtain ⟨s, rfl⟩ : ∃ s, 2 * Real.pi * s = θ := ⟨θ / (2 * Real.pi), by field_simp⟩
    rw [hK, ← hl]
    have e : W (0, s) = w s := by
      refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
      · simp [W, Real.exp_log (w s).im_pos, (w s).im_ne_zero]
      · simp [W, Real.exp_log (w s).im_pos]
    rw [e, smul_inv_smul]
  refine ⟨⟨fun u => K (1, u), by fun_prop⟩,
    ContinuousMap.Homotopic.symm ⟨⟨K, h0, fun _ => rfl⟩⟩, fun s => ?_⟩
  refine (hK 1 s).trans (congrArg (fun z => p (g • z)) ?_)
  exact UpperHalfPlane.ext (Complex.ext (by simp [W, radialPoint]) (by simp [W, radialPoint]))

/-- **The closed geodesic is unique.** -/
theorem IsUniformization.exists_eq_of_geodesic_loop (hp : IsUniformization Δ p) [T2Space S]
    {c γ : C(Circle, S)} (hγc : γ.Homotopic c) {l : C(ℝ, ℍ)}
    (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) {M : SL(2, ℝ)} (hM : M ∈ Δ)
    (h : M • l 0 = l 1) {g g' : SL(2, ℝ)} {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hg : ∀ z : ℍ, M • g • z = g • dil (L / 2) • z)
    (hγ : ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) =
      p (g' • radialPoint ⟨Real.exp (L' * s), Real.exp_pos _⟩ 0)) :
    L' = L ∧ ∃ δ ∈ Δ, ∃ t : ℝ, ∀ z : ℍ, g' • z = δ • g • dil t • z := by
  obtain ⟨K⟩ := hγc
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  let m : C(ℝ, ℍ) := ⟨fun s => g' • radialPoint ⟨Real.exp (L' * s), Real.exp_pos _⟩ 0, by
    refine (continuous_const_smul g').comp ?_
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact ((by fun_prop : Continuous fun s : ℝ => (Real.exp (L' * s) : ℂ)).mul
      (continuous_const (y := Complex.I))).congr fun s =>
        Complex.ext (by simp [radialPoint, Complex.exp_re, Complex.exp_im])
          (by simp [radialPoint, Complex.exp_re, Complex.exp_im])⟩
  have hm : ∀ s, p (m s) = γ (Circle.exp (2 * Real.pi * s)) := fun s => (hγ s).symm
  obtain ⟨N, hN, hNm⟩ := (hp.2.2.2 (m 0) (m 1)).1 (by
    rw [hm, hm, ← circle_exp_two_pi_add_one 0, zero_add])
  have hρc : Continuous fun x : I × ℝ => K (x.1, Circle.exp (2 * Real.pi * x.2)) := by fun_prop
  have hρ0 : ∀ s, (⟨_, hρc⟩ : C(I × ℝ, S)) (0, s) = p (m s) := fun s =>
    (K.apply_zero _).trans (hm s).symm
  set H := cov.liftHomotopy ⟨_, hρc⟩ m hρ0
  have hH : ∀ t s, p (H (t, s)) = K (t, Circle.exp (2 * Real.pi * s)) :=
    fun t s => congrFun (cov.liftHomotopy_lifts _ _ hρ0) (t, s)
  have hH0 : ∀ s, H (0, s) = m s := fun s => cov.liftHomotopy_zero _ _ hρ0 s
  have hturn : (fun x : I × ℝ => H (x.1, x.2 + 1)) = fun x => N • H x := by
    refine cov.eq_of_comp_eq (by fun_prop) ((continuous_const_smul N).comp H.continuous)
      (funext fun x => ?_) (0, 0) (by simp [hH0, hNm])
    simp only [Function.comp_apply]
    rw [hp.apply_smul hN, hH, circle_exp_two_pi_add_one, ← hH]
  obtain ⟨δ, hδ, hδl⟩ := (hp.2.2.2 (l 0) (H (1, 0))).1
    (by rw [hH, hl]; exact (K.apply_one _).symm)
  have hend : (fun s => H (1, s)) = fun s => δ • l s :=
    cov.eq_of_comp_eq (by fun_prop) ((continuous_const_smul δ).comp l.continuous)
      (funext fun s => by
        simp only [Function.comp_apply]
        rw [hp.apply_smul hδ, hH, hl]
        exact K.apply_one _) 0 hδl.symm
  have hlM := hp.lift_add_one hl hM h
  have e1 : N • δ • l 0 = δ • M • l 0 := by
    have h1 := congrFun hturn (1, 0)
    simp only [zero_add] at h1
    rw [show H (1, 1) = δ • l 1 from congrFun hend 1,
      show H (1, 0) = δ • l 0 from congrFun hend 0] at h1
    rw [h, ← h1]
  have hact : ∀ z : ℍ, N • z = δ • M • δ⁻¹ • z := fun z => by
    rw [hp.smul_eq_smul hN (Δ.mul_mem (Δ.mul_mem hδ hM) (Δ.inv_mem hδ))
      (z := δ • l 0) (by rw [e1, mul_smul, mul_smul, inv_smul_smul]) z, mul_smul, mul_smul]
  have hmN : ∀ R : {R : ℝ // 0 < R},
      g' • dil (L' / 2) • radialPoint R 0 = N • g' • radialPoint R 0 := fun R => by
    have h1 := congrFun hturn (0, Real.log R / L')
    simp only [hH0] at h1
    convert h1 using 1
    · simp only [m, ContinuousMap.coe_mk, dil_smul_radialPoint]
      congr 3
      rw [mul_div_cancel₀ _ two_ne_zero, mul_add, mul_div_cancel₀ _ hL'.ne', mul_one, add_comm,
        Real.exp_add, Real.exp_log R.2]
    · simp only [m, ContinuousMap.coe_mk, mul_div_cancel₀ _ hL'.ne', Real.exp_log R.2,
        Subtype.coe_eta]
  obtain ⟨hLL, t, ht⟩ := exists_dil_of_intertwine (g := (δ * g)⁻¹ * g') hL hL' fun R => by
    rw [mul_smul, mul_smul, hmN, hact, inv_smul_eq_iff, mul_smul]
    have := hg ((δ * g)⁻¹ • g' • radialPoint R 0)
    rw [← this]
    simp [mul_smul]
  refine ⟨hLL, δ, hδ, t, fun z => ?_⟩
  rw [← ht, ← mul_smul δ g, ← mul_smul, mul_inv_cancel_left]

/-- **The lines in a closed geodesic.**  A line whose image lies in the image of the axis of `g`
is a translate of it, run in one of the two directions. -/
theorem IsUniformization.exists_eq_of_line_subset (hp : IsUniformization Δ p) {g a : SL(2, ℝ)}
    (ha : ∀ r, ∃ r', p (a • radialPoint r 0) = p (g • radialPoint r' 0)) :
    ∃ δ ∈ Δ, ∃ t : ℝ, (∀ z : ℍ, a • z = δ • g • dil t • z) ∨
      ∀ z : ℍ, a • z = δ • g • axisFlip • dil t • z := by
  have := hp.countable
  let A : Δ → Set {R : ℝ // 0 < R} := fun δ =>
    {r | ∃ r', a • radialPoint r 0 = (δ : SL(2, ℝ)) • g • radialPoint r' 0}
  obtain ⟨δ, r₁, h₁, r₂, h₂, hne⟩ : ∃ δ, (A δ).Nontrivial := by
    by_contra hcon
    push Not at hcon
    have hc : (⋃ δ, A δ).Countable :=
      countable_iUnion fun δ => (hcon δ).countable
    have huniv : (⋃ δ, A δ) = univ := eq_univ_of_forall fun r => by
      obtain ⟨r', hr'⟩ := ha r
      obtain ⟨δ, hδ, e⟩ := (hp.2.2.2 _ _).1 hr'.symm
      exact mem_iUnion.2 ⟨⟨δ, hδ⟩, r', e.symm⟩
    rw [huniv] at hc
    have : Countable {R : ℝ // 0 < R} := countable_univ_iff.1 hc
    exact Cardinal.not_countable_real (countable_univ_iff.2 (Function.Injective.countable
      (f := fun x : ℝ => (⟨Real.exp x, Real.exp_pos x⟩ : {R : ℝ // 0 < R}))
      fun x y e => Real.exp_injective (congrArg Subtype.val e)))
  obtain ⟨s₁, e₁⟩ := h₁
  obtain ⟨s₂, e₂⟩ := h₂
  obtain ⟨t, ht⟩ := exists_dil_of_axis (g := ((δ : SL(2, ℝ)) * g)⁻¹ * a) hne
    (by rw [mul_smul, e₁, ← mul_smul (δ : SL(2, ℝ)), inv_smul_smul]; simp [radialPoint])
    (by rw [mul_smul, e₂, ← mul_smul (δ : SL(2, ℝ)), inv_smul_smul]; simp [radialPoint])
  refine ⟨δ, δ.2, t, ht.imp (fun ht z => ?_) fun ht z => ?_⟩ <;>
    rw [← ht, ← mul_smul (δ : SL(2, ℝ)) g, ← mul_smul, mul_inv_cancel_left]

end Teichmuller
