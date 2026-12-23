/-
The one-forms of guides tend to those of their limits.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExpLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLength

/-!
# Limits of guides

If a moving curve tends exponentially to a curve that stands still, then so does the one-form that
turns the lines.

## Main results

* `SeibergWitten.HeegaardPlug.Guide.derivBoundOn_cutForm`: the one-form tends to that of the limit.
* `SeibergWitten.HeegaardPlug.Guide.form_eq_zero`: where the lines need not be turned, the one-form
  is zero.
-/

open Complex Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace Guide

/-- The curve of the guide is smooth, and the numbers which must not be zero are not zero. -/
structure IsRegular (E : Guide) (U : Set (ℂ × ℝ)) (D : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ E.curve (univ ×ˢ Ioo 0 D)
  mem (x : ℝ × ℝ) (hx : x.2 ∈ Ioo 0 D) : (E.curve x, x.2) ∈ U
  vector_pos (x : ℝ × ℝ) (hx : x.2 ∈ Ioo 0 D) : 0 < (E.vector x).2
  pairing_ne_zero (x : ℝ × ℝ) (hx : x.2 ∈ Ioo 0 D) :
    E.pairing x ((fderiv ℝ E.curve x (0, 1)).im * I, 1) ≠ 0

variable {E E₀ : Guide} {U : Set (ℂ × ℝ)} {D κ ε : ℝ} {J : Set ℝ}

/-- The vector tends to that of the limit. -/
theorem IsRegular.hasExpLimit_vector (h : E.IsRegular U D) (h₀ : E₀.IsRegular U D)
    (ht : E₀.turn = E.turn) (hs : E₀.sign = E.sign) (hU : IsOpen U) (hν : ContDiffOn ℝ ∞ E.turn U)
    (hν0 : ∀ p ∈ U, 0 < (E.turn p).im) (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (hJ : IsCompact J)
    (hJD : J ⊆ Ioo 0 D) (hc : HasExpLimit κ ε (Ioo 0 D) J E.curve E₀.curve) :
    HasExpLimit κ ε (Ioo 0 D) J E.vector E₀.vector := by
  obtain ⟨ξ₀, ν₀, σ₀, w₀⟩ := E₀
  obtain rfl : ν₀ = E.turn := ht
  obtain rfl : σ₀ = E.sign := hs
  let ν (q : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ)) : ℂ := E.turn (q.2.1, q.1)
  let v (q : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ)) : ℂ × ℝ :=
    (q.2.2 (0, 1) + E.sign * quarterTurn (ν q) (q.2.2 (1, 0)),
      1 - E.sign * (conj (q.2.2 (1, 0)) * q.2.2 (0, 1)).im)
  let W : Set (ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ)) := {q | (q.2.1, q.1) ∈ U}
  have hW : IsOpen W := hU.preimage (by fun_prop)
  have h1 (q) (hq : q ∈ W) : ContDiffAt ℝ ∞ ν q :=
    (hν.contDiffAt (hU.mem_nhds hq)).comp q (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have h2 (q) (hq : q ∈ W) : ContDiffAt ℝ ∞ v q := by
    have h3 (y : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) => q.2.2 y) q :=
      contDiffAt_snd.snd.clm_apply contDiffAt_const
    refine ((h3 _).add (contDiffAt_const.mul ((contDiffAt_quarterTurn (hν0 _ hq).ne' _).comp q
      ((h1 q hq).prodMk (h3 _))))).prodMk (contDiffAt_const.sub (contDiffAt_const.mul
        (imCLM.contDiff.contDiffAt.comp q ((conjCLE.contDiff.contDiffAt.comp q (h3 _)).mul
          (h3 _)))))
  have h3 (q) (hq : q ∈ W) : ContDiffAt ℝ ∞ (fun q => turnSq (ν q) (v q)) q :=
    .comp (g := fun p : ℂ × ℂ × ℝ => turnSq p.1 p.2) q (contDiffAt_turnSq (hν0 _ hq).ne' _)
      ((h1 q hq).prodMk (h2 q hq))
  have hV : IsOpen (W ∩ (fun q => turnSq (ν q) (v q)) ⁻¹' Ioi 0) :=
    ContinuousOn.isOpen_inter_preimage (fun q hq => (h3 q hq).continuousAt.continuousWithinAt) hW
      isOpen_Ioi
  have h4 {a : ℝ} {b : ℂ × ℝ} (h : 0 < ((√a)⁻¹ • b).2) : 0 < a := by
    by_contra h5
    simp [Real.sqrt_eq_zero_of_nonpos (not_lt.1 h5)] at h
  have key := (hc.prodMk isOpen_Ioo hJD (hc.fderiv isOpen_Ioo hJD)).comp isOpen_Ioo hJD hκ hε hJ hV
    (Φ := fun q => (√(turnSq (ν q) (v q)))⁻¹ • v q) (fun q hq => ContDiffAt.contDiffWithinAt
      ((((h3 q hq.1).sqrt (ne_of_gt hq.2)).inv (Real.sqrt_pos.2 hq.2).ne').smul (h2 q hq.1)))
    (fun x hx => ⟨h.mem x hx, h4 (h.vector_pos x hx)⟩)
    fun x hx => ⟨h₀.mem x hx, h4 (h₀.vector_pos x hx)⟩
  exact key

/-- The change of the second component tends to that of the limit. -/
theorem hasExpLimit_change (hJD : J ⊆ Ioo 0 D)
    (hv : HasExpLimit κ ε (Ioo 0 D) J E.vector E₀.vector) :
    HasExpLimit κ ε (Ioo 0 D) J E.change E₀.change :=
  ((hv.clm isOpen_Ioo hJD (.snd ℝ ℂ ℝ)).fderiv isOpen_Ioo hJD).clm isOpen_Ioo hJD
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ))

/-- The tilt tends to that of the limit. -/
theorem IsRegular.hasExpLimit_tilt (h : E.IsRegular U D) (h₀ : E₀.IsRegular U D)
    (ht : E₀.turn = E.turn) (hU : IsOpen U) (hν : ContDiffOn ℝ ∞ E.turn U)
    (hν0 : ∀ p ∈ U, 0 < (E.turn p).im) (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (hJ : IsCompact J)
    (hJD : J ⊆ Ioo 0 D) (hc : HasExpLimit κ ε (Ioo 0 D) J E.curve E₀.curve)
    (hv : HasExpLimit κ ε (Ioo 0 D) J E.vector E₀.vector) :
    HasExpLimit κ ε (Ioo 0 D) J E.tilt E₀.tilt := by
  obtain ⟨ξ₀, ν₀, σ₀, w₀⟩ := E₀
  obtain rfl : ν₀ = E.turn := ht
  let B := ℝ × (ℂ × (ℝ × ℝ →L[ℝ] ℂ)) × (ℂ × ℝ) × ℝ
  let W : Set B := {q | (q.2.1.1, q.1) ∈ U}
  have hW : IsOpen W := hU.preimage (by fun_prop)
  let p (a : B → ℂ × ℝ) (q : B) : ℝ := fderiv ℝ (turnSq (E.turn (q.2.1.1, q.1))) q.2.2.1 (a q) / 2
  let r (a : ℂ) (q : B) : ℝ :=
    fderiv ℝ (fun z => turnSq (E.turn (z, q.1)) q.2.2.1) q.2.1.1 a / 2
  have hT {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X → ℂ} {t : X → ℝ}
      {v : X → ℂ × ℝ} {x : X} (hz : ContDiffAt ℝ ∞ z x) (ht : ContDiffAt ℝ ∞ t x)
      (hv : ContDiffAt ℝ ∞ v x) (hx : (z x, t x) ∈ U) :
      ContDiffAt ℝ ∞ (fun x => turnSq (E.turn (z x, t x)) (v x)) x :=
    .comp (g := fun p : ℂ × ℂ × ℝ => turnSq p.1 p.2) x (contDiffAt_turnSq (hν0 _ hx).ne' _)
      (((hν.contDiffAt (hU.mem_nhds hx)).comp x (hz.prodMk ht)).prodMk hv)
  have hp (a : B → ℂ × ℝ) (q : B) (hq : q ∈ W) (ha : ContDiffAt ℝ ∞ a q) :
      ContDiffAt ℝ ∞ (p a) q :=
    ((ContDiffAt.fderiv (f := fun (q : B) v => turnSq (E.turn (q.2.1.1, q.1)) v)
      (hT contDiffAt_fst.snd.fst.fst contDiffAt_fst.fst contDiffAt_snd hq) contDiffAt_snd.snd.fst
      (by simp)).clm_apply ha).div_const 2
  have hr (a : ℂ) (q : B) (hq : q ∈ W) : ContDiffAt ℝ ∞ (r a) q :=
    ((ContDiffAt.fderiv (f := fun (q : B) z => turnSq (E.turn (z, q.1)) q.2.2.1)
      (g := fun q => q.2.1.1) (hT contDiffAt_snd contDiffAt_fst.fst contDiffAt_fst.snd.snd.fst hq)
      contDiffAt_snd.fst.fst (by simp)).clm_apply contDiffAt_const).div_const 2
  have hb (q : B) : ContDiffAt ℝ ∞ (fun q : B => q.2.1.2 (0, 1)) q :=
    contDiffAt_snd.fst.snd.clm_apply contDiffAt_const
  let a (q : B) : ℂ × ℝ := ((q.2.1.2 (0, 1)).im * I, 1)
  have ha (q : B) : ContDiffAt ℝ ∞ a q :=
    ((ofRealCLM.contDiff.contDiffAt.comp q (imCLM.contDiff.contDiffAt.comp q (hb q))).mul
      contDiffAt_const).prodMk contDiffAt_const
  have hV : IsOpen (W ∩ p a ⁻¹' {0}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage (fun q hq =>
      (hp a q hq (ha q)).continuousAt.continuousWithinAt) hW isOpen_compl_singleton
  have key := ((hc.prodMk isOpen_Ioo hJD (hc.fderiv isOpen_Ioo hJD)).prodMk isOpen_Ioo hJD
    (hv.prodMk isOpen_Ioo hJD (hasExpLimit_change hJD hv))).comp isOpen_Ioo hJD hκ hε hJ hV
    (Φ := fun q => (⟨-r 1 q / p a q, (p (fun _ => (I, 0)) q *
      (q.2.2.2 - -r 1 q / p a q * (q.2.1.2 (0, 1)).re) - r I q) / p a q⟩ : ℂ)) ?_
    (fun x hx => ⟨h.mem x hx, h.pairing_ne_zero x hx⟩)
    fun x hx => ⟨h₀.mem x hx, h₀.pairing_ne_zero x hx⟩
  · exact key
  · intro q hq
    have h1 := ((hr 1 q hq.1).neg.div (hp a q hq.1 (ha q)) hq.2)
    have h2 := ((((hp (fun _ => (I, 0)) q hq.1 contDiffAt_const).mul (contDiffAt_snd.snd.snd.sub
      (h1.mul (reCLM.contDiff.contDiffAt.comp q (hb q))))).sub (hr I q hq.1)).div
        (hp a q hq.1 (ha q)) hq.2)
    exact (equivRealProdCLM.symm.contDiff.contDiffAt.comp q (h1.prodMk h2)).contDiffWithinAt

/-- The one-form in dependence on the point, the curve, the vector, its change and the tilt. -/
private def formAt (w : ℝ) (ρ : ℝ → ℝ) (q : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ) : ℝ × ℝ :=
  let ξ := q.2.2.1
  let v := q.2.2.2.1
  let a := q.2.2.2.2.2
  let r := (q.1 - ξ).im
  let W := w / (2 * π) * Real.sin (2 * π * (q.1 - ξ).re / w)
  Real.smoothTransition (2 - (q.1.im / ρ q.2.1) ^ 2) •
    ((1 - v.2) * q.1.im - a.re * W * r - a.im * r ^ 2 / 2,
      v.1.re * q.1.im - (v.1.im + q.2.2.2.2.1 * ξ.im) * W)

private theorem cutForm_eq_formAt (ρ : ℝ → ℝ) (x : ℝ × ℂ × ℝ) :
    E.cutForm ρ x = formAt E.period ρ (x.2.1, x.2.2, E.curve (x.1, x.2.2), E.vector (x.1, x.2.2),
      E.change (x.1, x.2.2), E.tilt (x.1, x.2.2)) := rfl

private theorem contDiff_formAt (w : ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, ρ t ≠ 0) :
    ContDiff ℝ ∞ (formAt w ρ) := by
  have hr {b : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ → ℂ} (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ (fun x => (b x).re) := reCLM.contDiff.comp hb
  have hi {b : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ → ℂ} (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ (fun x => (b x).im) := imCLM.contDiff.comp hb
  have hξ : ContDiff ℝ ∞ fun q : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ => q.2.2.1 := by fun_prop
  have hv : ContDiff ℝ ∞ fun q : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ => q.2.2.2.1 := by fun_prop
  have hc : ContDiff ℝ ∞ fun q : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ => q.2.2.2.2.1 := by fun_prop
  have ha : ContDiff ℝ ∞ fun q : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ => q.2.2.2.2.2 := by fun_prop
  have hz : ContDiff ℝ ∞ fun q : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ => q.1 := contDiff_fst
  have hW : ContDiff ℝ ∞ fun q : ℂ × ℝ × ℂ × (ℂ × ℝ) × ℝ × ℂ =>
      w / (2 * π) * Real.sin (2 * π * (q.1 - q.2.2.1).re / w) :=
    contDiff_const.mul ((contDiff_const.mul (hr (hz.sub hξ))).div_const w).sin
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (((hi hz).div (hρ.comp contDiff_snd.fst) fun _ => hρ0 _).pow 2))).smul
      (((((contDiff_const.sub hv.snd).mul (hi hz)).sub (((hr ha).mul hW).mul
        (hi (hz.sub hξ)))).sub (((hi ha).mul ((hi (hz.sub hξ)).pow 2)).div_const 2)).prodMk
          (((hr hv.fst).mul (hi hz)).sub (((hi hv.fst).add (hc.mul (hi hξ))).mul hW)))

/-- **The one-form tends to that of the limit.** -/
theorem derivBoundOn_cutForm {w : ℝ} (hw : 0 < w) (hE : E.period = w) (hE₀ : E₀.period = w)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, ρ t ≠ 0) (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1)
    (hJ : IsCompact J) (hJc : Convex ℝ J) (hJD : J ⊆ Ioo 0 D)
    (hc : HasExpLimit κ ε (Ioo 0 D) J E.curve E₀.curve)
    (hv : HasExpLimit κ ε (Ioo 0 D) J E.vector E₀.vector)
    (ht : HasExpLimit κ ε (Ioo 0 D) J E.tilt E₀.tilt) (Y : ℝ) (N : ℕ) :
    DerivBoundOn N (fun x : ℝ × ℂ × ℝ => Real.exp (-(κ * (ε * x.1))))
      (E.cutForm ρ - E₀.cutForm ρ) {x | 0 ≤ ε * x.1 ∧ |x.2.1.im| ≤ Y ∧ x.2.2 ∈ J} := by
  have key := (hc.prodMk isOpen_Ioo hJD (hv.prodMk isOpen_Ioo hJD ((hasExpLimit_change hJD
    hv).prodMk isOpen_Ioo hJD ht))).derivBoundOn_comp isOpen_Ioo hJD hκ hε hJ hJc hw
      (contDiff_formAt w hρ hρ0).contDiffOn ?_ Y N
  · subst hE
    convert key using 1
    funext x
    rw [Pi.sub_apply, cutForm_eq_formAt, cutForm_eq_formAt, hE₀]
  · intro n z a
    have h1 : 2 * π * (z + (n * w : ℝ) - a.2.1).re / w =
        2 * π * (z - a.2.1).re / w + n * (2 * π) := by
      simp only [sub_re, add_re, ofReal_re]
      field_simp
      ring
    have h2 : (z + (n * w : ℝ) - a.2.1).im = (z - a.2.1).im := by simp
    simp only [formAt, h1, h2, Real.sin_add_int_mul_two_pi, add_im, ofReal_im, add_zero]

/-- Where the curve is the flow line of its velocity, the lines need not be turned. -/
theorem vector_eq {x : ℝ × ℝ} (hσ : E.sign ^ 2 = 1) (hν : 0 < (E.turn (E.curve x, x.2)).im)
    (h : fderiv ℝ E.curve x (0, 1) =
      -E.sign * quarterTurn (E.turn (E.curve x, x.2)) (fderiv ℝ E.curve x (1, 0))) :
    E.vector x = (0, 1) := by
  set ν := E.turn (E.curve x, x.2) with hνd
  set a := fderiv ℝ E.curve x (1, 0) with had
  have h1 : 0 ≤ (conj a * quarterTurn ν a).im := by
    have h2 : (conj a * quarterTurn ν a).im =
        ((ν.im * a.re - ν.re * a.im) ^ 2 + a.im ^ 2) / ν.im := by
      simp [quarterTurn]
      field_simp
      ring
    rw [h2]
    positivity
  have h3 : 1 - E.sign * (conj a * (-E.sign * quarterTurn ν a)).im =
      1 + (conj a * quarterTurn ν a).im := by
    rw [mul_left_comm, ← ofReal_neg, im_ofReal_mul]
    linear_combination (conj a * quarterTurn ν a).im * hσ
  have h4 : -E.sign * quarterTurn ν a + E.sign * quarterTurn ν a = 0 := by ring
  have h5 : turnSq ν (0, 1 + (conj a * quarterTurn ν a).im) =
      (1 + (conj a * quarterTurn ν a).im) ^ 2 := by simp [turnSq]
  simp only [vector, ← hνd, ← had, h, h3, h4, h5]
  rw [Real.sqrt_sq (by positivity), Prod.smul_mk, smul_zero, smul_eq_mul, inv_mul_cancel₀
    (by positivity)]

/-- Where the lines need not be turned, the one-form is zero. -/
theorem form_eq_zero {x : ℝ × ℂ × ℝ} (h : E.vector =ᶠ[𝓝 (x.1, x.2.2)] fun _ => (0, 1)) :
    E.form x = 0 := by
  have h1 : E.vector (x.1, x.2.2) = (0, 1) := h.self_of_nhds
  have h2 : E.change (x.1, x.2.2) = 0 := by
    have h3 : (fun y => (E.vector y).2) =ᶠ[𝓝 (x.1, x.2.2)] fun _ => 1 := h.fun_comp Prod.snd
    simp [change, h3.fderiv_eq]
  have h3 (a : ℂ) : E.slope (x.1, x.2.2) a = 0 := by
    simp [slope, h1, turnSq, quarterTurn]
  have h4 : E.tilt (x.1, x.2.2) = 0 := by
    simp [tilt, h3, h2]
    rfl
  simp [form, h1, h2, h4]

end Guide

end SeibergWitten.HeegaardPlug
