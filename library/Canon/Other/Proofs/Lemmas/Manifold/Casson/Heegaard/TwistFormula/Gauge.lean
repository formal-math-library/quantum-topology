import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Squeeze
import Mathlib.Algebra.Group.Commutator
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The gauge of a pair of non-commuting members of `SU(2)`

A pair `(a, b)` is in gauge when the imaginary part of `a` is a positive multiple of `i` and that
of `b` lies in the plane of `i` and `j` on the positive side of `i`. The three coordinates which
then vanish are read as a member of `SU(2)`, the gauge of the pair. A pair which does not commute
has exactly one conjugate in gauge, and a pair in gauge is determined by its commutator.

## Main definitions

* `Canon.CassonHeegaard.gauge`
* `Canon.CassonHeegaard.InGauge`

## Main results

* `Canon.CassonHeegaard.exists_conj_inGauge`, `Canon.CassonHeegaard.InGauge.eq_of_halfTrace`
* `Canon.CassonHeegaard.InGauge.eq_of_commutator`
* `Canon.CassonHeegaard.hasTangent_gauge`
-/

noncomputable section

open Matrix Complex
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

open CharacterVariety (suTwo_apply toCoords)

/-- The first row of a member of `SU(2)`. -/
def firstRow (A : SUTwoGroup) : ℂ × ℂ :=
  ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)

theorem firstRow_injective : Function.Injective firstRow := fun A B h => by
  obtain ⟨a11, a10⟩ := suTwo_apply A
  obtain ⟨b11, b10⟩ := suTwo_apply B
  obtain ⟨h0, h1⟩ := Prod.mk.inj h
  refine Subtype.ext (Matrix.ext fun r c => ?_)
  fin_cases r <;> fin_cases c <;> simp [h0, h1, a11, a10, b11, b10]

theorem firstRow_mul (A B : SUTwoGroup) :
    firstRow (A * B) = ((firstRow A).1 * (firstRow B).1 - (firstRow A).2 * star (firstRow B).2,
      (firstRow A).1 * (firstRow B).2 + (firstRow A).2 * star (firstRow B).1) := by
  obtain ⟨b11, b10⟩ := suTwo_apply B
  simp [firstRow, Matrix.mul_apply, Fin.sum_univ_two, b11, b10, sub_eq_add_neg]

theorem firstRow_inv (A : SUTwoGroup) :
    firstRow A⁻¹ = (star (firstRow A).1, -(firstRow A).2) := by
  obtain ⟨a11, a10⟩ := suTwo_apply A
  simp [firstRow, coe_inv, Matrix.star_apply, a10]

theorem normSq_firstRow (A : SUTwoGroup) :
    normSq (firstRow A).1 + normSq (firstRow A).2 = 1 := by
  have h := congrArg Complex.re (mul_star_add_mul_star A)
  simpa [firstRow, Complex.normSq_apply] using h

theorem halfTrace_eq (A : SUTwoGroup) : halfTrace A = (firstRow A).1.re := rfl

/-- The coordinates which vanish on a pair in gauge. -/
def gaugeVector (a b : SUTwoGroup) : Fin 3 → ℝ :=
  ![(firstRow a).2.re, (firstRow a).2.im, (firstRow b).2.im]

/-- The inverse of the length of `1 + v`. -/
def gaugeScale (v : Fin 3 → ℝ) : ℝ := (√(1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)))⁻¹

theorem gaugeScale_pos (v : Fin 3 → ℝ) : 0 < gaugeScale v := by
  unfold gaugeScale
  positivity

/-- The direction of `1 + v₀ i + v₁ j + v₂ k` for the vector `v` of a pair. -/
def gauge (a b : SUTwoGroup) : SUTwoGroup :=
  ofRow ((gaugeScale (gaugeVector a b) : ℂ) * ⟨1, gaugeVector a b 0⟩)
    ((gaugeScale (gaugeVector a b) : ℂ) * ⟨gaugeVector a b 1, gaugeVector a b 2⟩) (by
      generalize gaugeVector a b = v
      have h : gaugeScale v ^ 2 * (1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) = 1 := by
        rw [gaugeScale, inv_pow, Real.sq_sqrt (by positivity),
          inv_mul_cancel₀ (by positivity)]
      apply Complex.ext <;> simp <;> linarith)

theorem gauge_eq_one_iff (a b : SUTwoGroup) : gauge a b = 1 ↔ gaugeVector a b = 0 := by
  have hs := (gaugeScale_pos (gaugeVector a b)).ne'
  constructor
  · intro h
    have h0 := congrArg (fun A => (firstRow A).1.im) h
    have h1 := congrArg (fun A => (firstRow A).2.re) h
    have h2 := congrArg (fun A => (firstRow A).2.im) h
    simp [gauge, firstRow, ofRow, hs] at h0 h1 h2
    funext l
    fin_cases l <;> assumption
  · intro h
    refine firstRow_injective (Prod.ext ?_ ?_) <;> apply Complex.ext <;>
      simp [gauge, firstRow, ofRow, h, gaugeScale]

/-- The imaginary part of `a` is on the positive side of `i` and that of `b` of `j`. -/
def InGauge (a b : SUTwoGroup) : Prop :=
  gauge a b = 1 ∧ 0 < (firstRow a).1.im ∧ 0 < (firstRow b).2.re

variable {a b a' b' : SUTwoGroup}

/-- The rows of a pair in gauge. -/
theorem firstRow_of_gauge (h : gauge a b = 1) :
    (firstRow a).2 = 0 ∧ (firstRow b).2 = ((firstRow b).2.re : ℂ) := by
  rw [gauge_eq_one_iff] at h
  have h0 : (firstRow a).2.re = 0 := congrFun h 0
  have h1 : (firstRow a).2.im = 0 := congrFun h 1
  have h2 : (firstRow b).2.im = 0 := congrFun h 2
  exact ⟨Complex.ext h0 h1, Complex.ext rfl (by simpa using h2)⟩

/-- The commutator of a pair in gauge. -/
theorem firstRow_commutator (h : gauge a b = 1) :
    firstRow ⁅a, b⁆ = (1 + ((firstRow a).1 ^ 2 - 1) * ((firstRow b).2.re : ℂ) ^ 2,
      (firstRow b).1 * (firstRow b).2.re * ((firstRow a).1 ^ 2 - 1)) := by
  obtain ⟨ha, hb⟩ := firstRow_of_gauge h
  have hn : (starRingEnd ℂ) (firstRow b).1 * (firstRow b).1 +
      ((firstRow b).2.re : ℂ) * ((firstRow b).2.re : ℂ) = 1 := by
    have h' := mul_star_add_mul_star b
    change (firstRow b).1 * star (firstRow b).1 + (firstRow b).2 * star (firstRow b).2 = 1 at h'
    rw [hb, Complex.star_def, Complex.conj_ofReal] at h'
    linear_combination h'
  have hna : (starRingEnd ℂ) (firstRow a).1 * (firstRow a).1 = 1 := by
    have h' := mul_star_add_mul_star a
    change (firstRow a).1 * star (firstRow a).1 + (firstRow a).2 * star (firstRow a).2 = 1 at h'
    rw [ha, zero_mul, add_zero, Complex.star_def] at h'
    linear_combination h'
  simp only [commutatorElement_def, firstRow_mul, firstRow_inv, ha, Complex.star_def,
    Complex.conj_conj, map_neg, map_zero, mul_zero, zero_mul, neg_zero, sub_zero,
    add_zero]
  rw [hb]
  simp only [Complex.conj_ofReal, Complex.ofReal_re]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · linear_combination hn + (starRingEnd ℂ) (firstRow b).1 * (firstRow b).1 * hna
  · linear_combination
      -(firstRow b).1 * ((firstRow b).2.re : ℂ) * hna

/-- A pair in gauge on the closed sides which does not commute is in gauge. -/
theorem inGauge_of_nonneg (h : gauge a b = 1) (ha : 0 ≤ (firstRow a).1.im)
    (hb : 0 ≤ (firstRow b).2.re) (hC : ⁅a, b⁆ ≠ 1) : InGauge a b := by
  refine ⟨h, ha.lt_of_ne ?_, hb.lt_of_ne ?_⟩ <;> intro e <;> refine hC (firstRow_injective ?_) <;>
    rw [firstRow_commutator h]
  · have hn := normSq_firstRow a
    rw [(firstRow_of_gauge h).1, map_zero, add_zero, Complex.normSq_apply, ← e, mul_zero,
      add_zero] at hn
    have h1 : (firstRow a).1 ^ 2 - 1 = 0 := by
      apply Complex.ext <;> simp [sq, ← e]
      linarith
    rw [h1]
    simp [firstRow]
  · rw [← e]
    simp [firstRow]

/-- A pair in gauge is determined by half the traces of its members and of their product. -/
theorem InGauge.eq_of_halfTrace (h : InGauge a b) (h' : InGauge a' b')
    (ha : halfTrace a = halfTrace a') (hb : halfTrace b = halfTrace b')
    (hab : halfTrace (a * b) = halfTrace (a' * b')) : a = a' ∧ b = b' := by
  obtain ⟨ha2, hb2⟩ := firstRow_of_gauge h.1
  obtain ⟨ha2', hb2'⟩ := firstRow_of_gauge h'.1
  simp only [halfTrace_eq] at ha hb hab
  simp only [firstRow_mul, ha2, ha2', zero_mul, sub_zero, Complex.mul_re] at hab
  have na := normSq_firstRow a
  have na' := normSq_firstRow a'
  have nb := normSq_firstRow b
  have nb' := normSq_firstRow b'
  rw [ha2, map_zero, add_zero, Complex.normSq_apply] at na
  rw [ha2', map_zero, add_zero, Complex.normSq_apply] at na'
  rw [hb2, Complex.normSq_apply, Complex.normSq_ofReal] at nb
  rw [hb2', Complex.normSq_apply, Complex.normSq_ofReal] at nb'
  have e1 : (firstRow a).1.im = (firstRow a').1.im := by
    rw [← ha] at na'
    nlinarith [h.2.1, h'.2.1]
  have e2 : (firstRow b).1.im = (firstRow b').1.im := by
    rw [← ha, ← hb, ← e1] at hab
    exact mul_left_cancel₀ h.2.1.ne' (by linarith)
  have e3 : (firstRow b).2.re = (firstRow b').2.re := by
    rw [← hb, ← e2] at nb'
    nlinarith [h.2.2, h'.2.2]
  exact ⟨firstRow_injective (Prod.ext (Complex.ext ha e1) (ha2.trans ha2'.symm)),
    firstRow_injective (Prod.ext (Complex.ext hb e2) (by rw [hb2, hb2', e3]))⟩

/-- A pair in gauge is determined by its commutator. -/
theorem InGauge.eq_of_commutator (h : InGauge a b) (h' : InGauge a' b')
    (hC : ⁅a, b⁆ = ⁅a', b'⁆) : a = a' ∧ b = b' := by
  obtain ⟨ha2, hb2⟩ := firstRow_of_gauge h.1
  obtain ⟨ha2', hb2'⟩ := firstRow_of_gauge h'.1
  have hCe := congrArg firstRow hC
  rw [firstRow_commutator h.1, firstRow_commutator h'.1, Prod.mk.injEq] at hCe
  obtain ⟨hX, hY⟩ := hCe
  set α := (firstRow a).1
  set α' := (firstRow a').1
  set β := (firstRow b).1
  set β' := (firstRow b').1
  set B := (firstRow b).2.re
  set B' := (firstRow b').2.re
  have hB : (0 : ℝ) < B := h.2.2
  have hB' : (0 : ℝ) < B' := h'.2.2
  have hα : α ^ 2 - 1 ≠ 0 := fun e => by
    have e1 := congrArg Complex.im e
    have e2 := congrArg Complex.re e
    simp [sq] at e1 e2
    nlinarith [h.2.1]
  have hn : normSq β + B * B = 1 := by
    have := normSq_firstRow b
    rwa [hb2, Complex.normSq_ofReal] at this
  have hn' : normSq β' + B' * B' = 1 := by
    have := normSq_firstRow b'
    rwa [hb2', Complex.normSq_ofReal] at this
  have hP : (B' : ℂ) * β = (B : ℂ) * β' := by
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hα
      (Complex.ofReal_ne_zero.2 hB.ne')) (Complex.ofReal_ne_zero.2 hB'.ne')) ?_
    linear_combination (B' : ℂ) ^ 2 * hY - (B' : ℂ) * β' * hX
  have e : B = B' := by
    have := congrArg normSq hP
    simp only [map_mul, Complex.normSq_ofReal] at this
    have : B' * B' = B * B := by linear_combination this - B' * B' * hn + B * B * hn'
    nlinarith
  have eβ : β = β' := by
    rw [← e] at hP
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hB.ne') hP
  have eα : α ^ 2 = α' ^ 2 := by
    rw [← e] at hX
    have hsub : (α ^ 2 - 1 - (α' ^ 2 - 1)) * (B : ℂ) ^ 2 = 0 := by linear_combination hX
    linear_combination (mul_eq_zero.1 hsub).resolve_right
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hB.ne'))
  have eα' : α = α' := by
    rcases eq_or_eq_neg_of_sq_eq_sq α α' eα with r | r
    · exact r
    · have := congrArg Complex.im r
      simp [α, α'] at this
      linarith [h.2.1, h'.2.1]
  exact ⟨firstRow_injective (Prod.ext eα' (ha2.trans ha2'.symm)),
    firstRow_injective (Prod.ext eβ (by rw [hb2, hb2']; exact congrArg _ e))⟩

/-- A pair which does not commute has a conjugate in gauge. -/
theorem exists_conj_inGauge (h : ¬Commute a b) :
    ∃ k : SUTwoGroup, InGauge (k * a * k⁻¹) (k * b * k⁻¹) := by
  -- turn the imaginary part of `a` to `i`
  obtain ⟨k, hk2, hk1⟩ : ∃ k : SUTwoGroup, (firstRow (k * a * k⁻¹)).2 = 0 ∧
      0 < (firstRow (k * a * k⁻¹)).1.im := by
    set r : ℝ := √((firstRow a).1.im ^ 2 + normSq (firstRow a).2) with hr
    have hr0 : 0 < r := by
      refine Real.sqrt_pos.2
        (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) fun e => h ?_)
      have e' := e.symm
      obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)).1 e'
      have e2 : (firstRow a).1 = ((firstRow a).1.re : ℂ) :=
        Complex.ext rfl (by simpa using pow_eq_zero_iff two_ne_zero |>.1 e0)
      refine firstRow_injective ?_
      rw [firstRow_mul, firstRow_mul, Complex.normSq_eq_zero.1 e1, e2]
      simp [mul_comm]
    have hrr : r * r = (firstRow a).1.im ^ 2 + normSq (firstRow a).2 :=
      Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
    obtain ⟨k, hk⟩ := QuaternionExample.exists_conj_unit_eq
      (ofRow ⟨0, (firstRow a).1.im / r⟩ ((firstRow a).2 / r) (by
        rw [Complex.normSq_apply] at hrr
        apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_ofReal] <;>
          field_simp <;> nlinarith)) (by
        simp [ofRow, Matrix.trace_fin_two]
        apply Complex.ext <;> simp)
    set x := ofRow ⟨0, (firstRow a).1.im / r⟩ ((firstRow a).2 / r) _
    have hx : (a : Matrix (Fin 2) (Fin 2) ℂ) =
        ((firstRow a).1.re : ℂ) • 1 + (r : ℂ) • (x : Matrix (Fin 2) (Fin 2) ℂ) := by
      obtain ⟨a11, a10⟩ := suTwo_apply a
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [x, ofRow, firstRow, a11, a10, Complex.div_re, Complex.div_im,
          Complex.normSq_ofReal] <;>
        field_simp
    refine ⟨k⁻¹, ?_⟩
    have hk' : k⁻¹ * x * k⁻¹⁻¹ = QuaternionExample.unit 0 := by rw [← hk]; group
    have hm := congrArg Subtype.val hk'
    have h1 := congrArg Subtype.val (inv_mul_cancel k)
    rw [inv_inv] at hm
    simp only [coe_mul, QuaternionExample.coe_unit] at hm h1
    have ea : firstRow (k⁻¹ * a * k⁻¹⁻¹) = (⟨(firstRow a).1.re, r⟩, 0) := by
      have e : ((k⁻¹ * a * k⁻¹⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) =
          ((firstRow a).1.re : ℂ) • 1 + (r : ℂ) • suTwoUnit 0 := by
        rw [inv_inv, coe_mul, coe_mul, hx, ← hm]
        simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, h1,
          OneMemClass.coe_one]
      refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
        simp only [firstRow, e] <;> simp [suTwoUnit]
    rw [ea]
    exact ⟨rfl, hr0⟩
  -- turn that of `b` about `i`
  have hβ : (firstRow (k * b * k⁻¹)).2 ≠ 0 := fun e => by
    refine h ((Commute.conj_iff k).1 (firstRow_injective ?_))
    rw [firstRow_mul (k * a * k⁻¹), firstRow_mul (k * b * k⁻¹), hk2, e]
    simp [mul_comm]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((‖(firstRow (k * b * k⁻¹)).2‖ : ℂ) / (firstRow (k * b * k⁻¹)).2) two_pos
  have hwn : w * star w = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by
      rw [← norm_pow, hw, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 hβ)]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, Complex.ofReal_one]
  set W := ofRow w 0 (by simpa using hwn) with hW
  refine ⟨W * k, ?_⟩
  have key : ∀ x : SUTwoGroup, firstRow (W * k * x * (W * k)⁻¹) =
      ((firstRow (k * x * k⁻¹)).1, w ^ 2 * (firstRow (k * x * k⁻¹)).2) := fun x => by
    rw [show W * k * x * (W * k)⁻¹ = W * (k * x * k⁻¹) * W⁻¹ by group,
      firstRow_mul (W * (k * x * k⁻¹)), firstRow_mul W, firstRow_inv]
    have e : firstRow W = (w, 0) := by simp [firstRow, hW, ofRow]
    rw [e, Complex.star_def] at *
    simp only [Prod.mk.injEq, Complex.conj_conj, neg_zero, map_zero]
    constructor
    · linear_combination (firstRow (k * x * k⁻¹)).1 * hwn
    · ring
  have hb' : (firstRow (W * k * b * (W * k)⁻¹)).2 = (‖(firstRow (k * b * k⁻¹)).2‖ : ℂ) := by
    rw [key, hw, div_mul_cancel₀ _ hβ]
  refine ⟨(gauge_eq_one_iff _ _).2 (funext fun l => ?_), ?_, ?_⟩
  · have ha' : (firstRow (W * k * a * (W * k)⁻¹)).2 = 0 := by rw [key, hk2, mul_zero]
    fin_cases l <;> simp only [gaugeVector, ha', hb'] <;> simp
  · rw [key]; exact hk1
  · rw [hb', Complex.ofReal_re]; exact norm_pos_iff.2 hβ

/-- Gauges of smooth values are smooth. -/
theorem IsSmoothValue.gauge {κ : Type*} [Fintype κ] {φ ψ : ℝ → SUTwoTuple κ → SUTwoGroup}
    (hφ : IsSmoothValue φ) (hψ : IsSmoothValue ψ) :
    IsSmoothValue fun t u => gauge (φ t u) (ψ t u) := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  obtain ⟨G, hG, hGψ⟩ := hψ
  have h01 : ∀ {H : ℝ × (κ → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ}, ContDiff ℝ ∞ H →
      ContDiff ℝ ∞ fun p => H p 0 1 := fun hH => contDiff_pi.1 (contDiff_pi.1 hH 0) 1
  let v : ℝ × (κ → Fin 2 → Fin 2 → ℂ) → Fin 3 → ℝ := fun p =>
    ![(F p 0 1).re, (F p 0 1).im, (G p 0 1).im]
  have hv : ∀ l, ContDiff ℝ ∞ fun p => v p l := fun l => by
    fin_cases l
    · exact Complex.reCLM.contDiff.comp (h01 hF)
    · exact Complex.imCLM.contDiff.comp (h01 hF)
    · exact Complex.imCLM.contDiff.comp (h01 hG)
  have hs : ContDiff ℝ ∞ fun p => (gaugeScale (v p) : ℂ) := by
    refine Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.add ((((hv 0).pow 2).add ((hv 1).pow 2)).add ((hv 2).pow 2))).sqrt
        fun p => by positivity).inv fun p => by positivity)
  have hc : ∀ {f h : ℝ × (κ → Fin 2 → Fin 2 → ℂ) → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ fun p => (⟨f p, h p⟩ : ℂ) := fun hf hh =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hh)
  have h0 := hs.mul (hc contDiff_const (hv 0) (f := fun _ => 1))
  have h1 := hs.mul (hc (hv 1) (hv 2))
  refine ⟨fun p r c => (![![(gaugeScale (v p) : ℂ) * ⟨1, v p 0⟩,
      (gaugeScale (v p) : ℂ) * ⟨v p 1, v p 2⟩], ![-star ((gaugeScale (v p) : ℂ) * ⟨v p 1, v p 2⟩),
      star ((gaugeScale (v p) : ℂ) * ⟨1, v p 0⟩)]] r c : ℂ),
    contDiff_pi.2 fun r => contDiff_pi.2 fun c => ?_, fun t u r c => ?_⟩
  · fin_cases r <;> fin_cases c
    · exact h0
    · exact h1
    · exact (Complex.conjCLE.contDiff.comp h1).neg
    · exact Complex.conjCLE.contDiff.comp h0
  · have hvv : v (t, entries u) = gaugeVector (φ t u) (ψ t u) := by
      simp only [v, hFφ, hGψ]; rfl
    simp only [hvv]
    fin_cases r <;> fin_cases c <;> simp [CassonHeegaard.gauge, ofRow]

/-- At a pair in gauge the gauge moves as the vanishing coordinates do. -/
theorem hasTangent_gauge {p q : ℝ → SUTwoGroup} {D E : Matrix (Fin 2) (Fin 2) ℂ}
    (hp : HasTangent p D) (hq : HasTangent q E) (h : gauge (p 0) (q 0) = 1) :
    ∃ F, HasTangent (fun t => gauge (p t) (q t)) F ∧
      toCoords F = ![(D 0 1).re, (D 0 1).im, (E 0 1).im] := by
  set d : Fin 3 → ℝ := ![(D 0 1).re, (D 0 1).im, (E 0 1).im]
  refine ⟨CharacterVariety.ofCoords d, ?_, CharacterVariety.toCoords_ofCoords d⟩
  have hv : ∀ l, HasDerivAt (fun t => gaugeVector (p t) (q t) l) (d l) 0 := fun l => by
    fin_cases l
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hp 0 1)
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hp 0 1)
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hq 0 1)
  rw [gauge_eq_one_iff] at h
  have hs : HasDerivAt (fun t => (gaugeScale (gaugeVector (p t) (q t)) : ℂ)) ((0 : ℝ) : ℂ) 0 := by
    have h0 : HasDerivAt (fun t => √(1 + (gaugeVector (p t) (q t) 0 ^ 2 +
        gaugeVector (p t) (q t) 1 ^ 2 + gaugeVector (p t) (q t) 2 ^ 2))) 0 0 := by
      simpa [h] using (((((hv 0).pow 2).add ((hv 1).pow 2)).add ((hv 2).pow 2)).const_add 1).sqrt
        (by simp [h])
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      ((h0.fun_inv (by simp [h])).congr_deriv (by simp; rfl))
  have hc : ∀ {f u : ℝ → ℝ} {f' u' : ℝ}, HasDerivAt f f' 0 → HasDerivAt u u' 0 →
      HasDerivAt (fun t => (⟨f t, u t⟩ : ℂ)) ⟨f', u'⟩ 0 := fun hf hu =>
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hf.prodMk hu)
  have e1 : HasDerivAt (fun t => (gaugeScale (gaugeVector (p t) (q t)) : ℂ) *
      ⟨1, gaugeVector (p t) (q t) 0⟩) ⟨0, d 0⟩ 0 := by
    refine (hs.fun_mul (hc (hasDerivAt_const 0 (1 : ℝ)) (hv 0))).congr_deriv ?_
    simp [gaugeScale, h]
  have e2 : HasDerivAt (fun t => (gaugeScale (gaugeVector (p t) (q t)) : ℂ) *
      ⟨gaugeVector (p t) (q t) 1, gaugeVector (p t) (q t) 2⟩) ⟨d 1, d 2⟩ 0 := by
    refine (hs.fun_mul (hc (hv 1) (hv 2))).congr_deriv ?_
    simp [gaugeScale, h]
  intro r c
  have hI : ∀ x y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I = ⟨x, y⟩ := fun x y => by
    apply Complex.ext <;> simp
  fin_cases r <;> fin_cases c
  · simpa [gauge, ofRow, CharacterVariety.ofCoords, ← hI] using e1
  · simpa [gauge, ofRow, CharacterVariety.ofCoords, ← hI] using e2
  · simpa [gauge, ofRow, CharacterVariety.ofCoords, ← hI, sub_eq_add_neg] using
    e2.star.fun_neg.congr_deriv
      (show _ = (-(d 1 : ℂ) + (d 2 : ℂ) * Complex.I) by apply Complex.ext <;> simp)
  · simpa [gauge, ofRow, CharacterVariety.ofCoords, ← hI] using e1.star

end Canon.CassonHeegaard

end
