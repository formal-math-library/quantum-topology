import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Squeezing `SU(2)` to a small ball about `-1`

The `squeeze` of radius `d` moves a member `C` along the straight segment to `1`, projected to
`SU(2)`, at a speed which vanishes near `-1` and is one where half the trace is at least `d - 1`. It
fixes `1` and `-1`, commutes with `C` and with conjugation, and at time `1` is constant `1` away
from the ball.

## Main definitions

* `Canon.CassonHeegaard.squeeze`

## Main results

* `Canon.CassonHeegaard.squeeze_eq_one`, `Canon.CassonHeegaard.squeeze_zero`
* `Canon.CassonHeegaard.commute_squeeze`, `Canon.CassonHeegaard.squeeze_conj`
* `Canon.CassonHeegaard.IsSmoothValue.squeeze`
-/

noncomputable section

open Matrix Complex
open scoped ContDiff

namespace Canon.CassonHeegaard

open CharacterVariety (suTwo_apply star_mul_self_suTwo self_mul_star_suTwo)

/-- Half the trace of a member of `SU(2)`. -/
def halfTrace (C : SUTwoGroup) : ℝ := ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re

theorem halfTrace_one : halfTrace 1 = 1 := by simp [halfTrace]

theorem halfTrace_neg_one {C : SUTwoGroup} (h : (C : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    halfTrace C = -1 := by simp [halfTrace, h]

theorem trace_re (C : SUTwoGroup) :
    (C : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 * halfTrace C := by
  rw [Matrix.trace_fin_two, (suTwo_apply C).1]
  simp [halfTrace]
  ring

theorem halfTrace_conj (k C : SUTwoGroup) : halfTrace (k * C * k⁻¹) = halfTrace C := by
  have h : (k * C * k⁻¹ : SUTwoGroup).1.trace.re = (C : Matrix (Fin 2) (Fin 2) ℂ).trace.re := by
    show (((k * C * k⁻¹ : SUTwoGroup)) : Matrix (Fin 2) (Fin 2) ℂ).trace.re = _
    rw [coe_mul, coe_mul, coe_inv, Matrix.trace_mul_cycle, star_mul_self_suTwo, one_mul]
  rw [trace_re, trace_re] at h
  linarith

theorem halfTrace_mem_Icc (C : SUTwoGroup) : halfTrace C ∈ Set.Icc (-1) 1 := by
  have h := congrArg Complex.re (mul_star_add_mul_star C)
  simp at h
  simp only [halfTrace, Set.mem_Icc]
  constructor <;> nlinarith

/-- The weight of `1` in the squeeze. -/
def weight (d s c : ℝ) : ℝ := Real.smoothTransition s * Real.smoothTransition (2 * (c + 1) / d - 1)

/-- The square of the length of the point of the segment. -/
def segmentNormSq (d s c : ℝ) : ℝ :=
  (1 - weight d s c) ^ 2 + weight d s c ^ 2 + 2 * weight d s c * (1 - weight d s c) * c

theorem le_segmentNormSq {d c : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (s : ℝ) (hc : c ∈ Set.Icc (-1) 1) :
    d / 4 ≤ segmentNormSq d s c := by
  have h0 : 0 ≤ weight d s c :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : weight d s c ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rcases le_or_gt (2 * (c + 1) / d - 1) 0 with h | h
  · simp [segmentNormSq, weight, Real.smoothTransition.zero_of_nonpos h]
    linarith
  · rw [sub_pos, lt_div_iff₀ hd, one_mul] at h
    have hq : weight d s c * (1 - weight d s c) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (weight d s c - 1 / 2)]
    have := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1 - c by linarith [hc.2])
    simp only [segmentNormSq]
    nlinarith

/-- A positive smooth function which is the identity from `d / 4` on. -/
def positivePart (d x : ℝ) : ℝ :=
  Real.smoothTransition (8 * x / d - 1) * x + (1 - Real.smoothTransition (8 * x / d - 1))

theorem positivePart_pos {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 < positivePart d x := by
  rcases le_or_gt (8 * x / d - 1) 0 with h | h
  · simp [positivePart, Real.smoothTransition.zero_of_nonpos h]
  · rw [sub_pos, lt_div_iff₀ hd] at h
    have hx : 0 < x := by linarith
    have h0 := Real.smoothTransition.nonneg (8 * x / d - 1)
    have h1 := Real.smoothTransition.le_one (8 * x / d - 1)
    simp only [positivePart]
    rcases h1.eq_or_lt with h | h
    · simp [h, hx]
    · nlinarith [mul_nonneg h0 hx.le]

theorem positivePart_eq {d x : ℝ} (hd : 0 < d) (hx : d / 4 ≤ x) : positivePart d x = x := by
  have h : 1 ≤ 8 * x / d - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    linarith
  simp [positivePart, Real.smoothTransition.one_of_one_le h]

/-- The first row of the squeeze, read from that of `C`. -/
def squeezeRow (d s : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (((√(positivePart d (segmentNormSq d s z.1.re)))⁻¹ : ℝ) *
      (((1 - weight d s z.1.re : ℝ) : ℂ) * z.1 + (weight d s z.1.re : ℝ)),
    ((√(positivePart d (segmentNormSq d s z.1.re)))⁻¹ : ℝ) *
      (((1 - weight d s z.1.re : ℝ) : ℂ) * z.2))

/-- The point of `SU(2)` over that of the segment from `C` to `1` at the weight of time `s`. -/
def squeeze (d : ℝ) (hd : 0 < d ∧ d ≤ 1) (s : ℝ) (C : SUTwoGroup) : SUTwoGroup :=
  ofRow (squeezeRow d s ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (C : Matrix (Fin 2) (Fin 2) ℂ) 0 1)).1
    (squeezeRow d s ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (C : Matrix (Fin 2) (Fin 2) ℂ) 0 1)).2 (by
      have hn := le_segmentNormSq hd.1 hd.2 s (halfTrace_mem_Icc C)
      have he := positivePart_eq hd.1 hn
      have hpos : 0 < segmentNormSq d s (halfTrace C) := by linarith [hd.1]
      have hC := mul_star_add_mul_star C
      simp only [halfTrace] at he hpos
      generalize hz : (C : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = z at hC he hpos
      generalize hw : weight d s z.re = w
      generalize hr : (√(segmentNormSq d s z.re))⁻¹ = r
      have e : r * r * segmentNormSq d s z.re = 1 := by
        rw [← hr, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      rw [segmentNormSq, hw] at e
      have e' := congrArg (fun x : ℝ => (x : ℂ)) e
      push_cast at e'
      have hre : z + star z = 2 * (z.re : ℂ) := by
        rw [Complex.star_def, Complex.add_conj]; push_cast; ring
      simp only [squeezeRow, he, hr, hw, star_mul', star_add, Complex.star_def,
        Complex.conj_ofReal] at hC hre ⊢
      push_cast
      linear_combination e' + (r : ℂ) ^ 2 * (1 - (w : ℂ)) ^ 2 * hC +
        (r : ℂ) ^ 2 * (w : ℂ) * (1 - (w : ℂ)) * hre)

variable {d : ℝ} {hd : 0 < d ∧ d ≤ 1}

/-- The squeeze is a combination of `C` and `1`. -/
theorem coe_squeeze (s : ℝ) (C : SUTwoGroup) :
    ∃ a b : ℝ, (squeeze d hd s C : Matrix (Fin 2) (Fin 2) ℂ) =
      (a : ℂ) • (C : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • 1 := by
  obtain ⟨h11, h10⟩ := suTwo_apply C
  refine ⟨(√(positivePart d (segmentNormSq d s (halfTrace C))))⁻¹ * (1 - weight d s (halfTrace C)),
    (√(positivePart d (segmentNormSq d s (halfTrace C))))⁻¹ * weight d s (halfTrace C), ?_⟩
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [squeeze, squeezeRow, ofRow, halfTrace, h11, h10] <;> ring

/-- The squeeze commutes with `C`. -/
theorem commute_squeeze (s : ℝ) (C : SUTwoGroup) : Commute (squeeze d hd s C) C := by
  obtain ⟨a, b, h⟩ := coe_squeeze (hd := hd) s C
  refine Subtype.ext ?_
  simp only [coe_mul, h]
  simp [add_mul, mul_add]

/-- The squeeze commutes with conjugation. -/
theorem squeeze_conj (s : ℝ) (k C : SUTwoGroup) :
    squeeze d hd s (k * C * k⁻¹) = k * squeeze d hd s C * k⁻¹ := by
  have key : ∀ X : SUTwoGroup, (squeeze d hd s X : Matrix (Fin 2) (Fin 2) ℂ) =
      (((√(positivePart d (segmentNormSq d s (halfTrace X))))⁻¹ *
          (1 - weight d s (halfTrace X)) : ℝ) : ℂ) • (X : Matrix (Fin 2) (Fin 2) ℂ) +
        (((√(positivePart d (segmentNormSq d s (halfTrace X))))⁻¹ *
          weight d s (halfTrace X) : ℝ) : ℂ) • 1 := fun X => by
    obtain ⟨h11, h10⟩ := suTwo_apply X
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [squeeze, squeezeRow, ofRow, halfTrace, h11, h10] <;> ring
  refine Subtype.ext ?_
  simp only [key, halfTrace_conj, coe_mul, coe_inv, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, self_mul_star_suTwo]

theorem squeeze_of_weight_eq {s : ℝ} {C X : SUTwoGroup} {w : ℝ}
    (hw : weight d s (halfTrace C) = w) (h : (w = 0 ∧ X = C) ∨ (w = 1 ∧ X = 1)) :
    squeeze d hd s C = X := by
  obtain ⟨h11, h10⟩ := suTwo_apply C
  have hn : positivePart d (segmentNormSq d s (halfTrace C)) = 1 := by
    have hs : segmentNormSq d s (halfTrace C) = 1 := by
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [segmentNormSq, hw]
    rw [positivePart_eq hd.1 (by linarith [hd.2]), hs]
  simp only [halfTrace] at hw hn
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine Subtype.ext ?_ <;> ext r c <;>
    fin_cases r <;> fin_cases c <;> simp [squeeze, squeezeRow, ofRow, hw, hn, h11, h10]

/-- At time `0` nothing moves. -/
theorem squeeze_zero (C : SUTwoGroup) : squeeze d hd 0 C = C :=
  squeeze_of_weight_eq (w := 0) (by simp [weight, Real.smoothTransition.zero_of_nonpos])
    (Or.inl ⟨rfl, rfl⟩)

/-- Near `-1` nothing moves. -/
theorem squeeze_eq_self {C : SUTwoGroup} (hC : halfTrace C ≤ d / 2 - 1) (s : ℝ) :
    squeeze d hd s C = C := by
  refine squeeze_of_weight_eq (w := 0) ?_ (Or.inl ⟨rfl, rfl⟩)
  rw [weight, Real.smoothTransition.zero_of_nonpos (x := 2 * (halfTrace C + 1) / d - 1), mul_zero]
  rw [sub_nonpos, div_le_iff₀ hd.1]
  linarith

/-- At time `1` everything away from the ball goes to `1`. -/
theorem squeeze_eq_one {C : SUTwoGroup} (hC : d - 1 ≤ halfTrace C) :
    squeeze d hd 1 C = 1 := by
  refine squeeze_of_weight_eq (w := 1) ?_ (Or.inr ⟨rfl, rfl⟩)
  rw [weight, Real.smoothTransition.one, one_mul, Real.smoothTransition.one_of_one_le]
  rw [le_sub_iff_add_le, le_div_iff₀ hd.1]
  linarith

/-- From time `1` on the squeeze does not change. -/
theorem squeeze_of_one_le {s : ℝ} (hs : 1 ≤ s) (C : SUTwoGroup) :
    squeeze d hd s C = squeeze d hd 1 C := by
  simp only [squeeze, squeezeRow, segmentNormSq, weight, Real.smoothTransition.one_of_one_le hs,
    Real.smoothTransition.one]

/-- The squeeze fixes `1`. -/
theorem squeeze_one (s : ℝ) : squeeze d hd s 1 = 1 := by
  have hs : segmentNormSq d s 1 = 1 := by simp only [segmentNormSq]; ring
  have hn : positivePart d (segmentNormSq d s 1) = 1 := by
    rw [positivePart_eq hd.1 (by linarith [hd.2]), hs]
  refine Subtype.ext ?_
  ext r c
  fin_cases r <;> fin_cases c <;> simp [squeeze, squeezeRow, ofRow, hn]

/-- Squeezes of smooth values, for smoothly varying radius and time, are smooth. -/
theorem IsSmoothValue.squeeze {κ : Type*} [Fintype κ] {φ : ℝ → SUTwoTuple κ → SUTwoGroup}
    (hφ : IsSmoothValue φ) {δ σ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (hσ : ContDiff ℝ ∞ σ)
    (hd : ∀ t, 0 < δ t ∧ δ t ≤ 1) :
    IsSmoothValue fun t u => squeeze (δ t) (hd t) (σ t) (φ t u) := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  let R : ℝ × (κ → Fin 2 → Fin 2 → ℂ) → ℂ × ℂ := fun p =>
    squeezeRow (δ p.1) (σ p.1) (F p 0 0, F p 0 1)
  have hδ' : ContDiff ℝ ∞ fun p : ℝ × (κ → Fin 2 → Fin 2 → ℂ) => δ p.1 := hδ.comp contDiff_fst
  have hσ' : ContDiff ℝ ∞ fun p : ℝ × (κ → Fin 2 → Fin 2 → ℂ) => σ p.1 := hσ.comp contDiff_fst
  have h0 : ContDiff ℝ ∞ fun p => F p 0 0 := contDiff_pi.1 (contDiff_pi.1 hF 0) 0
  have h1 : ContDiff ℝ ∞ fun p => F p 0 1 := contDiff_pi.1 (contDiff_pi.1 hF 0) 1
  have hc : ContDiff ℝ ∞ fun p => (F p 0 0).re := Complex.reCLM.contDiff.comp h0
  have hw : ContDiff ℝ ∞ fun p => weight (δ p.1) (σ p.1) (F p 0 0).re :=
    (Real.smoothTransition.contDiff.comp hσ').mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (hc.add contDiff_const)).div hδ' fun p => (hd p.1).1.ne').sub
        contDiff_const))
  have hn : ContDiff ℝ ∞ fun p => segmentNormSq (δ p.1) (σ p.1) (F p 0 0).re := by
    unfold segmentNormSq
    fun_prop
  have hp : ContDiff ℝ ∞ fun p =>
      positivePart (δ p.1) (segmentNormSq (δ p.1) (σ p.1) (F p 0 0).re) := by
    have ht : ContDiff ℝ ∞ fun p => Real.smoothTransition
        (8 * segmentNormSq (δ p.1) (σ p.1) (F p 0 0).re / δ p.1 - 1) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul hn).div hδ' fun p => (hd p.1).1.ne').sub contDiff_const)
    exact (ht.mul hn).add (contDiff_const.sub ht)
  have hr : ContDiff ℝ ∞ fun p => (((√(positivePart (δ p.1)
      (segmentNormSq (δ p.1) (σ p.1) (F p 0 0).re)))⁻¹ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((hp.sqrt fun p => (positivePart_pos (hd p.1).1 _).ne').inv
      fun p => (Real.sqrt_pos.2 (positivePart_pos (hd p.1).1 _)).ne')
  have hwC : ContDiff ℝ ∞ fun p => ((1 - weight (δ p.1) (σ p.1) (F p 0 0).re : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hw)
  have hR : ContDiff ℝ ∞ R :=
    (hr.mul ((hwC.mul h0).add (Complex.ofRealCLM.contDiff.comp hw))).prodMk (hr.mul (hwC.mul h1))
  refine ⟨fun p r c => (![![(R p).1, (R p).2], ![-star (R p).2, star (R p).1]] r c : ℂ),
    contDiff_pi.2 fun r => contDiff_pi.2 fun c => ?_, fun t u r c => ?_⟩
  · fin_cases r <;> fin_cases c <;> simp
    · exact hR.fst
    · exact hR.snd
    · exact (Complex.conjCLE.contDiff.comp hR.snd).neg
    · exact Complex.conjCLE.contDiff.comp hR.fst
  · simp only [R, hFφ]
    fin_cases r <;> fin_cases c <;> simp [CassonHeegaard.squeeze, ofRow]

end Canon.CassonHeegaard

end
