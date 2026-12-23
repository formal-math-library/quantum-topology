/-
Arcs of the pants from an end round another end and back.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.SegmentCocycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Arcs round an end

For each end of the pants and each circle about it there is an embedded band in the pants whose
middle arc starts and ends on the circle and crosses the real line only in the segment opposite to
the end.

## Main results

* `Manifold3.SeifertBlocks.exists_pantsArc`: the band.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertBlocks

/-- Every point of the pants on a circle about the centre of an end is a point of its rings. -/
theorem exists_eq_ring (l : Fin 3) (u : ℝ) {z : ℂ}
    (h : ‖z - (ringCentre l : ℂ)‖ = ringRadius l u) : ∃ χ, z = ring l u χ := by
  refine ⟨ringSign l * Complex.arg (z - (ringCentre l : ℂ)), ?_⟩
  have hs : (ringSign l : ℝ) * (ringSign l * Complex.arg (z - (ringCentre l : ℂ))) =
      Complex.arg (z - (ringCentre l : ℂ)) := by
    fin_cases l <;> simp [ringSign]
  obtain ⟨hre, him⟩ := ring_re_im l u (ringSign l * Complex.arg (z - (ringCentre l : ℂ)))
  rw [hs, ← h] at hre him
  refine Complex.ext ?_ ?_
  · rw [hre, Complex.norm_mul_cos_arg]
    simp
  · rw [him, Complex.norm_mul_sin_arg]
    simp

/-- The arc tangent scaled into a small interval. -/
theorem arctan_div_eight_mem (s : ℝ) : Real.arctan s / 8 ∈ Ioo (-1 / 5 : ℝ) (1 / 5) := by
  have h1 := Real.arctan_lt_pi_div_two s
  have h2 := Real.neg_pi_div_two_lt_arctan s
  have h3 := Real.pi_lt_d2
  constructor <;> linarith

/-- The band over the vertical segment between the two inner ends. -/
theorem exists_pantsArc_outer (u : ℝ) :
    ∃ Φ : ℝ × ℝ → ℂ, Continuous Φ ∧ Injective Φ ∧ (∀ p, Φ p ∈ domain) ∧
      (∀ x, Φ (x, 0) ∈ slitDomain 0) ∧ ‖Φ (1, 0)‖ = outerRadius u ∧
      ‖Φ (2, 0)‖ = outerRadius u ∧ (Φ (1, 0)).im < 0 ∧ 0 < (Φ (2, 0)).im := by
  obtain ⟨hR, hR'⟩ := outerRadius_mem u
  have hRsq : (3 / 2 : ℝ) ^ 2 < outerRadius u ^ 2 := by nlinarith
  have hRsq' : outerRadius u ^ 2 < 16 := by nlinarith
  set q : ℝ := √(outerRadius u ^ 2 - 9 / 64) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hq2 : q ^ 2 = outerRadius u ^ 2 - 9 / 64 := Real.sq_sqrt (by linarith)
  set c : ℝ := q / √(16 - 9 / 64 - q ^ 2) with hc
  have hd : 0 < 16 - 9 / 64 - q ^ 2 := by linarith
  have hc0 : 0 < c := div_pos hq0 (Real.sqrt_pos.2 hd)
  have hc2 : c ^ 2 * (16 - 9 / 64 - q ^ 2) = q ^ 2 := by
    rw [hc, div_pow, Real.sq_sqrt hd.le, div_mul_cancel₀ _ hd.ne']
  let A : ℝ → ℝ := fun s => 3 / 8 + Real.arctan s / 8
  let V : ℝ → ℝ := fun x => c * (2 * x - 3)
  let Y : ℝ → ℝ → ℝ := fun a v => v * √(16 - a ^ 2) / √(1 + v ^ 2)
  have hA : ∀ s, 0 < A s ∧ A s < 3 / 4 := fun s => by
    have := arctan_div_eight_mem s
    constructor <;> simp only [A] <;> linarith [this.1, this.2]
  have hA16 : ∀ s, 0 < 16 - A s ^ 2 := fun s => by nlinarith [hA s]
  let Φ : ℝ × ℝ → ℂ := fun p => (A p.2 : ℂ) + (Y (A p.2) (V p.1) : ℂ) * Complex.I
  have hre : ∀ p, (Φ p).re = A p.2 := fun p => by simp [Φ]
  have him : ∀ p, (Φ p).im = Y (A p.2) (V p.1) := fun p => by simp [Φ]
  have hY2 : ∀ s v, Y (A s) v ^ 2 = v ^ 2 * (16 - A s ^ 2) / (1 + v ^ 2) := fun s v => by
    simp only [Y, div_pow, mul_pow, Real.sq_sqrt (hA16 s).le,
      Real.sq_sqrt (show 0 ≤ 1 + v ^ 2 by positivity)]
  have hzero : ∀ p, (Φ p).im = 0 → V p.1 = 0 := fun p h => by
    rw [him] at h
    simp only [Y, div_eq_zero_iff, mul_eq_zero] at h
    rcases h with (h | h) | h
    · exact h
    · exact absurd h (Real.sqrt_pos.2 (hA16 p.2)).ne'
    · exact absurd h (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + V p.1 ^ 2 by positivity)).ne'
  have hdom : ∀ p, Φ p ∈ domain := fun p => by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, hY2]
      have h1 : V p.1 ^ 2 * (16 - A p.2 ^ 2) / (1 + V p.1 ^ 2) < 16 - A p.2 ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hA16 p.2]
      linarith
    · rintro (h | h) <;> have h1 := congrArg Complex.re h <;> rw [hre] at h1 <;>
        simp at h1 <;> linarith [hA p.2]
  have hend : Y (A 0) c = q ∧ Y (A 0) (-c) = -q := by
    have h0 : Y (A 0) c = q := by
      refine (sq_eq_sq₀ (div_nonneg (mul_nonneg hc0.le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) hq0.le).1 ?_
      rw [hY2, div_eq_iff (by positivity)]
      simp only [A, Real.arctan_zero]
      linear_combination hc2
    refine ⟨h0, ?_⟩
    simp only [Y, neg_sq, neg_mul, neg_div] at h0 ⊢
    rw [h0]
  have hnorm : ∀ z : ℂ, z.re = 3 / 8 → z.im ^ 2 = q ^ 2 → ‖z‖ = outerRadius u := fun z h1 h2 => by
    refine (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, h1, ← sq z.im, h2, hq2]
    ring
  refine ⟨Φ, ?_, ?_, hdom, fun x => ⟨hdom _, fun h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hYc : Continuous fun p : ℝ × ℝ => Y (A p.2) (V p.1) :=
      Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + V p.1 ^ 2 by positivity)).ne'
    exact (Complex.continuous_ofReal.comp (by fun_prop)).add
      ((Complex.continuous_ofReal.comp hYc).mul continuous_const)
  · intro p p' h
    have h1 := congrArg Complex.re h
    rw [hre, hre] at h1
    have hs : p.2 = p'.2 := Real.arctan_injective (by simp only [A] at h1; linarith)
    have h2 := congrArg Complex.im h
    rw [him, him, hs] at h2
    simp only [Y] at h2
    have hsa := Real.sqrt_pos.2 (hA16 p'.2)
    have hv : ∀ v w : ℝ, v / √(1 + v ^ 2) = w / √(1 + w ^ 2) → v = w := fun v w h => by
      have h' := congrArg (fun y : ℝ => y ^ 2) h
      simp only [div_pow, Real.sq_sqrt (show 0 ≤ 1 + v ^ 2 by positivity),
        Real.sq_sqrt (show 0 ≤ 1 + w ^ 2 by positivity)] at h'
      rw [div_eq_div_iff (by positivity) (by positivity)] at h'
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show v ^ 2 = w ^ 2 by linarith) with e | e
      · exact e
      · subst e
        rw [neg_sq] at h
        have hw : w / √(1 + w ^ 2) = 0 := by
          rw [neg_div] at h
          linarith
        rcases div_eq_zero_iff.1 hw with e | e
        · simp [e]
        · exact absurd e (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + w ^ 2 by positivity)).ne'
    have hV := hv (V p.1) (V p'.1) (mul_right_cancel₀ hsa.ne' (by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact h2))
    exact Prod.ext (by simp only [V] at hV; linarith [mul_left_cancel₀ hc0.ne' hV]) hs
  · rw [hre]
    have := hA 0
    exact ⟨this.1, this.2⟩
  · refine hnorm _ (by simp [hre, A]) ?_
    rw [him, show V (1, (0 : ℝ)).1 = -c by simp only [V]; ring, hend.2, neg_sq]
  · refine hnorm _ (by simp [hre, A]) ?_
    rw [him, show V (2, (0 : ℝ)).1 = c by simp only [V]; ring, hend.1]
  · rw [him, show V (1, (0 : ℝ)).1 = -c by simp only [V]; ring, hend.2]
    linarith
  · rw [him, show V (2, (0 : ℝ)).1 = c by simp only [V]; ring, hend.1]
    exact hq0

/-- Polar coordinates on the punctured plane cut along a ray, through the tangent of the half
angle, are injective. -/
theorem eq_of_halfAngle {r r' v w : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h1 : r * ((1 - v ^ 2) / (1 + v ^ 2)) = r' * ((1 - w ^ 2) / (1 + w ^ 2)))
    (h2 : r * (2 * v / (1 + v ^ 2)) = r' * (2 * w / (1 + w ^ 2))) : r = r' ∧ v = w := by
  have hv : (1 + v ^ 2) ≠ 0 := by positivity
  have hw : (1 + w ^ 2) ≠ 0 := by positivity
  have sq : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 →
      ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + (2 * u / (1 + u ^ 2)) ^ 2 = 1 := fun u hu => by
    field_simp
    ring
  have hrr : r = r' := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    have e1 := congrArg (fun y : ℝ => y ^ 2) h1
    have e2 := congrArg (fun y : ℝ => y ^ 2) h2
    simp only [mul_pow] at e1 e2
    calc r ^ 2 = r ^ 2 * 1 := (mul_one _).symm
      _ = r ^ 2 * ((1 - v ^ 2) / (1 + v ^ 2)) ^ 2 + r ^ 2 * (2 * v / (1 + v ^ 2)) ^ 2 := by
        rw [← mul_add, sq v hv]
      _ = r' ^ 2 * ((1 - w ^ 2) / (1 + w ^ 2)) ^ 2 + r' ^ 2 * (2 * w / (1 + w ^ 2)) ^ 2 := by
        rw [e1, e2]
      _ = r' ^ 2 := by rw [← mul_add, sq w hw, mul_one]
  subst hrr
  refine ⟨rfl, ?_⟩
  have c1 := mul_left_cancel₀ hr.ne' h1
  have c2 := mul_left_cancel₀ hr.ne' h2
  rw [div_eq_div_iff hv hw] at c1 c2
  have hvw : v ^ 2 = w ^ 2 := by linarith
  rw [hvw] at c2
  exact mul_right_cancel₀ hw (mul_left_cancel₀ two_ne_zero (by linarith))

/-- A point at distance less than `6 / 5` from `3 / 4`, squared. -/
theorem sq_add_sq_lt_nine {r x y : ℝ} (hr : 0 < r) (hr' : r < 6 / 5) (h : x ^ 2 + y ^ 2 = 1) :
    (3 / 4 + r * x) * (3 / 4 + r * x) + r * y * (r * y) < 3 ^ 2 := by
  have hx : x ≤ 1 := (abs_le.1 ((sq_le_one_iff_abs_le_one x).1 (by nlinarith))).2
  have h1 : r * x ≤ r := mul_le_of_le_one_right hr.le hx
  have h2 : r * r ≤ 6 / 5 * (6 / 5) := mul_le_mul hr'.le hr'.le hr.le (by norm_num)
  have h3 : (3 / 4 + r * x) * (3 / 4 + r * x) + r * y * (r * y) =
      9 / 16 + 3 / 2 * (r * x) + r * r * (x ^ 2 + y ^ 2) := by ring
  rw [h3, h, mul_one]
  linarith

/-- The band over a circle about one inner end through the other. -/
theorem exists_pantsArc_inner (u : ℝ) :
    ∃ Φ : ℝ × ℝ → ℂ, Continuous Φ ∧ Injective Φ ∧ (∀ p, Φ p ∈ domain ∧ ‖Φ p‖ < 3) ∧
      (∀ x, Φ (x, 0) ∈ slitDomain 1) ∧ ‖Φ (1, 0)‖ = innerRadius u ∧
      ‖Φ (2, 0)‖ = innerRadius u ∧ (Φ (1, 0)).im < 0 ∧ 0 < (Φ (2, 0)).im := by
  obtain ⟨hη, hη'⟩ := innerRadius_mem u
  set η := innerRadius u with hηdef
  set ρ : ℝ := √(9 / 16 + η ^ 2) with hρ
  have hρ2 : ρ ^ 2 = 9 / 16 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hρ0 : 3 / 4 < ρ := by
    rw [hρ, Real.lt_sqrt (by norm_num)]
    nlinarith
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    nlinarith
  set c : ℝ := η / (ρ - 3 / 4) with hc
  have hc0 : 0 < c := div_pos hη (by linarith)
  have hcη : c * (ρ - 3 / 4) = η := div_mul_cancel₀ _ (by linarith : ρ - 3 / 4 ≠ 0)
  let R : ℝ → ℝ := fun s => ρ + Real.arctan s / 8
  let V : ℝ → ℝ := fun x => c * (2 * x - 3)
  let C : ℝ → ℝ := fun v => (1 - v ^ 2) / (1 + v ^ 2)
  let S : ℝ → ℝ := fun v => 2 * v / (1 + v ^ 2)
  have hR : ∀ s, 1 / 2 < R s ∧ R s < 6 / 5 := fun s => by
    have := arctan_div_eight_mem s
    constructor <;> simp only [R] <;> linarith [this.1, this.2]
  have hCS : ∀ v, C v ^ 2 + S v ^ 2 = 1 := fun v => by
    simp only [C, S]
    field_simp
    ring
  let Φ : ℝ × ℝ → ℂ := fun p =>
    ((3 / 4 + R p.2 * C (V p.1) : ℝ) : ℂ) + ((R p.2 * S (V p.1) : ℝ) : ℂ) * Complex.I
  have hre : ∀ p, (Φ p).re = 3 / 4 + R p.2 * C (V p.1) := fun p => by simp [Φ]
  have him : ∀ p, (Φ p).im = R p.2 * S (V p.1) := fun p => by simp [Φ]
  have hzero : ∀ p, (Φ p).im = 0 → (Φ p).re = 3 / 4 + R p.2 := fun p h => by
    rw [him] at h
    have hS : S (V p.1) = 0 := (mul_eq_zero.1 h).resolve_left (by linarith [hR p.2])
    have hv : V p.1 = 0 := by
      simp only [S, div_eq_zero_iff] at hS
      rcases hS with hS | hS
      · linarith
      · nlinarith
    simp [hre, C, hv]
  have hdom : ∀ p, Φ p ∈ domain ∧ ‖Φ p‖ < 3 := fun p => by
    have hn : ‖Φ p‖ < 3 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      exact sq_add_sq_lt_nine (by linarith [hR p.2]) (hR p.2).2 (hCS _)
    refine ⟨⟨mem_ball_zero_iff.2 (hn.trans (by norm_num)), ?_⟩, hn⟩
    rintro (h | h) <;> have h0 := hzero p (by rw [h]; simp) <;> rw [h] at h0 <;> simp at h0 <;>
      linarith [hR p.2]
  have hend : ρ * C c = -3 / 4 ∧ ρ * S c = η := by
    have h1 : (1 + c ^ 2) * (ρ - 3 / 4) = 2 * ρ := by
      refine mul_right_cancel₀ (show ρ - 3 / 4 ≠ 0 by linarith) ?_
      linear_combination (c * (ρ - 3 / 4) + η) * hcη - hρ2
    constructor
    · simp only [C]
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      refine mul_right_cancel₀ (show ρ - 3 / 4 ≠ 0 by linarith) ?_
      linear_combination -(ρ - 3 / 4) * h1
    · simp only [S]
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      refine mul_right_cancel₀ (show ρ - 3 / 4 ≠ 0 by linarith) ?_
      linear_combination 2 * ρ * hcη - η * h1
  have hnorm : ∀ z : ℂ, z.re = 0 → z.im ^ 2 = η ^ 2 → ‖z‖ = η := fun z h1 h2 => by
    refine (sq_eq_sq₀ (norm_nonneg _) hη.le).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, h1, ← sq z.im, h2]
    ring
  have hR0 : R 0 = ρ := by simp [R]
  have hCn : C (-c) = C c := by simp [C]
  have hSn : S (-c) = -S c := by simp [S, neg_div]
  have hV1 : V 1 = -c := by simp only [V]; ring
  have hV2 : V 2 = c := by simp only [V]; ring
  refine ⟨Φ, ?_, ?_, hdom, fun x => ⟨(hdom _).1, fun h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hC : Continuous C := Continuous.div (by fun_prop) (by fun_prop) fun v => by positivity
    have hS : Continuous S := Continuous.div (by fun_prop) (by fun_prop) fun v => by positivity
    fun_prop
  · intro p p' h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [hre, hre, add_right_inj] at h1
    rw [him, him] at h2
    obtain ⟨hRR, hV⟩ := eq_of_halfAngle (v := V p.1) (w := V p'.1)
      (by linarith [hR p.2]) (by linarith [hR p'.2]) h1 h2
    exact Prod.ext (by simp only [V] at hV; linarith [mul_left_cancel₀ hc0.ne' hV])
      (Real.arctan_injective (by simp only [R] at hRR; linarith))
  · rw [hzero _ h, hR0]
    exact ⟨by linarith, by linarith⟩
  · refine hnorm _ ?_ ?_
    · rw [hre, hR0, hV1, hCn, hend.1]; norm_num
    · rw [him, hR0, hV1, hSn, mul_neg, hend.2, neg_sq]
  · refine hnorm _ ?_ ?_
    · rw [hre, hR0, hV2, hend.1]; norm_num
    · rw [him, hR0, hV2, hend.2]
  · rw [him, hR0, hV1, hSn, mul_neg, hend.2]; linarith
  · rw [him, hR0, hV2, hend.2]; exact hη

/-- **The band round an end.** From every circle about the end `i` a band of the pants returns to
it, its middle arc crossing the real line only opposite to `i`, between the half planes. -/
theorem exists_pantsArc (i : Fin 3) (u : ℝ) :
    ∃ Φ : ℝ × ℝ → ℂ, Continuous Φ ∧ Injective Φ ∧ (∀ p, Φ p ∈ domain) ∧
      (∀ x, Φ (x, 0) ∈ slitDomain i) ∧ (∃ χ, Φ (1, 0) = ring i u χ) ∧
      (∃ χ, Φ (2, 0) = ring i u χ) ∧
      ((Φ (1, 0)).im < 0 ∧ 0 < (Φ (2, 0)).im ∨ 0 < (Φ (1, 0)).im ∧ (Φ (2, 0)).im < 0) := by
  obtain ⟨Φ₀, hc₀, hi₀, hd₀, hs₀, hn₀, hn₀', hsgn₀⟩ := exists_pantsArc_outer u
  obtain ⟨Φ, hc, hi, hd, hs, hn, hn', hsgn⟩ := exists_pantsArc_inner u
  fin_cases i
  · exact ⟨Φ₀, hc₀, hi₀, hd₀, hs₀, exists_eq_ring 0 u (by simpa [ringCentre, ringRadius] using hn₀),
      exists_eq_ring 0 u (by simpa [ringCentre, ringRadius] using hn₀'), Or.inl hsgn₀⟩
  · exact ⟨Φ, hc, hi, fun p => (hd p).1, hs, exists_eq_ring 1 u (by simpa [ringCentre, ringRadius] using hn),
      exists_eq_ring 1 u (by simpa [ringCentre, ringRadius] using hn'), Or.inl hsgn⟩
  · -- the reflection that exchanges the inner ends
    have hdom : ∀ p, ((3 / 4 : ℝ) : ℂ) - Φ p ∈ domain := fun p => by
      refine ⟨mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt ?_), ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        linarith [(hd p).2]
      · rintro (h | h)
        · exact (hd p).1.2 (Or.inr (sub_eq_zero.1 h).symm)
        · exact (hd p).1.2 (Or.inl (sub_eq_self.1 h))
    have hend : ∀ p, ‖Φ p‖ = innerRadius u →
        ∃ χ, ((3 / 4 : ℝ) : ℂ) - Φ p = ring 2 u χ := fun p h =>
      exists_eq_ring 2 u (by simpa [ringCentre, ringRadius] using h)
    refine ⟨fun p => ((3 / 4 : ℝ) : ℂ) - Φ p, continuous_const.sub hc,
      sub_right_injective.comp hi, hdom, fun x => ⟨hdom _, fun h => ?_⟩, hend _ hn, hend _ hn',
      Or.inr (by simpa using hsgn)⟩
    have h1 := (hs x).2 (by simpa using h)
    simp only [segment, Fin.reduceFinMk, Matrix.cons_val, mem_Ioo] at h1 ⊢
    simp only [Complex.sub_re, Complex.ofReal_re]
    constructor <;> linarith [h1.1, h1.2]

end Manifold3.SeifertBlocks

end
