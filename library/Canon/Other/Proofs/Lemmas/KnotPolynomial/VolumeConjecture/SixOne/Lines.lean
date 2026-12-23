import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Potential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.RealBounds

/-!
# The potential of `6₁` along imaginary lines through real points

Moving a real point of the parallelogram `63/100 ≤ x ≤ 91/100`, `|y - x/2| ≤ 39/125` along
`(0, ±h i)` or `(±h, ±h/2) i` raises the real part of the potential more slowly than `2π h`, and at
`h = 1/10`, respectively `h = 7/100`, by so much less that it drops below `0.501`. This turns the
sums over the two indices into integrals.

## Main results

* `Canon.SixOne.re_potential_vert_snd_le`, `Canon.SixOne.re_potential_vert_fst_le`
-/

noncomputable section

open Complex Set

namespace Canon.SixOne

open FiveTwo (curvature curvature_one_sub curvature_neg curvature_le curvature_nonneg)

variable {x y h : ℝ}

/-- The real points considered. -/
def InBox (x y : ℝ) : Prop :=
  x ∈ Icc (63 / 100 : ℝ) (91 / 100) ∧ |y - x / 2| ≤ 39 / 125

/-- A point of the box lies in the triangle. -/
theorem InBox.bounds (hb : InBox x y) :
    3 / 1000 ≤ y ∧ 3 / 1000 ≤ x - y ∧ y ≤ 767 / 1000 ∧ x - y ≤ 767 / 1000 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Linear growth from a bound of the derivative. -/
theorem le_add_mul_of_deriv_le {f f' : ℝ → ℝ} {M K T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 T, f' t ≤ M + K * t) :
    f T ≤ f 0 + M * T + K * T ^ 2 / 2 := by
  have hd : ∀ t, HasDerivAt (fun t => f t - (M * t + K * t ^ 2 / 2)) (f' t - (M + K * t)) t :=
    fun t => by
      refine ((hf t).sub (((hasDerivAt_id t).const_mul M).add
        (((hasDerivAt_pow 2 t).const_mul K).div_const 2))).congr_deriv ?_
      simp
      ring
  have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => sub_nonpos.2 (hb t (interior_subset ht))) (left_mem_Icc.2 hT)
    (right_mem_Icc.2 hT) hT
  simp at this
  linarith

/-- The derivative of the real part of the potential along an imaginary line. -/
theorem hasDerivAt_re_potential_imag (hy : 0 < y) (hyx : y < x) (hx : x < 1) (a b t : ℝ) :
    HasDerivAt (fun t : ℝ => (potential (x + (t * a : ℝ) * I) (y + (t * b : ℝ) * I)).re)
      (a * (-3 * argTerm x (t * a) + argTerm (x - y) (t * a - t * b) +
          Real.pi * (2 * x - 1 + 2 * y)) +
        b * (argTerm y (t * b) - argTerm (x - y) (t * a - t * b) + 2 * Real.pi * (x - 1))) t := by
  rw [← re_deriv_imag hy hyx hx]
  have e : ∀ (u r : ℝ) (v : ℂ), v + ((u * r : ℝ) : ℂ) * I = v + (u : ℂ) * (r * I) := fun u r v => by
    push_cast; ring
  have hd : ((x : ℂ) + t * (a * I), (y : ℂ) + t * (b * I)) ∈ domain := by
    simpa [domain] using ⟨hy, hyx, hx⟩
  simp only [e]
  exact hasDerivAt_re_potential hd

/-- The argument at a real point differs from nearby ones by the curvature bound. -/
theorem abs_argTerm_sub_le {a : ℝ} (ha : 1 / 2 < a) (ha' : a < 1) (b : ℝ) :
    |argTerm a b - Real.pi * (a - 1 / 2)| ≤ |b| / (1 - a) := by
  have ha0 : 0 < a := by linarith
  have hc : ∀ t, ‖curvature a t‖ ≤ 1 / (1 - a) := fun t => by
    have h1 := curvature_le (x := 1 - a) (by linarith) (by linarith) (-t)
    have h2 := curvature_nonneg (x := 1 - a) (by linarith) (by linarith) (-t)
    rw [curvature_one_sub, curvature_neg] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := argTerm a)
    (f' := curvature a) (s := univ) (x := 0) (y := b)
    (fun t _ => (hasDerivAt_argTerm ha0 ha' t).hasDerivWithinAt) (fun t _ => hc t) convex_univ
    (mem_univ _) (mem_univ _)
  rw [argTerm_zero ha0 ha', Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  exact h.trans (le_of_eq (by ring))

/-- The real part of the potential on a real point of the box. -/
theorem re_potential_box (hb : InBox x y) : (potential x y).re = realValue x (y - x / 2) := by
  obtain ⟨h1, h2, -, -⟩ := hb.bounds
  rw [re_potential_real (by linarith) (by linarith) (by linarith [hb.1.2]), realValue]
  ring_nf

/-- Along `(0, ±h i)` the real part grows more slowly than `2π |h|`, and by little at `|h| = 1/10`. -/
theorem re_potential_vert_snd_le (hb : InBox x y) (hh : |h| ≤ 1 / 10) :
    (potential x (y + h * I)).re - 2 * Real.pi * |h| ≤ realValue x (y - x / 2) ∧
      (|h| = 1 / 10 → (potential x (y + h * I)).re - 2 * Real.pi * |h| ≤ 501 / 1000) := by
  obtain ⟨hy, hz, hy', hz'⟩ := hb.bounds
  obtain ⟨hx1, hx2⟩ := hb.1
  obtain ⟨hw1, hw2⟩ := abs_le.1 hb.2
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hf := re_potential_box hb
  have hmax := realValue_le_max (w := y - x / 2) hx1 (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  -- the bound `M` of the rate of change, for either sign
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) (1 / 10),
      σ * (argTerm y (t * σ) - argTerm (x - y) (-(t * σ)) + 2 * Real.pi * (x - 1)) ≤ M) →
      ∀ t ∈ Icc (0 : ℝ) (1 / 10),
        (potential x (y + (t * σ : ℝ) * I)).re ≤ realValue x (y - x / 2) + M * t := by
    intro σ hσ M hM t ht
    have := le_add_mul_of_deriv_le (M := M) (K := 0) ht.1
      (hasDerivAt_re_potential_imag (x := x) (y := y) (by linarith) (by linarith) (by linarith) 0 σ)
      fun u hu => by
        have := hM u ⟨hu.1, hu.2.trans ht.2⟩
        simpa using this
    simpa [hf] using this
  rcases le_total 0 h with hpos | hneg
  · rw [abs_of_nonneg hpos] at hh ⊢
    have hM := key 1 (Or.inl rfl) (Real.pi * (81 / 100)) (fun t ht => ?_) h ⟨hpos, hh⟩
    · rw [mul_one] at hM
      refine ⟨?_, fun e => ?_⟩
      · linarith [mul_nonneg hpi.le hpos]
      · subst e
        linarith
    obtain ⟨-, h1⟩ := argTerm_mem_of_nonneg (a := y) (b := t) (by linarith) (by linarith) ht.1
    obtain ⟨h2, -⟩ := argTerm_mem_of_nonpos (a := x - y) (b := -t) (by linarith) (by linarith)
      (neg_nonpos.2 ht.1)
    rcases le_total y (1 / 2) with c | c <;> rcases le_total (x - y) (1 / 2) with d | d <;>
      first
        | rw [max_eq_left (by linarith)] at h1
        | rw [max_eq_right (by linarith)] at h1
    all_goals
      first
        | rw [min_eq_left (by linarith)] at h2
        | rw [min_eq_right (by linarith)] at h2
    all_goals
      simp only [mul_one, one_mul]
      nlinarith
  · rw [abs_of_nonpos hneg] at hh ⊢
    -- `g` is the gain of the rate against `2π`, in units of `π`
    have hdown : ∀ g : ℝ, (∀ t ∈ Icc (0 : ℝ) (1 / 10),
        -(argTerm y (-t) - argTerm (x - y) t + 2 * Real.pi * (x - 1)) ≤ Real.pi * (2 - g)) →
        (potential x (y + h * I)).re - 2 * Real.pi * -h ≤
          realValue x (y - x / 2) - Real.pi * g * -h := by
      intro g hg
      have hM := key (-1) (Or.inr rfl) (Real.pi * (2 - g))
        (fun t ht => by simpa using hg t ht) (-h) ⟨by linarith, hh⟩
      rw [mul_neg_one, neg_neg] at hM
      linarith
    have harg : ∀ t ∈ Icc (0 : ℝ) (1 / 10),
        Real.pi * min (2 * y - 1) (y - 1 / 2) ≤ argTerm y (-t) ∧
          argTerm (x - y) t ≤ Real.pi * max 0 (x - y - 1 / 2) := fun t ht =>
      ⟨(argTerm_mem_of_nonpos (by linarith) (by linarith) (neg_nonpos.2 ht.1)).1,
        (argTerm_mem_of_nonneg (by linarith) (by linarith) ht.1).2⟩
    obtain ⟨g, hg0, hg, hgain⟩ : ∃ g : ℝ, 0 ≤ g ∧ (∀ t ∈ Icc (0 : ℝ) (1 / 10),
        -(argTerm y (-t) - argTerm (x - y) t + 2 * Real.pi * (x - 1)) ≤ Real.pi * (2 - g)) ∧
        realValue x (y - x / 2) ≤ 501 / 1000 + Real.pi * g / 10 := by
      rcases le_total (1 / 2) y with c | c
      · refine ⟨2 * x + y - 1 / 2, by linarith, fun t ht => ?_, by nlinarith⟩
        obtain ⟨h1, h2⟩ := harg t ht
        rw [min_eq_right (by linarith)] at h1
        rw [max_eq_left (by linarith)] at h2
        linarith
      rcases le_total (x - y) (1 / 2) with d | d
      · refine ⟨2 * x + 2 * y - 1, by linarith, fun t ht => ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := harg t ht
          rw [min_eq_left (by linarith)] at h1
          rw [max_eq_left (by linarith)] at h2
          linarith
        · rcases le_total x (67 / 100) with e | e
          · have := realValue_le_of_le (w := y - x / 2) (by linarith) e
              (abs_le.2 ⟨by linarith, by linarith⟩)
            nlinarith
          · nlinarith
      · refine ⟨3 * y + x - 1 / 2, by linarith, fun t ht => ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := harg t ht
          rw [min_eq_left (by linarith)] at h1
          rw [max_eq_right (by linarith)] at h2
          linarith
        · rcases le_total x (67 / 100) with e | e
          · have := realValue_le_of_le (w := y - x / 2) (by linarith) e
              (abs_le.2 ⟨by linarith, by linarith⟩)
            nlinarith
          rcases le_total y (7 / 100) with f | f
          · have := realValue_corner_le (x := x) (w := y - x / 2) (by linarith) (by linarith)
              (by rw [abs_of_nonpos (by linarith)]; linarith)
              (abs_le.2 ⟨by linarith, by linarith⟩)
            nlinarith
          · nlinarith
    refine ⟨?_, fun e => ?_⟩
    · linarith [hdown g hg, mul_nonneg (mul_nonneg hpi.le hg0) (neg_nonneg.2 hneg)]
    · have := hdown g hg
      rw [e] at this ⊢
      linarith

/-- Along `±(h, h/2) i` the real part grows more slowly than `2π |h|`, and by little at
`|h| = 7/100`. -/
theorem re_potential_vert_fst_le (hb : InBox x y) (hh : |h| ≤ 7 / 100) :
    (potential (x + h * I) (y + (h / 2 : ℝ) * I)).re - 2 * Real.pi * |h| ≤
        realValue x (y - x / 2) ∧
      (|h| = 7 / 100 → (potential (x + h * I) (y + (h / 2 : ℝ) * I)).re - 2 * Real.pi * |h| ≤
        501 / 1000) := by
  obtain ⟨hy, hz, hy', hz'⟩ := hb.bounds
  obtain ⟨hx1, hx2⟩ := hb.1
  obtain ⟨hw1, hw2⟩ := abs_le.1 hb.2
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hf := re_potential_box hb
  have hmax := realValue_le_max (w := y - x / 2) hx1 (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨k, hk, hk', hgain⟩ : ∃ k : ℝ, 1 / (1 - x) ≤ k ∧ k ≤ 112 / 10 ∧
      realValue x (y - x / 2) + 3 * k * (7 / 100) ^ 2 / 2 + Real.pi * (117 / 100) * (7 / 100) -
        2 * Real.pi * (7 / 100) ≤ 501 / 1000 := by
    rcases le_total x (22 / 25) with e | e
    · refine ⟨84 / 10, ?_, by norm_num, by linarith⟩
      rw [div_le_iff₀ (by linarith)]; linarith
    · have := realValue_le_of_ge (w := y - x / 2) e (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      refine ⟨112 / 10, ?_, le_rfl, by linarith⟩
      rw [div_le_iff₀ (by linarith)]; linarith
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (∀ t ∈ Icc (0 : ℝ) (7 / 100),
      σ * (-3 * Real.pi * (x - 1 / 2) + (argTerm y (t * (σ / 2)) + argTerm (x - y) (t * (σ / 2))) /
          2 +
        Real.pi * (3 * x - 2 + 2 * y)) ≤ Real.pi * (117 / 100)) →
      ∀ t ∈ Icc (0 : ℝ) (7 / 100),
        (potential (x + (t * σ : ℝ) * I) (y + (t * (σ / 2) : ℝ) * I)).re ≤
          realValue x (y - x / 2) + Real.pi * (117 / 100) * t + 3 * k * t ^ 2 / 2 := by
    intro σ hσ hM t ht
    have := le_add_mul_of_deriv_le (M := Real.pi * (117 / 100)) (K := 3 * k) ht.1
      (hasDerivAt_re_potential_imag (x := x) (y := y) (by linarith) (by linarith) (by linarith)
        σ (σ / 2))
      fun u hu => by
        have h1 := hM u ⟨hu.1, hu.2.trans ht.2⟩
        have h2 := abs_le.1 ((abs_argTerm_sub_le (a := x) (by linarith) (by linarith) (u * σ)).trans
          (show |u * σ| / (1 - x) ≤ k * u by
            rcases hσ with e | e <;> rw [e] <;>
              simp only [mul_one, mul_neg_one, abs_neg, abs_of_nonneg hu.1] <;>
              rw [div_eq_mul_one_div, mul_comm k] <;> exact mul_le_mul_of_nonneg_left hk hu.1))
        rw [show u * σ - u * (σ / 2) = u * (σ / 2) by ring]
        rcases hσ with e | e <;> subst e <;> linarith
    simpa [hf] using this
  have fin : ∀ t ∈ Icc (0 : ℝ) (7 / 100), ∀ u : ℝ,
      u ≤ realValue x (y - x / 2) + Real.pi * (117 / 100) * t + 3 * k * t ^ 2 / 2 →
      u - 2 * Real.pi * t ≤ realValue x (y - x / 2) ∧
        (t = 7 / 100 → u - 2 * Real.pi * t ≤ 501 / 1000) := by
    intro t ht u hu
    refine ⟨?_, fun e => by subst e; linarith⟩
    have : k * t ≤ 112 / 10 * (7 / 100) := mul_le_mul hk' ht.2 ht.1 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show 3 * (k * t) / 2 + Real.pi * (117 / 100) - 2 * Real.pi ≤
        0
      by linarith) ht.1
    linarith
  rcases le_total 0 h with hpos | hneg
  · rw [abs_of_nonneg hpos] at hh ⊢
    have hM := key 1 (Or.inl rfl) (fun t ht => ?_) h ⟨hpos, hh⟩
    · rw [mul_one, mul_one_div] at hM
      exact fin h ⟨hpos, hh⟩ _ hM
    obtain ⟨-, h1⟩ := argTerm_mem_of_nonneg (a := y) (b := t * (1 / 2)) (by linarith) (by linarith)
      (by linarith [ht.1])
    obtain ⟨-, h2⟩ := argTerm_mem_of_nonneg (a := x - y) (b := t * (1 / 2)) (by linarith)
      (by linarith) (by linarith [ht.1])
    rcases le_total y (1 / 2) with c | c <;> rcases le_total (x - y) (1 / 2) with d | d <;>
      first
        | rw [max_eq_left (by linarith)] at h1
        | rw [max_eq_right (by linarith)] at h1
    all_goals
      first
        | rw [max_eq_left (by linarith)] at h2
        | rw [max_eq_right (by linarith)] at h2
    all_goals
      linarith [mul_le_mul_of_nonneg_left hx1 hpi.le, mul_le_mul_of_nonneg_left hw1 hpi.le,
        mul_le_mul_of_nonneg_left hy hpi.le, mul_le_mul_of_nonneg_left hy' hpi.le,
        mul_le_mul_of_nonneg_left hz' hpi.le, mul_le_mul_of_nonneg_left c hpi.le,
        mul_le_mul_of_nonneg_left d hpi.le]
  · rw [abs_of_nonpos hneg] at hh ⊢
    have hM := key (-1) (Or.inr rfl) (fun t ht => ?_) (-h) ⟨by linarith, hh⟩
    · rw [show -h * -1 = h by ring, show -h * (-1 / 2) = h / 2 by ring] at hM
      exact fin (-h) ⟨by linarith, hh⟩ _ hM
    obtain ⟨h1, -⟩ := argTerm_mem_of_nonpos (a := y) (b := t * (-1 / 2)) (by linarith) (by linarith)
      (by linarith [ht.1])
    obtain ⟨h2, -⟩ := argTerm_mem_of_nonpos (a := x - y) (b := t * (-1 / 2)) (by linarith)
      (by linarith) (by linarith [ht.1])
    rcases le_total y (1 / 2) with c | c <;> rcases le_total (x - y) (1 / 2) with d | d <;>
      first
        | rw [min_eq_left (by linarith)] at h1
        | rw [min_eq_right (by linarith)] at h1
    all_goals
      first
        | rw [min_eq_left (by linarith)] at h2
        | rw [min_eq_right (by linarith)] at h2
    all_goals
      linarith [mul_le_mul_of_nonneg_left hx1 hpi.le, mul_le_mul_of_nonneg_left hw1 hpi.le,
        mul_le_mul_of_nonneg_left hy hpi.le, mul_le_mul_of_nonneg_left hy' hpi.le,
        mul_le_mul_of_nonneg_left hz' hpi.le, mul_le_mul_of_nonneg_left c hpi.le,
        mul_le_mul_of_nonneg_left d hpi.le]

end Canon.SixOne

end
