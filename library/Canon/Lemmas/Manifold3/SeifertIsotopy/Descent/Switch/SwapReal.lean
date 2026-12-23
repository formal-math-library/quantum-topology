/-
The real axis of the pants under a swap of two ends.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.PlaneSwap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.SideSet

/-!
# The intervals of the real axis under a swap

A bijection of the pants that commutes with conjugation permutes the three intervals of the real
axis. If deep in the ends it exchanges the circles of the ends `0` and `i`, it carries the
interval between the two holes to the one between the outer end and the hole it fixes.

## Main results

* `Manifold3.SeifertBlocks.swap_middle_interval_iff`
-/

open Set Function Topology
open scoped Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The points of the circles about the ends on the real axis. -/
theorem ring_int_mul_pi (v : ℝ) (k : ℤ) :
    ring 0 v (k * π) = (((-1 : ℝ) ^ k * outerRadius v : ℝ) : ℂ) ∧
      ring 1 v (k * π) = (((-1 : ℝ) ^ k * innerRadius v : ℝ) : ℂ) ∧
      ring 2 v (k * π) = ((3 / 4 + (-1 : ℝ) ^ k * innerRadius v : ℝ) : ℂ) := by
  have h1 : Complex.exp (((k * π : ℝ) : ℂ) * Complex.I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Real.cos_int_mul_pi]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, Real.sin_int_mul_pi]
  have h2 : Complex.exp (-((k * π : ℝ) : ℂ) * Complex.I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [neg_mul, Complex.exp_neg, h1, ← Complex.ofReal_inv, ← inv_zpow, inv_neg, inv_one]
  refine ⟨?_, ?_, ?_⟩
  · show (outerRadius v : ℂ) * _ = _
    rw [h1]
    push_cast
    ring
  · show (innerRadius v : ℂ) * _ = _
    rw [h2]
    push_cast
    ring
  · show _ + (innerRadius v : ℂ) * _ = _
    rw [h2]
    push_cast
    ring

/-- **The interval between the holes under a swap.** -/
theorem swap_middle_interval_iff {σ : ℂ → ℂ} {i : Fin 3} (hi : i ≠ 0) {u₀ : ℝ} {s : Fin 3 → ℤ}
    (hσ : ContinuousOn σ domain) (hσb : BijOn σ domain domain)
    (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
    (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π))
    {z : ℂ} (hz : z ∈ domain) :
    (z.im = 0 ∧ 0 < z.re ∧ z.re < 3 / 4) ↔
      ((σ z).im = 0 ∧ (if i = 1 then 3 / 4 < (σ z).re else (σ z).re < 0)) := by
  classical
  have haxis : ∀ w ∈ domain, (σ w).im = 0 ↔ w.im = 0 := fun w hw => by
    rw [← Complex.conj_eq_iff_im, ← Complex.conj_eq_iff_im, ← hσc w hw]
    exact hσb.injOn.eq_iff (conj_mem_domain hw) hw
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ domain ↔ |x| < 4 ∧ x ≠ 0 ∧ x ≠ 3 / 4 := fun x => by
    simp only [domain, mem_sdiff, mem_ball_zero_iff, mem_insert_iff, mem_singleton_iff, not_or,
      Complex.ofReal_eq_zero, Complex.ofReal_inj, Complex.norm_real, Real.norm_eq_abs]
  set f : ℝ → ℝ := fun x => (σ x).re
  have hf : ∀ x : ℝ, (x : ℂ) ∈ domain → σ x = (f x : ℂ) := fun x hx =>
    Complex.ext rfl (by simp [(haxis _ hx).2 (by simp)])
  have hne : ∀ x : ℝ, (x : ℂ) ∈ domain → f x ≠ 0 ∧ f x ≠ 3 / 4 := fun x hx => by
    have h := hσb.mapsTo hx
    rw [hf x hx, hmem] at h
    exact h.2
  -- points of one interval go to one interval
  have key : ∀ x y : ℝ, (x : ℂ) ∈ domain → (y : ℂ) ∈ domain → (x < 0 ↔ y < 0) →
      (3 / 4 < x ↔ 3 / 4 < y) → (f x < 0 ↔ f y < 0) ∧ (3 / 4 < f x ↔ 3 / 4 < f y) := by
    intro x y hx hy h0 h1
    have hsub : ∀ t ∈ uIcc x y, (t : ℂ) ∈ domain := fun t ht => by
      obtain ⟨ax, bx, cx⟩ := (hmem x).1 hx
      obtain ⟨ay, by', cy⟩ := (hmem y).1 hy
      rw [abs_lt] at ax ay
      rw [hmem, abs_lt]
      rw [mem_uIcc] at ht
      rcases lt_or_ge x 0 with hx0 | hx0
      · have := h0.1 hx0
        exact ⟨⟨by rcases ht with h | h <;> linarith [h.1, h.2],
          by rcases ht with h | h <;> linarith [h.1, h.2]⟩,
          by rcases ht with h | h <;> intro e <;> linarith [h.1, h.2],
          by rcases ht with h | h <;> intro e <;> linarith [h.1, h.2]⟩
      have hy0 : 0 < y := lt_of_le_of_ne (not_lt.1 (mt h0.2 hx0.not_gt)) (Ne.symm by')
      have hx0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm bx)
      rcases lt_or_ge (3 / 4) x with hx1 | hx1
      · have := h1.1 hx1
        exact ⟨⟨by rcases ht with h | h <;> linarith [h.1, h.2],
          by rcases ht with h | h <;> linarith [h.1, h.2]⟩,
          by rcases ht with h | h <;> intro e <;> linarith [h.1, h.2],
          by rcases ht with h | h <;> intro e <;> linarith [h.1, h.2]⟩
      · have hy1 : y < 3 / 4 := lt_of_le_of_ne (not_lt.1 (mt h1.2 hx1.not_gt)) cy
        have hx1' : x < 3 / 4 := lt_of_le_of_ne hx1 cx
        exact ⟨⟨by rcases ht with h | h <;> linarith [h.1, h.2],
          by rcases ht with h | h <;> linarith [h.1, h.2]⟩,
          by rcases ht with h | h <;> intro e <;> linarith [h.1, h.2],
          by rcases ht with h | h <;> intro e <;> linarith [h.1, h.2]⟩
    have hfc : ContinuousOn f (uIcc x y) := Complex.continuous_re.comp_continuousOn
      (hσ.comp Complex.continuous_ofReal.continuousOn hsub)
    have hno : ∀ c : ℝ, c = 0 ∨ c = 3 / 4 → (f x < c ↔ f y < c) := fun c hc => by
      have hnot : c ∉ uIcc (f x) (f y) := fun h => by
        obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc hfc h
        rcases hc with rfl | rfl
        exacts [(hne t (hsub t ht)).1 htc, (hne t (hsub t ht)).2 htc]
      rw [mem_uIcc] at hnot
      push Not at hnot
      constructor <;> intro hh <;> by_contra hge <;> push Not at hge
      · linarith [hnot.1 hh.le]
      · linarith [hnot.2 hh.le]
    refine ⟨hno 0 (Or.inl rfl), ?_⟩
    have h := hno (3 / 4) (Or.inr rfl)
    constructor <;> intro hh <;> by_contra hge <;> push Not at hge
    · linarith [h.2 (lt_of_le_of_ne hge (hne y hy).2)]
    · linarith [h.1 (lt_of_le_of_ne hge (hne x hx).2)]
  -- deep in the ends
  set v := min u₀ (-4) with hv
  obtain ⟨hr, hR⟩ := radii_of_le (show v ≤ -2 by linarith [min_le_right u₀ (-4)])
  have hr0 := (innerRadius_mem v).1
  have hval : ∀ (j : Fin 3) (k : ℤ), ∃ k' : ℤ,
      f ((ring j v (k * π)).re) = (ring (Equiv.swap 0 i j) v (k' * π)).re ∧
      ((ring j v (k * π)).re : ℂ) ∈ domain := fun j k => by
    obtain ⟨e0, e1, e2⟩ := ring_int_mul_pi v k
    have hreal : ((ring j v (k * π)).re : ℂ) = ring j v (k * π) := by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · rw [e0, Complex.ofReal_re]
      · rw [e1, Complex.ofReal_re]
      · rw [e2, Complex.ofReal_re]
    refine ⟨k + s j, ?_, by rw [hreal]; exact ring_mem_domain _ _ _⟩
    show (σ _).re = _
    rw [hreal, hσr j v (min_le_left _ _)]
    push_cast
    ring_nf
  have hsign : ∀ k : ℤ, (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := fun k =>
    (Int.even_or_odd k).imp Even.neg_one_zpow Odd.neg_one_zpow
  -- where the three intervals go
  obtain ⟨a, ha, hpa⟩ := hval 0 1
  obtain ⟨b, hb, hpb⟩ := hval 1 1
  obtain ⟨c, hc, hpc⟩ := hval 1 0
  obtain ⟨d, hd, hpd⟩ := hval 2 1
  obtain ⟨g, hg, hpg⟩ := hval 2 0
  obtain ⟨e, he, hpe⟩ := hval 0 0
  simp only [(ring_int_mul_pi v 1).1, (ring_int_mul_pi v 1).2.1, (ring_int_mul_pi v 1).2.2,
    (ring_int_mul_pi v 0).1, (ring_int_mul_pi v 0).2.1, (ring_int_mul_pi v 0).2.2,
    zpow_one, zpow_zero, Complex.ofReal_re, neg_one_mul, one_mul]
    at ha hb hc hd hg he hpa hpb hpc hpd hpg hpe
  have hneg := key _ _ hpa hpb (iff_of_true (by linarith) (by linarith))
    (iff_of_false (by linarith) (by linarith))
  have hmid := key _ _ hpc hpd (iff_of_false (by linarith) (by linarith))
    (iff_of_false (by linarith) (by linarith))
  have hpos := key _ _ hpg hpe (iff_of_false (by linarith) (by linarith))
    (iff_of_true (by linarith) (by linarith))
  rw [ha, hb] at hneg
  rw [hc, hd] at hmid
  rw [hg, he] at hpos
  by_cases hzi : z.im = 0
  swap
  · exact iff_of_false (fun h => hzi h.1) fun h => hzi ((haxis z hz).1 h.1)
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [hzi])⟩
  obtain ⟨hx4, hx0, hx1⟩ := (hmem x).1 hz
  rw [abs_lt] at hx4
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, (haxis _ hz).2 (Complex.ofReal_im x)]
  show _ ↔ if i = 1 then 3 / 4 < f x else f x < 0
  obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, (ring_int_mul_pi v _).1,
      (ring_int_mul_pi v _).2.1, (ring_int_mul_pi v _).2.2, Complex.ofReal_re] at ha hb hc hd hg he hneg hmid hpos
    simp only [if_true]
    rcases lt_trichotomy x 0 with h0 | h0 | h0
    · have k0 := key x _ hz hpb (iff_of_true h0 (by linarith))
        (iff_of_false (by linarith) (by linarith))
      rw [hb] at k0
      refine iff_of_false (by simp [h0.le]) fun h => ?_
      have := hneg.2.2 (k0.2.1 h)
      rcases hsign a with e' | e' <;> simp only [e'] at this <;> linarith
    · exact absurd h0 hx0
    rcases lt_trichotomy x (3 / 4) with h1 | h1 | h1
    · have k0 := key x _ hz hpc (iff_of_false (by linarith) (by linarith))
        (iff_of_false (by linarith) (by linarith))
      rw [hc] at k0
      refine iff_of_true ⟨h0, h1⟩ (k0.2.2 ?_)
      rcases hsign c with e' | e' <;> simp only [e'] at hmid ⊢
      · linarith
      · exfalso
        have := hmid.1.1 (by linarith)
        rcases hsign d with e'' | e'' <;> simp only [e''] at this <;> linarith
    · exact absurd h1 hx1
    · have k0 := key x _ hz hpe (iff_of_false (by linarith) (by linarith))
        (iff_of_true h1 (by linarith))
      rw [he] at k0
      refine iff_of_false (fun h => by linarith [h.2]) fun h => ?_
      have := k0.2.1 h
      rcases hsign e with e' | e' <;> simp only [e'] at this <;> linarith
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide, (ring_int_mul_pi v _).1,
      (ring_int_mul_pi v _).2.1, (ring_int_mul_pi v _).2.2, Complex.ofReal_re] at ha hb hc hd hg he hneg hmid hpos
    simp only [show ((2 : Fin 3) = 1) = False from eq_false (by decide), if_false]
    rcases lt_trichotomy x 0 with h0 | h0 | h0
    · have k0 := key x _ hz hpa (iff_of_true h0 (by linarith))
        (iff_of_false (by linarith) (by linarith))
      rw [ha] at k0
      refine iff_of_false (by simp [h0.le]) fun h => ?_
      have := k0.1.1 h
      rcases hsign a with e' | e' <;> simp only [e'] at this <;> linarith
    · exact absurd h0 hx0
    rcases lt_trichotomy x (3 / 4) with h1 | h1 | h1
    · have k0 := key x _ hz hpd (iff_of_false (by linarith) (by linarith))
        (iff_of_false (by linarith) (by linarith))
      rw [hd] at k0
      refine iff_of_true ⟨h0, h1⟩ (k0.1.2 ?_)
      rcases hsign d with e' | e' <;> simp only [e'] at hmid ⊢
      · exfalso
        have := hmid.2.2 (by linarith)
        rcases hsign c with e'' | e'' <;> simp only [e''] at this <;> linarith
      · linarith
    · exact absurd h1 hx1
    · have k0 := key x _ hz hpe (iff_of_false (by linarith) (by linarith))
        (iff_of_true h1 (by linarith))
      rw [he] at k0
      refine iff_of_false (fun h => by linarith [h.2]) fun h => ?_
      have := k0.1.1 h
      rcases hsign e with e' | e' <;> simp only [e'] at this <;> linarith

end Manifold3.SeifertBlocks

end
