import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurledLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.SelfCrossingRelation
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightLink
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TurnedCurve

/-!
# A level circle across a knot that winds round once

In straight coordinates a knot that winds round the inner circle once and passes the angle zero,
or one half, around it once, vertically, meets the circle along that angle in one crossing. Beside
every link off the crossing the two smoothings of the crossing are the knot with one turn back and
one turn forth at that place.

## Main results

* `Canon.PretzelTwoThree.IsTransversal.straightClass_union_circle_eq`
* `Canon.PretzelTwoThree.IsGraph.isTransversal`
* `Canon.PretzelTwoThree.IsGraph.turn`, `Canon.PretzelTwoThree.IsGraph.turn_half`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

variable {n K κ : ℤ} {ε c θ θ₀ θ₁ δ s : ℝ} {b : ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ}

/-- The points of a window up to periods. -/
lemma mem_periodShifts_window {x y : ℝ × ℝ × ℝ} {a : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} :
    y ∈ periodShifts (windowPoint x a s δ '' (S ∩ Skein.modelBox)) ↔
      ∃ k l : ℤ, ∃ p ∈ S, (|p 0| < 1 ∧ |p 1| < 1 ∧ |p 2| < 1) ∧ y.1 + k = x.1 + a * s * p 0 ∧
        y.2.1 + l = x.2.1 + s * p 1 ∧ y.2.2 = x.2.2 + δ * p 2 := by
  constructor
  · rintro ⟨k, l, p, ⟨hpS, hp⟩, e⟩
    simp only [windowPoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
    exact ⟨k, l, p, hpS, ⟨hp 0, hp 1, hp 2⟩, e.1.symm, e.2.1.symm, e.2.2.symm⟩
  · rintro ⟨k, l, p, hpS, ⟨p0, p1, p2⟩, e1, e2, e3⟩
    exact ⟨k, l, p, ⟨hpS, fun i => by fin_cases i <;> assumption⟩,
      Prod.ext e1.symm (Prod.ext e2.symm (by simpa [windowPoint] using e3.symm))⟩

/-- The horizontal circle at the angle zero, pushed by `δ / 16` along the time at the crossing. -/
def bumpedCircle (δ s c θ t : ℝ) : ℝ × ℝ × ℝ := (t, 0, θ + δ * crossingBump s (t - c))

lemma mem_periodShifts_bumpedCircle {y : ℝ × ℝ × ℝ} :
    y ∈ periodShifts (range (bumpedCircle δ s c θ)) ↔
      ∃ l : ℤ, y.2.1 + l = 0 ∧ y.2.2 = θ + δ * crossingBump s (y.1 - c) := by
  constructor
  · rintro ⟨k, l, t, e⟩
    simp only [bumpedCircle, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    refine ⟨l, e2.symm, ?_⟩
    rw [← e3, e1, show y.1 + k - c = y.1 - c + k by ring, crossingBump_add_int]
  · rintro ⟨l, e2, e3⟩
    exact ⟨0, l, y.1, Prod.ext (by simp [bumpedCircle])
      (Prod.ext (by simp [bumpedCircle, e2]) (by simp [bumpedCircle, e3]))⟩

/-- Two numbers of one window round the integers differ by no whole turn. -/
lemma eq_of_abs_add_le (hε' : ε ≤ 1 / 8) {w : ℝ} {l l' : ℤ} (h : |w + l| ≤ ε)
    (h' : |w + l'| ≤ ε) : l = l' := by
  have h1 : |((l - l' : ℤ) : ℝ)| < 1 := by
    rw [show ((l - l' : ℤ) : ℝ) = (w + l) - (w + l') by push_cast; ring]
    linarith [abs_sub (w + (l : ℝ)) (w + l')]
  rw [← Int.cast_abs] at h1
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h1))

lemma exists_intCast_eq_mul_iff (hκ : κ = 1 ∨ κ = -1) {P : ℝ → Prop} :
    (∃ k : ℤ, P k) ↔ ∃ k : ℤ, P ((κ : ℝ) * k) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨κ * k, ?_⟩
    rcases hκ with rfl | rfl <;> simpa using hk
  · rintro ⟨k, hk⟩
    exact ⟨κ * k, by simpa using hk⟩

/-- A point of the band lies in the window up to periods. -/
lemma mem_window_of_band (hs : 0 < s) (hsε : s ≤ ε) (hε' : ε ≤ 1 / 8) (hκ : κ = 1 ∨ κ = -1)
    (hδ : δ ≠ 0) {y : ℝ × ℝ × ℝ} {l : ℤ} (hl : |y.2.1 + l| ≤ ε)
    {S : Set (EuclideanSpace ℝ (Fin 3))} :
    y ∈ periodShifts (windowPoint (c, 0, θ) κ s δ '' (S ∩ Skein.modelBox)) ↔
      ∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧ |y.2.1 + l| < s ∧ |y.2.2 - θ| < |δ| ∧
        WithLp.toLp 2 ![((κ : ℝ) * (y.1 - c) + k) / s, (y.2.1 + l) / s, (y.2.2 - θ) / δ] ∈ S := by
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hdiv : ∀ a : ℝ, |a / s| < 1 ↔ |a| < s := fun a => by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
  rw [mem_periodShifts_window]
  constructor
  · rintro ⟨k', l', p, hp, ⟨p0, p1, p2⟩, e1, e2, e3⟩
    simp only [zero_add] at e2
    have hl' : |y.2.1 + l'| < s := by
      rw [e2, abs_mul, abs_of_pos hs]
      exact mul_lt_of_lt_one_right hs p1
    obtain rfl := eq_of_abs_add_le hε' hl (hl'.le.trans hsε)
    have h1 : (κ : ℝ) * (y.1 - c) + ((κ * k' : ℤ) : ℝ) = s * p 0 := by
      push_cast
      linear_combination (κ : ℝ) * e1 + s * p 0 * hκ2
    refine ⟨κ * k', ?_, hl', ?_, ?_⟩
    · rw [h1, abs_mul, abs_of_pos hs]
      exact mul_lt_of_lt_one_right hs p0
    · rw [e3, add_sub_cancel_left, abs_mul]
      exact mul_lt_of_lt_one_right (abs_pos.2 hδ) p2
    · convert hp using 1
      rw [h1, e2, e3, add_sub_cancel_left]
      ext i
      fin_cases i <;> simp [mul_div_cancel_left₀, hs.ne', hδ]
  · rintro ⟨k, hu, hw, ht, hp⟩
    refine ⟨κ * k, l, _, hp, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simpa using (hdiv _).2 hu
    · simpa using (hdiv _).2 hw
    · simpa [abs_div, div_lt_one (abs_pos.2 hδ)] using ht
    · simp only [Matrix.cons_val_zero]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ hs.ne']
      linear_combination -(y.1 - c) * hκ2
    · simp [mul_div_cancel₀, hs.ne']
    · simp [mul_div_cancel₀, hδ]

/-- The window up to periods does not depend on the direction along the inner circle. -/
lemma periodShifts_window_neg {a : ℝ} {x : ℝ × ℝ × ℝ}
    {S S' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p, WithLp.toLp 2 ![-(p 0), p 1, p 2] ∈ S' ↔ p ∈ S) :
    periodShifts (windowPoint x a s δ '' (S ∩ Skein.modelBox)) =
      periodShifts (windowPoint x (-a) s δ '' (S' ∩ Skein.modelBox)) := by
  have flip : ∀ p : EuclideanSpace ℝ (Fin 3),
      WithLp.toLp 2 ![-(WithLp.toLp 2 ![-(p 0), p 1, p 2] 0),
      WithLp.toLp 2 ![-(p 0), p 1, p 2] 1, WithLp.toLp 2 ![-(p 0), p 1, p 2] 2] = p := fun p => by
    ext i
    fin_cases i <;> simp
  ext y
  rw [mem_periodShifts_window, mem_periodShifts_window]
  constructor
  · rintro ⟨k, l, p, hp, ⟨p0, p1, p2⟩, e1, e2, e3⟩
    exact ⟨k, l, _, (h p).2 hp, by simp [p0, p1, p2], by simp [e1], by simp [e2], by simp [e3]⟩
  · rintro ⟨k, l, p, hp, ⟨p0, p1, p2⟩, e1, e2, e3⟩
    exact ⟨k, l, WithLp.toLp 2 ![-(p 0), p 1, p 2], (h _).1 (by rwa [flip p]), by simp [p0, p1, p2],
      by simp [e1], by simp [e2], by simp [e3]⟩

lemma crossingBump_of_far (hs : 0 < s) {t : ℝ} (h : ∀ k : ℤ, s ≤ |t + k|) :
    crossingBump s t = 0 := by
  refine Skein.bend_eq_zero ?_
  have := h (-⌊t + 1 / 2⌋)
  push_cast at this
  rw [← sub_eq_add_neg] at this
  rw [← sq_abs, abs_div, abs_of_pos hs, div_pow, le_div_iff₀ (by positivity)]
  nlinarith

variable (hb : IsTransversal K ε c θ b) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hκ : κ = 1 ∨ κ = -1)
  (hδ : δ ≠ 0)
include hε hε' hκ hδ hb

/-- In the band the two curves and the turned curve are the crossing and a smoothing inside the
window and agree outside it. -/
lemma periodShifts_window_facts :
    periodShifts (range b ∪ range (bumpedCircle δ (ε / 2) c θ)) =
        periodShifts (range b ∪ range (bumpedCircle δ (ε / 2) c θ)) \
            periodShifts (windowPoint (c, 0, θ) κ (ε / 2) δ '' Skein.modelBox) ∪
          periodShifts (windowPoint (c, 0, θ) κ (ε / 2) δ ''
            (Skein.crossingModel ∩ Skein.modelBox)) ∧
      periodShifts (range (turnedCurve κ ε
          (fun t => turnShare (ε / 2) (t + windowStep ε t)) b)) =
        periodShifts (range b ∪ range (bumpedCircle δ (ε / 2) c θ)) \
            periodShifts (windowPoint (c, 0, θ) κ (ε / 2) δ '' Skein.modelBox) ∪
          periodShifts (windowPoint (c, 0, θ) κ (ε / 2) δ ''
            (Skein.smoothingModelA ∩ Skein.modelBox)) := by
  set s := ε / 2 with hsdef
  have hs : 0 < s := by positivity
  have hsε : s ≤ ε := by linarith
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hf := isTurn_turnShare (ε := ε) hs (by linarith) hsε
  have hWbox : ∀ {y : ℝ × ℝ × ℝ} {l : ℤ}, |y.2.1 + l| ≤ ε →
      (y ∈ periodShifts (windowPoint (c, 0, θ) κ s δ '' Skein.modelBox) ↔
        (∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧ |y.2.1 + l| < s) ∧ |y.2.2 - θ| < |δ|) :=
    fun {y l} hl => by
    rw [← univ_inter (Skein.modelBox), mem_window_of_band hs hsε hε' hκ hδ hl]
    exact ⟨fun ⟨k, a, a', a'', _⟩ => ⟨⟨k, a, a'⟩, a''⟩,
      fun ⟨⟨k, a, a'⟩, a''⟩ => ⟨k, a, a', a'', trivial⟩⟩
  have outside : ∀ {y : ℝ × ℝ × ℝ}, (∀ l : ℤ, ε < |y.2.1 + l|) → ∀ S,
      y ∉ periodShifts (windowPoint (c, 0, θ) κ s δ '' (S ∩ Skein.modelBox)) :=
    fun {y} hy S hm => by
    obtain ⟨k, l, p, -, ⟨-, p1, -⟩, -, e2, -⟩ := mem_periodShifts_window.1 hm
    simp only [zero_add] at e2
    refine (hy l).not_ge ?_
    rw [e2, abs_mul, abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le p1.le).trans hsε
  -- in the band: the two curves
  have hX : ∀ {y : ℝ × ℝ × ℝ} {l : ℤ}, |y.2.1 + l| ≤ ε →
      (y ∈ periodShifts (range b ∪ range (bumpedCircle δ s c θ)) ↔
        y.2.2 = θ ∧ (∃ k : ℤ, (κ : ℝ) * (y.1 - c) + k = 0) ∨
          y.2.1 + l = 0 ∧ y.2.2 = θ + δ * crossingBump s (y.1 - c)) := fun {y l} hl => by
    rw [periodShifts_union, mem_union, mem_periodShifts_transversal hb hε,
      mem_periodShifts_bumpedCircle]
    have hband : ¬∀ l : ℤ, ε < |y.2.1 + l| := fun h => (h l).not_ge hl
    simp only [hband, false_and, false_or]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, fun h => ⟨l, h⟩⟩
    · rintro ⟨k, l', -, e1, e3⟩
      refine ⟨e3, κ * k, ?_⟩
      push_cast
      rw [← e1]
      ring
    · rintro ⟨e3, k, hk⟩
      refine ⟨κ * k, l, hl, ?_, e3⟩
      push_cast
      linear_combination (κ : ℝ) * hk - (y.1 - c) * hκ2
    · rintro ⟨l', e2, e3⟩
      obtain rfl := eq_of_abs_add_le hε' hl (by rw [e2, abs_zero]; exact hε.le)
      exact ⟨e2, e3⟩
  -- in the band: the turned curve
  have hA : ∀ {y : ℝ × ℝ × ℝ} {l : ℤ}, |y.2.1 + l| ≤ ε →
      (y ∈ periodShifts (range (turnedCurve κ ε (fun t => turnShare s (t + windowStep ε t)) b)) ↔
        y.2.2 = θ ∧
          ((∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧ |y.2.1 + l| < s ∧
              ((κ : ℝ) * (y.1 - c) + k) * (y.2.1 + l) = -(s ^ 2 * Skein.bend
                (((((κ : ℝ) * (y.1 - c) + k) + (y.2.1 + l)) / s) ^ 2))) ∨
            (¬∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧ |y.2.1 + l| < s) ∧
              ((∃ k : ℤ, (κ : ℝ) * (y.1 - c) + k = 0) ∨ y.2.1 + l = 0))) := fun {y l} hl => by
    have hband : ¬∀ l : ℤ, ε < |y.2.1 + l| := fun h => (h l).not_ge hl
    rw [mem_periodShifts_turnedCurve hb hf hε hε', ← exists_turnShare_iff (ε := ε) hs
      (by linarith) hε' hl]
    simp only [hband, false_and, false_or]
    constructor
    · rintro ⟨k, l', t, ht, e1, e2, e3⟩
      obtain rfl := eq_of_abs_add_le hε' hl (e2 ▸ hf.band t ht)
      refine ⟨e3, t + windowStep ε t, windowTime_mem ht, κ * k, ?_, e2⟩
      push_cast
      linear_combination (κ : ℝ) * e1 + turnShare s (t + windowStep ε t) * hκ2
    · rintro ⟨e3, x, hx, k, e1, e2⟩
      obtain ⟨t, ht, rfl⟩ := windowTime_mem_window hε hx
      refine ⟨κ * k, l, t, ht, ?_, e2, e3⟩
      push_cast
      linear_combination (κ : ℝ) * e1 - (y.1 - c) * hκ2
  -- the bump in the window and outside it
  have bump_in : ∀ {U : ℝ} {k : ℤ}, |(κ : ℝ) * U + k| < s →
      crossingBump s U = Skein.bend (((((κ : ℝ) * U + k)) / s) ^ 2) := fun {U k} h => by
    have hm : |U - ((-(κ * k) : ℤ) : ℝ)| = |(κ : ℝ) * U + k| := by
      push_cast
      rcases hκ with rfl | rfl
      · simp
      · push_cast; rw [← abs_neg]; ring_nf
    rw [crossingBump_eq hs (by linarith) (m := -(κ * k)) (by rw [hm]; linarith)]
    congr 1
    rw [← sq_abs, abs_div, hm, ← abs_div, sq_abs]
  have bump_out : ∀ {U : ℝ}, (∀ k : ℤ, s ≤ |(κ : ℝ) * U + k|) → crossingBump s U = 0 :=
    fun {U} h => crossingBump_of_far hs fun k => by
      have := h (κ * k)
      push_cast at this
      rwa [← mul_add, abs_mul, show |(κ : ℝ)| = 1 by rcases hκ with rfl | rfl <;> simp,
        one_mul] at this
  have small : ∀ U, |δ * crossingBump s U| < |δ| := fun U => by
    rw [abs_mul, abs_of_nonneg (crossingBump_mem s U).1]
    exact mul_lt_of_lt_one_right (abs_pos.2 hδ) (by linarith [(crossingBump_mem s U).2])
  refine ⟨ext fun y => ?_, ext fun y => ?_⟩
  · -- the crossing
    by_cases hy : ∀ l : ℤ, ε < |y.2.1 + l|
    · have h1 := outside hy univ
      rw [univ_inter] at h1
      simp [outside hy, h1]
    push Not at hy
    obtain ⟨l, hl⟩ := hy
    rw [mem_union, Set.mem_sdiff, hWbox hl, hX hl, mem_window_of_band hs hsε hε' hκ hδ hl]
    by_cases hbox : (∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧ |y.2.1 + l| < s) ∧
        |y.2.2 - θ| < |δ|
    · obtain ⟨⟨k, hk, hw⟩, ht⟩ := hbox
      have huniq : ∀ k' : ℤ, |(κ : ℝ) * (y.1 - c) + k'| < s → k' = k := fun k' h' =>
        eq_of_abs_add_le hε' (h'.le.trans hsε) (hk.le.trans hsε)
      constructor
      · intro h
        refine .inr ⟨k, hk, hw, ht, ?_⟩
        rcases h with ⟨e3, k', hk'⟩ | ⟨e2, e3⟩
        · obtain rfl := huniq k' (by rw [hk', abs_zero]; exact hs)
          exact .inr (by simp [hk', e3])
        · rw [bump_in hk] at e3
          exact .inl (by simp [e2, e3, hδ])
      · rintro (⟨-, h⟩ | ⟨k', hk', -, -, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩)
        · exact absurd ⟨⟨k, hk, hw⟩, ht⟩ h
        · simp [hs.ne'] at e1 e2
          refine .inr ⟨e1, ?_⟩
          rw [bump_in hk', div_eq_iff hδ] at *
          linarith
        · simp [hs.ne', hδ, sub_eq_zero] at e1 e2
          exact .inl ⟨e2, k', e1⟩
    · simp only [hbox, not_false_eq_true, and_true]
      refine ⟨.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨k, a, a', a'', -⟩
      exact hbox ⟨⟨k, a, a'⟩, a''⟩
  · -- the smoothing
    by_cases hy : ∀ l : ℤ, ε < |y.2.1 + l|
    · have h1 := outside hy univ
      rw [univ_inter] at h1
      rw [mem_periodShifts_turnedCurve hb hf hε hε']
      simp only [mem_union, Set.mem_sdiff, h1, not_false_eq_true, and_true, outside hy, or_false]
      constructor
      · rintro (⟨-, k, l, h⟩ | ⟨k, l, t, ht, -, e2, -⟩)
        · exact ⟨k, l, .inl h⟩
        · exact absurd (e2 ▸ hf.band t ht) (hy l).not_ge
      · rintro ⟨k, l, h | ⟨t, e⟩⟩
        · exact .inl ⟨hy, k, l, h⟩
        · simp only [bumpedCircle, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
          exact absurd (by rw [← e.2.1, abs_zero]; exact hε.le) (hy l).not_ge
    push Not at hy
    obtain ⟨l, hl⟩ := hy
    rw [mem_union, Set.mem_sdiff, hWbox hl, hX hl, hA hl, mem_window_of_band hs hsε hε' hκ hδ hl]
    have hS : ∀ k : ℤ, (WithLp.toLp 2 ![((κ : ℝ) * (y.1 - c) + k) / s, (y.2.1 + l) / s,
        (y.2.2 - θ) / δ] ∈ Skein.smoothingModelA ↔ ((κ : ℝ) * (y.1 - c) + k) * (y.2.1 + l) =
          -(s ^ 2 * Skein.bend (((((κ : ℝ) * (y.1 - c) + k) + (y.2.1 + l)) / s) ^ 2)) ∧
          y.2.2 = θ) := fun k => by
      simp only [Skein.smoothingModelA, mem_ofPred_eq, Matrix.cons_val, div_mul_div_comm,
        ← add_div, div_eq_zero_iff, hδ, or_false, sub_eq_zero]
      refine and_congr_left fun _ => ?_
      rw [div_eq_iff (mul_self_pos.2 hs.ne').ne']
      constructor <;> intro h <;> linarith
    simp only [hS]
    by_cases huv : ∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧ |y.2.1 + l| < s
    · by_cases ht : |y.2.2 - θ| < |δ|
      · simp only [huv, ht, not_true, false_and, or_false, and_false, and_true, true_and, false_or]
        exact ⟨fun ⟨e, k, a, a', a''⟩ => ⟨k, a, a', a'', e⟩,
          fun ⟨k, a, a', a'', e⟩ => ⟨e, k, a, a', a''⟩⟩
      · simp only [ht, and_false, not_false_eq_true, and_true, false_and, exists_false, or_false]
        refine ⟨fun h => absurd (by simp [h.1, hδ]) ht, fun h => absurd ?_ ht⟩
        rcases h with ⟨e, -⟩ | ⟨-, e⟩
        · simp [e, hδ]
        · rw [e, add_sub_cancel_left]
          exact small _
    · have hbox : ¬((∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧ |y.2.1 + l| < s) ∧
          |y.2.2 - θ| < |δ|) := fun h => huv h.1
      simp only [huv, false_and, not_false_eq_true, and_true, true_and]
      have hno : ∀ P : ℤ → Prop, ¬∃ k : ℤ, |(κ : ℝ) * (y.1 - c) + k| < s ∧
          |y.2.1 + l| < s ∧ P k := fun P ⟨k, a, a', _⟩ => huv ⟨k, a, a'⟩
      simp only [hno, false_or, or_false]
      have flat : y.2.1 + l = 0 → crossingBump s (y.1 - c) = 0 := fun e2 =>
        bump_out fun k => not_lt.1 fun h => huv ⟨k, h, by rw [e2, abs_zero]; exact hs⟩
      constructor
      · rintro ⟨e3, h | e2⟩
        · exact .inl ⟨e3, h⟩
        · exact .inr ⟨e2, by rw [flat e2, mul_zero, add_zero]; exact e3⟩
      · rintro (⟨e3, h⟩ | ⟨e2, e3⟩)
        · exact ⟨e3, .inl h⟩
        · exact ⟨by rw [e3, flat e2, mul_zero, add_zero], .inr e2⟩

omit hε hε' hκ hδ hb

/-- Shifting round the inner circle keeps knots in straight coordinates. -/
lemma IsStraightKnot.shift_angle {d : ℝ → ℝ × ℝ × ℝ} (h : IsStraightKnot d) (w : ℝ) :
    IsStraightKnot fun t => d t + (0, w, 0) where
  smooth := h.smooth.add contDiff_const
  time_mem t := by simpa using h.time_mem t
  periodic t := by
    obtain ⟨k, l, e⟩ := h.periodic t
    exact ⟨k, l, by rw [e, add_right_comm]⟩
  injective p q := fun ⟨k, l, e⟩ => h.injective p q ⟨k, l,
    add_right_cancel (b := ((0 : ℝ), w, (0 : ℝ)))
    (by rw [e, add_right_comm])⟩
  moving t := by simpa only [deriv_add_const] using h.moving t

/-- A circle at the angle `0` or `1 / 2` with times between the top and the bottom. -/
lemma isStraightKnot_circle {w₀ : ℝ} (hw : w₀ = 0 ∨ w₀ = 1 / 2) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hper : ∀ t, g (t + 1) = g t)
    (hmem : ∀ t, g t ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    IsStraightKnot (fun t => (t, w₀, g t)) ∧ AvoidsSides fun t => (t, w₀, g t) := by
  refine ⟨⟨contDiff_id.prodMk (contDiff_const.prodMk hg), hmem,
    fun t => ⟨1, 0, by simp [hper]⟩, fun p q ⟨k, l, e⟩ => ⟨-k, ?_⟩, fun t => .inl ?_⟩,
    fun t k l => ?_⟩
  · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
    push_cast
    linarith [e.1]
  · have := (hasDerivAt_id' t).prodMk
      ((hasDerivAt_const t w₀).prodMk ((hg.differentiable (by simp)) t).hasDerivAt)
    rw [this.deriv]
    exact one_ne_zero
  · have : ∀ q : ℝ, (q = 1 / 4 ∨ q = 3 / 4) → w₀ ≠ q + l := fun q hq e => by
      have a1 : ((l : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; rcases hq with rfl | rfl <;> rcases hw with rfl | rfl <;> linarith
      have a2 : ((-1 : ℤ) : ℝ) < ((l : ℤ) : ℝ) := by
        push_cast; rcases hq with rfl | rfl <;> rcases hw with rfl | rfl <;> linarith
      have := Int.cast_lt.1 a1
      have := Int.cast_lt.1 a2
      obtain rfl : l = 0 := by omega
      rcases hq with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num at e
    exact ⟨fun e => this _ (.inl rfl) (congrArg Prod.snd e),
      fun e => this _ (.inr rfl) (congrArg Prod.snd e)⟩

/-- Two numbers on one side of a third: their convex combinations are on that side. -/
lemma convex_comb_sub_mul_pos {x y z d r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hx : 0 < (x - z) * d)
    (hy : 0 < (y - z) * d) : 0 < ((1 - r) * x + r * y - z) * d := by
  rw [show ((1 - r) * x + r * y - z) * d = (1 - r) * ((x - z) * d) + r * ((y - z) * d) by ring]
  rcases hr.2.lt_or_eq with h | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hx) (mul_nonneg hr.1 hy.le)
  · simpa using hy

/-- Turned all along the rise of a window, the curve keeps its angle around the inner circle. -/
lemma turnedCurve_windowStep (κ : ℤ) (ε : ℝ) (b : ℝ → ℝ × ℝ × ℝ) :
    turnedCurve κ ε (windowStep ε) b = fun t =>
      b t + ((κ : ℝ) * risingLift (windowStep ε) t, 0, 0) :=
  funext fun t => by simp [turnedCurve]

/-- The turns of a window are moved into each other. -/
lemma turnedCurve_combine {g : ℝ → ℝ} (r t : ℝ) :
    turnedCurve κ ε (fun u => (1 - r) * f u + r * g u) b t =
      b t + ((κ : ℝ) * ((1 - r) * risingLift f t + r * risingLift g t),
        risingLift (windowStep ε) t - ((1 - r) * risingLift f t + r * risingLift g t), 0) := by
  have : risingLift (fun u => (1 - r) * f u + r * g u) t =
      (1 - r) * risingLift f t + r * risingLift g t := by simp only [risingLift]; ring
  simp only [turnedCurve, this]

lemma periodShifts_image_add (v : ℝ × ℝ × ℝ) (X : Set (ℝ × ℝ × ℝ)) :
    periodShifts ((fun y => y + v) '' X) = (fun y => y + v) '' periodShifts X := by
  ext y
  simp only [periodShifts, image_add_right, mem_preimage, mem_ofPred_eq, add_right_comm]

lemma range_add_eq_image (b : ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    range (fun t => b t + v) = (fun y => y + v) '' range b :=
  range_comp (fun y => y + v) b

/-- **The crossing of a horizontal circle.** A knot that winds round once and crosses the angle
`w₀ = 0` or `1 / 2` vertically, together with the circle at that angle at another time, is beside
every link off the crossing both a combination of the knot with a turn along the inner circle and
the knot with the opposite turn; the turn with the coefficient `A` goes against the side to which
the circle is pushed in time. -/
theorem IsTransversal.straightClass_union_circle_eq (hb : IsTransversal K ε c θ b) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 8) (hκ : κ = 1 ∨ κ = -1) {w₀ θ₂ : ℝ} (hw : w₀ = 0 ∨ w₀ = 1 / 2)
    (hav : AvoidsSides fun t => b t + (0, w₀, 0)) (h₀ : 3 / 20 ≤ θ₀) (hθ : θ₀ < θ) (hθ' : θ < θ₂)
    (h₂ : θ₂ ≤ 9 / 20) (h₁ : θ₁ ∈ Icc θ₀ θ₂) (hside : (κ : ℝ) * (θ₁ - θ) < 0)
    {X : Set (ℝ × ℝ × ℝ)} (hX : IsStraightSet n X)
    (hXb : ∀ t, b t + (0, w₀, 0) ∉ periodShifts X)
    (hXband : ∀ y ∈ periodShifts X, y.2.2 ∈ Icc θ₀ θ₂ → ∀ l : ℤ, ε < |y.2.1 - w₀ + l|)
    {R : Type*} [CommRing R] (A : Rˣ) :
    straightClass n R A (X ∪ range (fun t => b t + (0, w₀, 0)) ∪ range fun t => (t, w₀, θ₁)) =
      (A : R) • straightClass n R A
          (X ∪ range fun t => b t + ((κ : ℝ) * risingLift (windowStep ε) t, w₀, 0)) +
        (↑A⁻¹ : R) • straightClass n R A
          (X ∪ range fun t => b t + (-(κ : ℝ) * risingLift (windowStep ε) t, w₀, 0)) := by
  set v : ℝ × ℝ × ℝ := (0, w₀, 0) with hv
  set s := ε / 2 with hsdef
  have hs : 0 < s := by positivity
  have hκ' : (κ : ℝ) * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  -- the window
  set η := min (θ - θ₀) (θ₂ - θ) / 3 with hη
  have hη0 : 0 < η := div_pos (lt_min (sub_pos.2 hθ) (sub_pos.2 hθ')) three_pos
  have hη1 : 3 * η ≤ θ - θ₀ := by rw [hη]; linarith [min_le_left (θ - θ₀) (θ₂ - θ)]
  have hη2 : 3 * η ≤ θ₂ - θ := by rw [hη]; linarith [min_le_right (θ - θ₀) (θ₂ - θ)]
  set δ := -(κ : ℝ) * η with hδdef
  have hδη : |δ| = η := by
    rw [hδdef, abs_mul, abs_neg, abs_of_pos hη0]
    rcases hκ with rfl | rfl <;> simp
  have hδ : δ ≠ 0 := abs_pos.1 (hδη.symm ▸ hη0)
  have hside' : 0 < (θ₁ - θ) * δ := by
    rw [hδdef, show (θ₁ - θ) * (-(κ : ℝ) * η) = -((κ : ℝ) * (θ₁ - θ)) * η by ring]
    exact mul_pos (neg_pos.2 hside) hη0
  have hW : IsWindow (c, w₀, θ) κ s δ := by
    refine ⟨by rcases hκ with rfl | rfl <;> simp, ?_, hs, by linarith, ?_, ?_, fun a d ha hdd k l =>
      ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [hδdef, show (κ : ℝ) * (-(κ : ℝ) * η) = -(κ * κ * η) by ring, hκ', one_mul]
      linarith
    · show 3 / 20 ≤ θ - 3 * |δ|
      linarith
    · show θ + 3 * |δ| ≤ 9 / 20
      linarith
    all_goals
      obtain ⟨d1, d2⟩ := abs_le.1 hdd
      have e2 : w₀ + d = _ + (l : ℝ) := congrArg Prod.snd e
      have a1 : ((l : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; rcases hw with rfl | rfl <;> linarith
      have a2 : ((-1 : ℤ) : ℝ) < ((l : ℤ) : ℝ) := by
        push_cast; rcases hw with rfl | rfl <;> linarith
      have := Int.cast_lt.1 a1
      have := Int.cast_lt.1 a2
      obtain rfl : l = 0 := by omega
      simp only [Int.cast_zero, add_zero] at e2
      rcases hw with rfl | rfl <;> linarith
  have hbump : ∀ t, θ + δ * crossingBump s t ∈ Icc θ₀ θ₂ := fun t => by
    obtain ⟨h0, h1⟩ := crossingBump_mem s t
    obtain ⟨d1, d2⟩ := abs_le.1 (show |δ * crossingBump s t| ≤ η by
      rw [abs_mul, hδη, abs_of_nonneg h0]
      exact mul_le_of_le_one_right hη0.le (by linarith))
    constructor <;> linarith
  have band : ∀ {y : ℝ × ℝ × ℝ}, y.2.2 ∈ Icc θ₀ θ₂ → (∃ l : ℤ, |y.2.1 - w₀ + l| ≤ ε) →
      y ∉ periodShifts X := fun h ⟨l, hl⟩ hy => (hXband _ hy h l).not_ge hl
  -- the circle is pushed to the time of the crossing
  set g : ℝ → ℝ → ℝ := fun r t => (1 - r) * θ₁ + r * (θ + δ * crossingBump s (t - c))
  have gmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, g r t ∈ Icc θ₀ θ₂ := fun r hr t =>
    convex_Icc θ₀ θ₂ h₁ (hbump _) (sub_nonneg.2 hr.2) hr.1 (by ring)
  have hcb : ContDiff ℝ ∞ fun t => θ + δ * crossingBump s (t - c) :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_crossingBump hs (by linarith)).comp (contDiff_id.sub contDiff_const)))
  have gsm : ContDiff ℝ ∞ fun x : ℝ × ℝ => g x.1 x.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul (hcb.comp contDiff_snd))
  have gknot : ∀ r ∈ Icc (0 : ℝ) 1, IsStraightKnot (fun t => (t, w₀, g r t)) ∧
      AvoidsSides fun t => (t, w₀, g r t) := fun r hr =>
    isStraightKnot_circle hw (gsm.comp (contDiff_const.prodMk contDiff_id)) (fun t => by
      simp only [g]
      rw [show t + 1 - c = t - c + ((1 : ℤ) : ℝ) by push_cast; ring, crossingBump_add_int])
      fun t => ⟨h₀.trans (gmem r hr t).1, (gmem r hr t).2.trans h₂⟩
  -- it misses the knot and the rest
  have kμ := hb.knot.shift_angle w₀
  have hXμ : IsStraightSet n (X ∪ range fun t => b t + v) :=
    hX.union (kμ.isStraightSet hav)
      (disjoint_right.2 (by rintro _ ⟨t, rfl⟩; exact hXb t))
  have hsep : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
      (t, w₀, g r t) ∉ periodShifts (X ∪ range fun t => b t + v) := fun r hr t hy => by
    rw [periodShifts_union] at hy
    rcases hy with hy | ⟨k, l, u, e⟩
    · exact band (gmem r hr t) ⟨0, by simp [hε.le]⟩ hy
    simp only [hv, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
    obtain ⟨hk, hl, hθu⟩ := e
    obtain ⟨m, hm⟩ := hb.band u l (by
      rw [show (b u).2.1 = l by linarith, sub_self, abs_zero]; exact hε.le)
    rw [hb.eq_of_near (m := m) (by linarith)] at hθu hk
    simp only at hθu hk
    have hhump : crossingBump s (t - c) = 1 / 16 := by
      rw [show t - c = ((K * m - k : ℤ) : ℝ) by push_cast; linarith, crossingBump_zero]
    have hpos := convex_comb_sub_mul_pos hr hside'
      (show 0 < (θ + δ * (1 / 16) - θ) * δ by
        rw [add_sub_cancel_left]
        nlinarith [mul_self_pos.2 hδ])
    rw [← hhump] at hpos
    simp only [g] at hθu
    rw [← hθu, sub_self, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hfirst : (fun t => (t, w₀, g 1 t)) = fun t => bumpedCircle δ s c θ t + v :=
    funext fun t => by simp [g, bumpedCircle, hv]
  have st0 : straightClass n R A (X ∪ range (fun t => b t + v) ∪ range fun t => (t, w₀, θ₁)) =
      straightClass n R A (X ∪ range (fun t => b t + v) ∪
        range fun t => bumpedCircle δ s c θ t + v) := by
    rw [← hfirst]
    have := straightClass_union_eq_of_family hXμ (fun x => (x.2, w₀, g x.1 x.2))
      (contDiff_snd.prodMk (contDiff_const.prodMk gsm)) (fun r hr => (gknot r hr).1)
      (fun r hr => (gknot r hr).2) hsep A
    simpa [g] using this
  obtain ⟨hXt, L, hL⟩ := hX
  obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) kμ hav
  have hd : Disjoint L.image μ.image := Knot.IsSpaceBand.disjoint hμ fun t p hp =>
    hL.ne hXt (kμ.time_mem t) (hXb t) hp
  have hLμ := hL.union hμ.isStraightLink hd
  obtain ⟨kb, ab⟩ := gknot 1 (right_mem_Icc.2 zero_le_one)
  rw [hfirst] at kb ab
  obtain ⟨ν₁, hν₁⟩ := exists_isStraightBand (n := n) kb ab
  obtain ⟨ν₂, hν₂, -, sν⟩ := exists_scaledBand kb ab hδ hν₁
  obtain ⟨μ₂, hμ₂, hsame, sμ⟩ := exists_scaledBand kμ hav hδ hμ
  have hsep1 : ∀ t, ∀ p ∈ (L.union μ hd).image,
      toSphereThree (straightPoint n (bumpedCircle δ s c θ t + v)) ≠ p.1 := fun t p hp => by
    refine hLμ.ne hXμ.1 (kb.time_mem t) ?_ hp
    rw [← congrFun hfirst t]
    exact hsep 1 (right_mem_Icc.2 zero_le_one) t
  have hd₁ : Disjoint (L.union μ hd).image ν₁.image := Knot.IsSpaceBand.disjoint hν₁ hsep1
  have hd₂ : Disjoint (L.union μ hd).image ν₂.image := Knot.IsSpaceBand.disjoint hν₂ hsep1
  have st2 : ((L.union μ hd).union ν₂ hd₂).IsIsotopic ((L.union μ hd).union ν₁ hd₁) :=
    isIsotopic_union_scaledField kb ab hδ hν₂ hν₁ hd₂ hd₁
  -- the knot is framed along
  have hd2L : Disjoint L.image ν₂.image :=
    hd₂.mono_left (by rw [FramedLink.image_union]; exact subset_union_left)
  have hμν : Disjoint μ.image ν₂.image :=
    hd₂.mono_left (by rw [FramedLink.image_union]; exact subset_union_right)
  have hdM : Disjoint L.image (μ₂.union ν₂ (hsame ▸ hμν)).image := by
    rw [FramedLink.image_union, hsame]; exact hd.union_right hd2L
  have hd3 : Disjoint (L.union ν₂ hd2L).image μ.image := by
    rw [FramedLink.image_union]; exact hd.union_left hμν.symm
  have hd4 : Disjoint (L.union ν₂ hd2L).image μ₂.image := by rw [hsame]; exact hd3
  have st3 : ((L.union μ hd).union ν₂ hd₂).IsIsotopic ((L.union ν₂ hd2L).union μ hd3) :=
    FramedLink.isIsotopic_of_support_eq (by
      simp only [FramedLink.support_union, union_assoc, union_comm μ.support])
  have st4 : ((L.union ν₂ hd2L).union μ₂ hd4).IsIsotopic ((L.union ν₂ hd2L).union μ hd3) :=
    isIsotopic_union_scaledField kμ hav hδ hμ₂ hμ hd4 hd3
  have st5 : ((L.union ν₂ hd2L).union μ₂ hd4).IsIsotopic (L.union _ hdM) :=
    FramedLink.isIsotopic_of_support_eq (by
      simp only [FramedLink.support_union, union_assoc, union_comm ν₂.support])
  -- the smoothings
  have smoothing : ∀ {e : ℤ}, e = 1 ∨ e = -1 →
      ∃ ρ₂, ∃ hd2 : Disjoint L.image ρ₂.image,
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ρ₂.support = straightFrames n δ (range fun t =>
          turnedCurve e ε (fun t => turnShare s (t + windowStep ε t)) b t + v) ∧
        SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ρ₂ hd2) =
          straightClass n R A
            (X ∪ range fun t => b t + ((e : ℝ) * risingLift (windowStep ε) t, w₀, 0)) := by
    intro e he
    have hf := isTurn_turnShare (ε := ε) hs (by linarith) (by linarith : s ≤ ε)
    have miss : ∀ {h : ℝ → ℝ}, IsTurn ε h → ∀ t,
        turnedCurve e ε h b t + v ∉ periodShifts X := fun {h} hh t hy => by
      by_cases hm : ∃ m : ℤ, |t - m| ≤ ε
      · obtain ⟨m, hm⟩ := hm
        rw [turnedCurve_of_near hb hh hε hε' (show |t - m| < 2 * ε by linarith)] at hy
        refine band ?_ ⟨-m, le_of_eq_of_le ?_ (hh.band _ hm)⟩ hy
        · simpa [hv] using ⟨hθ.le, hθ'.le⟩
        · congr 1
          simp [hv]
      · push Not at hm
        obtain ⟨j, hj⟩ := turnedCurve_of_off (κ := e) (b := b) hh hε hε' hm
        rw [hj.self_of_nhds] at hy
        obtain ⟨k, l, hy⟩ := hy
        refine hXb t ⟨k + e * j, l, ?_⟩
        convert hy using 1
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
        push_cast
        exact ⟨by ring, by ring, by ring⟩
    have good : ∀ {h : ℝ → ℝ}, IsTurn ε h → IsStraightKnot (fun t => turnedCurve e ε h b t + v) ∧
        AvoidsSides fun t => turnedCurve e ε h b t + v := fun hh =>
      ⟨(isStraightKnot_turnedCurve hb hh hε hε' he).shift_angle w₀,
        avoidsSides_turnedCurve hb hh hε hε' hw hav⟩
    obtain ⟨kn, av⟩ := good hf
    obtain ⟨ρ₁, hρ₁⟩ := exists_isStraightBand (n := n) kn av
    obtain ⟨ρ₂, hρ₂, -, sρ⟩ := exists_scaledBand kn av hδ hρ₁
    have hlow : ∀ t, ∀ p ∈ L.image, toSphereThree (straightPoint n (turnedCurve e ε
        (fun t => turnShare s (t + windowStep ε t)) b t + v)) ≠ p.1 := fun t p hp =>
      hL.ne hXt (kn.time_mem t) (miss hf t) hp
    have hd1 : Disjoint L.image ρ₁.image := Knot.IsSpaceBand.disjoint hρ₁ hlow
    have hd2 : Disjoint L.image ρ₂.image := Knot.IsSpaceBand.disjoint hρ₂ hlow
    refine ⟨ρ₂, hd2, sρ, (SkeinModule.mk_eq_mk_of_isIsotopic
      (isIsotopic_union_scaledField kn av hδ hρ₂ hρ₁ hd2 hd1)).trans ?_⟩
    rw [← straightClass_eq (hL.union hρ₁.isStraightLink hd1)]
    have hcomb : ∀ r ∈ Icc (0 : ℝ) 1, IsTurn ε
        fun u => (1 - r) * turnShare s (u + windowStep ε u) + r * windowStep ε u :=
      fun r hr => hf.combine (isTurn_windowStep hε) hr
    have := straightClass_union_eq_of_family ⟨hXt, L, hL⟩ (fun x => turnedCurve e ε
        (fun u => (1 - x.1) * turnShare s (u + windowStep ε u) + x.1 * windowStep ε u) b x.2 + v)
      (by
        simp only [turnedCurve_combine]
        have l1 := (hf.contDiff_risingLift (by linarith)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ))
        have l2 := ((isTurn_windowStep hε).contDiff_risingLift (by linarith)).comp
          (contDiff_snd (𝕜 := ℝ) (E := ℝ))
        have lc := (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).mul l1).add
          (contDiff_fst.mul l2)
        exact ((hb.knot.smooth.comp contDiff_snd).add
          ((contDiff_const.mul lc).prodMk ((l2.sub lc).prodMk contDiff_const))).add contDiff_const)
      (fun r hr => (good (hcomb r hr)).1) (fun r hr => (good (hcomb r hr)).2)
      (fun r hr t => miss (hcomb r hr) t) A
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add,
      turnedCurve_windowStep] at this
    simpa [hv, add_assoc] using this
  obtain ⟨A₂, hdA₂, sA, eA⟩ := smoothing hκ
  obtain ⟨B₂, hdB₂, sB, eB⟩ := smoothing (e := -κ) (by rcases hκ with rfl | rfl <;> simp)
  push_cast at eB
  rw [st0, straightClass_eq (hLμ.union hν₁.isStraightLink hd₁),
    ← SkeinModule.mk_eq_mk_of_isIsotopic st2,
    SkeinModule.mk_eq_mk_of_isIsotopic st3, ← SkeinModule.mk_eq_mk_of_isIsotopic st4,
    SkeinModule.mk_eq_mk_of_isIsotopic st5, ← eA, ← eB]
  obtain ⟨hXc, hXA⟩ := periodShifts_window_facts hb hε hε' hκ hδ
  obtain ⟨-, hXB⟩ := periodShifts_window_facts (κ := -κ) hb hε hε'
    (by rcases hκ with rfl | rfl <;> simp) hδ
  have flipA : periodShifts (windowPoint (c, 0, θ) κ s δ ''
      (Skein.smoothingModelB ∩ Skein.modelBox)) = periodShifts (windowPoint (c, 0, θ) (-(κ : ℝ))
        s δ '' (Skein.smoothingModelA ∩ Skein.modelBox)) := periodShifts_window_neg fun p => by
    simp [Skein.smoothingModelA, Skein.smoothingModelB, sub_sq_comm (p 1), neg_add_eq_sub]
  have flipU : periodShifts (windowPoint (c, 0, θ) κ s δ '' Skein.modelBox) =
      periodShifts (windowPoint (c, 0, θ) (-(κ : ℝ)) s δ '' Skein.modelBox) := by
    simpa using periodShifts_window_neg (x := (c, 0, θ)) (a := (κ : ℝ)) (s := s) (δ := δ)
      (S := univ) (S' := univ) fun _ => Iff.rfl
  push_cast at hXB
  rw [← flipA, ← flipU] at hXB
  -- everything is shifted to the angle of the crossing
  set Y := periodShifts (range b ∪ range (bumpedCircle δ s c θ)) \
    periodShifts (windowPoint (c, 0, θ) κ s δ '' Skein.modelBox) with hY
  have hwin : ∀ S, periodShifts (windowPoint (c, w₀, θ) κ s δ '' S) =
      (fun y => y + v) '' periodShifts (windowPoint (c, 0, θ) κ s δ '' S) := fun S => by
    rw [← periodShifts_image_add, image_image]
    congr 2
    funext p
    simp only [windowPoint, hv, Prod.mk_add_mk, Prod.ext_iff]
    exact ⟨by ring, by ring, by ring⟩
  have shift : ∀ {Z : Set (ℝ × ℝ × ℝ)} {S}, periodShifts Z =
      Y ∪ periodShifts (windowPoint (c, 0, θ) κ s δ '' S) →
      periodShifts ((fun y => y + v) '' Z) =
        (fun y => y + v) '' Y ∪ periodShifts (windowPoint (c, w₀, θ) κ s δ '' S) :=
    fun {Z S} h => by rw [periodShifts_image_add, h, image_union, hwin]
  refine hW.mk_union_eq _ _ _ _ ?_ (range_add_eq_image _ v ▸ sA) (range_add_eq_image _ v ▸ sB)
    (shift hXc) (shift hXA) (shift hXB) ?_ ?_ ?_ hdM hdA₂ hdB₂ A
  · rw [FramedLink.support_union, image_union, sμ, sν, straightFrames, straightFrames,
      straightFrames, image_union, image_union, range_add_eq_image, range_add_eq_image]
  · rw [hwin]
    exact (disjoint_image_iff (add_left_injective v)).2 disjoint_sdiff_left
  · rintro _ ⟨y, ⟨⟨k, l, hy⟩, -⟩, rfl⟩
    have e : (y + v).2.2 = (y + ((k : ℝ), (l : ℝ), (0 : ℝ))).2.2 := by simp [hv]
    rcases hy with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [e, ← ht]
    · exact hb.knot.time_mem t
    · exact ⟨h₀.trans (hbump _).1, (hbump _).2.trans h₂⟩
  · intro p hp q hq
    obtain ⟨d1, d2⟩ := abs_le.1 (show |δ * q 2| ≤ η by
      rw [abs_mul, hδη]; exact mul_le_of_le_one_right hη0.le (hq 2).le)
    refine hL.ne hXt ?_ (band ?_ ⟨0, ?_⟩) hp
    · simp only [windowPoint, Prod.snd_add]; constructor <;> linarith
    · simp only [windowPoint, Prod.snd_add]; constructor <;> linarith
    · simp only [windowPoint, Prod.snd_add, Prod.fst_add, Int.cast_zero, add_zero,
        add_sub_cancel_left, abs_mul, abs_of_pos hs]
      exact (mul_le_of_le_one_right hs.le (hq 1).le).trans (by linarith)

/-- Running through a knot from another time gives a knot. -/
lemma IsStraightKnot.shift_time {d : ℝ → ℝ × ℝ × ℝ} (h : IsStraightKnot d) (x : ℝ) :
    IsStraightKnot fun t => d (t + x) where
  smooth := h.smooth.comp (contDiff_id.add contDiff_const)
  time_mem t := h.time_mem _
  periodic t := by
    obtain ⟨k, l, e⟩ := h.periodic (t + x)
    exact ⟨k, l, by rw [add_right_comm, e]⟩
  injective p q hpq := by
    obtain ⟨m, hm⟩ := h.injective _ _ hpq
    exact ⟨m, by linarith⟩
  moving t := by simpa only [deriv_comp_add_const] using h.moving (t + x)

/-- A graph that is constant near an angle is transversal there. -/
theorem IsGraph.isTransversal {a b' : ℤ} {g : ℝ → ℝ} (h : IsGraph K a b' g)
    (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) (w₀ : ℝ) (hc : ∀ t, |t| < 2 * ε → g (t + w₀) = c) :
    IsTransversal K ε c θ fun t => (g (t + w₀), t, θ) := by
  obtain ⟨hk, -⟩ := isStraightKnot_levelCurve h.isLevelLoop hθ
  refine ⟨?_, fun t => ?_, fun t ht => by simp [hc t ht], fun t l hl => ⟨l, hl⟩⟩
  · convert (hk.shift_time w₀).shift_angle (-w₀) using 2 with t
    simp [levelCurve, graphLoop]
  · simp [show t + 1 + w₀ = t + w₀ + 1 by ring, h.add_one]

/-- A turn at the angle zero moves both classes of a graph by its size. -/
theorem IsGraph.turn {a b' : ℤ} {g : ℝ → ℝ} (h : IsGraph K a b' g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (e : ℤ) :
    IsGraph (K + e) (a + e) (b' + e) fun t => g t + e * risingLift (windowStep ε) t := by
  have hS := isTurn_windowStep hε
  have q : ∀ x : ℝ, ε ≤ x → x ≤ 1 - ε → risingLift (windowStep ε) x = 1 := fun x x0 x1 => by
    rw [hS.risingLift_eq hε' (m := 0) (by simp; exact abs_le.2 ⟨by linarith, x1⟩),
      hS.after _ (by simpa using x0)]
    simp
  refine ⟨h.smooth.add (contDiff_const.mul (hS.contDiff_risingLift hε')), fun t => ?_, ?_, ?_⟩
  · have := risingLift_add_int (windowStep ε) t 1
    push_cast at this ⊢
    rw [h.add_one, this]
    ring
  · rw [q _ hε' (by linarith)]
    exact ⟨by push_cast; linarith [h.quarter.1], by push_cast; linarith [h.quarter.2]⟩
  · rw [q _ (by linarith) (by linarith)]
    exact ⟨by push_cast; linarith [h.threeQuarters.1],
      by push_cast; linarith [h.threeQuarters.2]⟩

/-- A turn at the angle one half moves the second class of a graph alone. -/
theorem IsGraph.turn_half {a b' : ℤ} {g : ℝ → ℝ} (h : IsGraph K a b' g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (e : ℤ) :
    IsGraph (K + e) a (b' + e) fun t => g t + e * risingLift (windowStep ε) (t - 1 / 2) := by
  have hS := isTurn_windowStep hε
  have q : ∀ x : ℝ, |x| ≤ 1 - ε → (x ≤ -ε → risingLift (windowStep ε) x = 0) ∧
      (ε ≤ x → risingLift (windowStep ε) x = 1) := fun x hx => by
    rw [hS.risingLift_eq hε' (m := 0) (by simpa using hx)]
    exact ⟨fun hx' => by simp [hS.before x hx'], fun hx' => by simp [hS.after x hx']⟩
  refine ⟨h.smooth.add (contDiff_const.mul ((hS.contDiff_risingLift hε').comp
    (contDiff_id.sub contDiff_const))), fun t => ?_, ?_, ?_⟩
  · have := risingLift_add_int (windowStep ε) (t - 1 / 2) 1
    push_cast at this ⊢
    rw [h.add_one, show t + 1 - 1 / 2 = t - 1 / 2 + 1 by ring, this]
    ring
  · rw [(q _ (abs_le.2 ⟨by linarith, by linarith⟩)).1 (by linarith), mul_zero, add_zero]
    exact h.quarter
  · rw [(q _ (abs_le.2 ⟨by linarith, by linarith⟩)).2 (by linarith)]
    exact ⟨by push_cast; linarith [h.threeQuarters.1],
      by push_cast; linarith [h.threeQuarters.2]⟩

end Canon.PretzelTwoThree

end
