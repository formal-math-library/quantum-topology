import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.LinearCombination

/-!
# Bends of an interval and of a corner

`bend a b p q` is the increasing bijection of the line that is linear on `[a, p]` and on `[p, b]`,
sends `p` to `q` and fixes the rest. `cornerBend` folds the bottom of a strip into a bottom and a
wall: it carries the half strip `[a, ∞) × [0, 1]` onto `[a, ∞) × [0, T]`, sending `[a, a₁] × 0` to
the wall `a × [0, c]`, the rest of the bottom to the bottom, and fixing the far part up to scale.

## Main definitions

* `Canon.Sutured.bend`, `Canon.Sutured.cornerBend`
-/

noncomputable section

open Set Function

namespace Canon.Sutured

/-- The bijection of the line linear on `[a, p]` and `[p, b]` with `p ↦ q`, fixed outside. -/
def bend (a b p q x : ℝ) : ℝ :=
  x + (q - p) * max 0 (min ((x - a) / (p - a)) ((b - x) / (b - p)))

variable {a b p q x y : ℝ}

theorem bend_self (a b p x : ℝ) : bend a b p p x = x := by simp [bend]

theorem bend_eq_left (hp : p ∈ Ioo a b) (hx : x ∈ Icc a p) :
    bend a b p q x = a + (x - a) * ((q - a) / (p - a)) := by
  have h1 : 0 < p - a := sub_pos.2 hp.1
  have h2 : 0 < b - p := sub_pos.2 hp.2
  have hle : (x - a) / (p - a) ≤ (b - x) / (b - p) :=
    ((div_le_one h1).2 (by linarith [hx.2])).trans ((one_le_div h2).2 (by linarith [hx.2]))
  rw [bend, min_eq_left hle, max_eq_right (div_nonneg (by linarith [hx.1]) h1.le)]
  field_simp
  ring

theorem bend_eq_right (hp : p ∈ Ioo a b) (hx : x ∈ Icc p b) :
    bend a b p q x = b - (b - x) * ((b - q) / (b - p)) := by
  have h1 : 0 < p - a := sub_pos.2 hp.1
  have h2 : 0 < b - p := sub_pos.2 hp.2
  have hle : (b - x) / (b - p) ≤ (x - a) / (p - a) :=
    ((div_le_one h2).2 (by linarith [hx.1])).trans ((one_le_div h1).2 (by linarith [hx.1]))
  rw [bend, min_eq_right hle, max_eq_right (div_nonneg (by linarith [hx.2]) h2.le)]
  field_simp
  ring

theorem bend_of_le_left (hp : p ∈ Ioo a b) (hx : x ≤ a) : bend a b p q x = x := by
  rw [bend, max_eq_left, mul_zero, add_zero]
  exact (min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 hp.1).le)

theorem bend_of_right_le (hp : p ∈ Ioo a b) (hx : b ≤ x) : bend a b p q x = x := by
  rw [bend, max_eq_left, mul_zero, add_zero]
  exact (min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 hp.2).le)

theorem bend_apply (hp : p ∈ Ioo a b) : bend a b p q p = q := by
  rw [bend_eq_left hp ⟨hp.1.le, le_rfl⟩,
    mul_div_cancel₀ _ (sub_pos.2 hp.1).ne']
  ring

/-- Bending back undoes a bend. -/
theorem bend_bend (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (x : ℝ) :
    bend a b q p (bend a b p q x) = x := by
  have h1 : 0 < p - a := sub_pos.2 hp.1
  have h2 : 0 < b - p := sub_pos.2 hp.2
  have h3 : 0 < q - a := sub_pos.2 hq.1
  have h4 : 0 < b - q := sub_pos.2 hq.2
  rcases le_or_gt x a with hx | hxa
  · rw [bend_of_le_left hp hx, bend_of_le_left hq hx]
  rcases le_or_gt b x with hx | hxb
  · rw [bend_of_right_le hp hx, bend_of_right_le hq hx]
  rcases le_or_gt x p with hx | hx
  · rw [bend_eq_left hp ⟨hxa.le, hx⟩]
    have h0 : 0 ≤ (x - a) * ((q - a) / (p - a)) :=
      mul_nonneg (sub_nonneg.2 hxa.le) (div_nonneg h3.le h1.le)
    have hle : (x - a) * ((q - a) / (p - a)) ≤ q - a := by
      rw [mul_div_assoc', div_le_iff₀ h1, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) h3.le
    rw [bend_eq_left hq ⟨by linarith, by linarith⟩]
    field_simp
    ring
  · rw [bend_eq_right hp ⟨hx.le, hxb.le⟩]
    have h0 : 0 ≤ (b - x) * ((b - q) / (b - p)) :=
      mul_nonneg (sub_nonneg.2 hxb.le) (div_nonneg h4.le h2.le)
    have hle : (b - x) * ((b - q) / (b - p)) ≤ b - q := by
      rw [mul_div_assoc', div_le_iff₀ h2, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) h4.le
    rw [bend_eq_right hq ⟨by linarith, by linarith⟩]
    field_simp
    ring

/-- A bend moves one way. -/
theorem bend_strictMono (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) : StrictMono (bend a b p q) := by
  have hc : Continuous (bend a b p q) := by unfold bend; fun_prop
  rcases hc.strictMono_of_inj (Function.LeftInverse.injective (bend_bend hp hq)) with h | h
  · exact h
  · have h' := h (show a - 1 < a by linarith)
    rw [bend_of_le_left hp le_rfl, bend_of_le_left hp (by linarith)] at h'
    linarith

theorem bend_mem_Icc (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hx : x ∈ Icc a b) :
    bend a b p q x ∈ Icc a b := by
  have hm := (bend_strictMono hp hq).monotone
  exact ⟨(bend_of_le_left hp le_rfl (q := q)).symm.trans_le (hm hx.1),
    (hm hx.2).trans_eq (bend_of_right_le hp le_rfl)⟩

theorem bend_mem_Ioo (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    bend a b p q x ∈ Ioo a b := by
  have hm := bend_strictMono hp hq
  exact ⟨(bend_of_le_left hp le_rfl (q := q)).symm.trans_lt (hm hx.1),
    (hm hx.2).trans_eq (bend_of_right_le hp le_rfl)⟩

theorem bend_le_iff (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) : bend a b p q x ≤ q ↔ x ≤ p := by
  rw [← (bend_strictMono hp hq).le_iff_le (a := x) (b := p), bend_apply hp]

theorem bend_eq_iff (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) : bend a b p q x = q ↔ x = p :=
  ⟨fun h => (bend_strictMono hp hq).injective (h.trans (bend_apply hp).symm),
    fun h => by rw [h, bend_apply hp]⟩

theorem bend_neg : bend (-b) (-a) (-p) (-q) (-x) = -bend a b p q x := by
  simp only [bend, sub_neg_eq_add, neg_add_eq_sub, min_comm ((b - x) / (b - p))]
  ring

theorem continuousOn_bend :
    ContinuousOn (fun v : ℝ × ℝ × ℝ => bend a b v.1 v.2.1 v.2.2) (Ioo a b ×ˢ univ) := by
  intro v hv
  have h1 : v.1 - a ≠ 0 := sub_ne_zero.2 hv.1.1.ne'
  have h2 : b - v.1 ≠ 0 := sub_ne_zero.2 hv.1.2.ne'
  unfold bend
  fun_prop (disch := assumption)

/-- The fold of the bottom of a half strip into a bottom and a wall. -/
def cornerBend (a a₁ b c T : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - v.2) * max a (v.1 - (a₁ - a) * max 0 ((b - v.1) / (b - a₁))) + v.2 * v.1,
    T * v.2 + (1 - v.2) * (c * max 0 ((a₁ - v.1) / (a₁ - a))))

section Corner

variable {a₁ c T : ℝ} {v w : ℝ × ℝ}

theorem continuous_cornerBend : Continuous (cornerBend a a₁ b c T) := by
  unfold cornerBend; fun_prop

variable (ha : a < a₁) (hb : a₁ < b)
include ha hb

theorem cornerBend_of_le (hs : v.1 ∈ Icc a a₁) :
    cornerBend a a₁ b c T v =
      (a + v.2 * (v.1 - a), T * v.2 + (1 - v.2) * (c * ((a₁ - v.1) / (a₁ - a)))) := by
  have h1 : 0 < a₁ - a := sub_pos.2 ha
  have h2 : 0 < b - a₁ := sub_pos.2 hb
  have hm : v.1 - (a₁ - a) * max 0 ((b - v.1) / (b - a₁)) ≤ a := by
    have : 1 ≤ (b - v.1) / (b - a₁) := (one_le_div h2).2 (by linarith [hs.2])
    nlinarith [this.trans (le_max_right (0 : ℝ) _), hs.2]
  rw [cornerBend, max_eq_left hm, max_eq_right (div_nonneg (by linarith [hs.2]) h1.le)]
  simp only [Prod.mk.injEq, and_true]
  ring

theorem cornerBend_of_ge (hs : a₁ ≤ v.1) :
    ∃ k, a ≤ k ∧ cornerBend a a₁ b c T v = ((1 - v.2) * k + v.2 * v.1, T * v.2) ∧
      (b ≤ v.1 → k = v.1) ∧ (v.1 ≤ b → k = b - (b - v.1) * ((b - a) / (b - a₁))) := by
  have h1 : 0 < a₁ - a := sub_pos.2 ha
  have h2 : 0 < b - a₁ := sub_pos.2 hb
  refine ⟨max a (v.1 - (a₁ - a) * max 0 ((b - v.1) / (b - a₁))), le_max_left _ _, ?_,
    fun hle => ?_, fun hle => ?_⟩
  · rw [cornerBend, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le), mul_zero,
      mul_zero, add_zero]
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith : b - v.1 ≤ 0) h2.le), mul_zero,
      sub_zero, max_eq_right (by linarith)]
  · rw [max_eq_right (div_nonneg (by linarith : 0 ≤ b - v.1) h2.le), max_eq_right ?_]
    · field_simp
      ring
    · have : (b - v.1) / (b - a₁) ≤ 1 := (div_le_one h2).2 (by linarith)
      nlinarith

/-- Beyond `b` only the height is scaled. -/
theorem cornerBend_of_right_le (hs : b ≤ v.1) :
    cornerBend a a₁ b c T v = (v.1, T * v.2) := by
  obtain ⟨k, -, hk, hkb, -⟩ := cornerBend_of_ge (c := c) (T := T) ha hb (hb.le.trans hs)
  rw [hk, hkb hs]
  simp only [Prod.mk.injEq, and_true]
  ring

/-- The side of the strip goes to the wall above `c`. -/
theorem cornerBend_left (τ : ℝ) : cornerBend a a₁ b c T (a, τ) = (a, c + (T - c) * τ) := by
  rw [cornerBend_of_le ha hb ⟨le_rfl, ha.le⟩]
  simp only [sub_self, mul_zero, add_zero, Prod.mk.injEq, true_and,
    div_self (sub_pos.2 ha).ne', mul_one]
  ring

variable (hc : 0 < c) (hT : c < T)
include hc hT

/-- The half strip goes into the half strip of height `T`. -/
theorem cornerBend_mem (hv : v ∈ Ici a ×ˢ Icc (0 : ℝ) 1) :
    cornerBend a a₁ b c T v ∈ Ici a ×ˢ Icc 0 T := by
  obtain ⟨hs : a ≤ v.1, h0, h1⟩ := hv
  rcases le_or_gt v.1 a₁ with hle | hgt
  · rw [cornerBend_of_le ha hb ⟨hs, hle⟩]
    have hl : (a₁ - v.1) / (a₁ - a) ≤ 1 := (div_le_one (sub_pos.2 ha)).2 (by linarith)
    have hl0 : 0 ≤ (a₁ - v.1) / (a₁ - a) := div_nonneg (by linarith) (sub_pos.2 ha).le
    refine ⟨le_add_of_nonneg_right (mul_nonneg h0 (sub_nonneg.2 hs)), ?_, ?_⟩
    · have := mul_nonneg (sub_nonneg.2 h1) (mul_nonneg hc.le hl0)
      nlinarith
    · have : c * ((a₁ - v.1) / (a₁ - a)) ≤ T := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h1)]
  · obtain ⟨k, hk, he, -⟩ := cornerBend_of_ge (c := c) (T := T) ha hb hgt.le
    rw [he]
    refine ⟨?_, by nlinarith, by nlinarith⟩
    show a ≤ (1 - v.2) * k + v.2 * v.1
    nlinarith [mul_le_mul_of_nonneg_left hk (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hs h0]

/-- The fold is one to one. -/
theorem injOn_cornerBend : InjOn (cornerBend a a₁ b c T) (Ici a ×ˢ Icc (0 : ℝ) 1) := by
  have h1 : 0 < a₁ - a := sub_pos.2 ha
  have h2 : 0 < b - a₁ := sub_pos.2 hb
  have hT0 : 0 < T := hc.trans hT
  -- the near part
  have near : ∀ {s τ s' τ' : ℝ}, s ∈ Icc a a₁ → s' ∈ Icc a a₁ → τ ∈ Icc (0 : ℝ) 1 →
      τ' ∈ Icc (0 : ℝ) 1 → cornerBend a a₁ b c T (s, τ) = cornerBend a a₁ b c T (s', τ') →
      s = s' ∧ τ = τ' := fun {s τ s' τ'} hs hs' hτ hτ' he => by
    rw [cornerBend_of_le ha hb hs, cornerBend_of_le ha hb hs', Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    simp only [mul_div_assoc', mul_comm (1 - τ) _, mul_comm (1 - τ') _] at e2
    have e3 : T * τ * (a₁ - a) + c * (a₁ - s) * (1 - τ) =
        T * τ' * (a₁ - a) + c * (a₁ - s') * (1 - τ') := by
      field_simp at e2
      linarith
    have key : (τ - τ') * ((T - c) * (a₁ - a) + c * (s' - a)) + (s' - s) * c * (1 - τ) = 0 := by
      linear_combination e3
    by_cases hττ : τ = τ'
    · subst hττ
      refine ⟨?_, rfl⟩
      rcases mul_eq_mul_left_iff.1 (add_left_cancel e1) with h | h
      · linarith
      · subst h
        simp only [mul_zero, sub_zero, mul_one, zero_mul, zero_add] at e3
        have := mul_left_cancel₀ hc.ne' e3
        linarith
    · exfalso
      rcases lt_or_gt_of_ne hττ with hlt | hlt
      · have hpos : 0 < τ' := lt_of_le_of_lt hτ.1 hlt
        have hss : s' - a ≤ s - a := by
          by_contra hcon
          nlinarith [mul_lt_mul_of_pos_left (not_le.1 hcon) hpos,
            mul_le_mul_of_nonneg_right hlt.le (sub_nonneg.2 hs.1)]
        nlinarith [mul_pos (sub_pos.2 hlt) (mul_pos (sub_pos.2 hT) h1),
          mul_nonneg (sub_pos.2 hlt).le (mul_nonneg hc.le (sub_nonneg.2 hs'.1)),
          mul_nonneg (mul_nonneg (sub_nonneg.2 hss) hc.le) (sub_nonneg.2 hτ.2)]
      · have hpos : 0 < τ := lt_of_le_of_lt hτ'.1 hlt
        have hss : s - a ≤ s' - a := by
          by_contra hcon
          nlinarith [mul_lt_mul_of_pos_left (not_le.1 hcon) hpos,
            mul_le_mul_of_nonneg_right hlt.le (sub_nonneg.2 hs'.1)]
        nlinarith [mul_pos (sub_pos.2 hlt) (mul_pos (sub_pos.2 hT) h1),
          mul_nonneg (sub_pos.2 hlt).le (mul_nonneg hc.le (sub_nonneg.2 hs'.1)),
          mul_nonneg (mul_nonneg (sub_nonneg.2 hss) hc.le) (sub_nonneg.2 hτ.2)]
  -- the far part
  have far : ∀ {s τ s' τ' : ℝ}, a₁ ≤ s → a₁ ≤ s' → τ ∈ Icc (0 : ℝ) 1 →
      cornerBend a a₁ b c T (s, τ) = cornerBend a a₁ b c T (s', τ') →
      s = s' ∧ τ = τ' := fun {s τ s' τ'} hs hs' hτ he => by
    obtain ⟨k, -, hk, hkb, hkb'⟩ := cornerBend_of_ge (v := (s, τ)) (c := c) (T := T) ha hb hs
    obtain ⟨k', -, hk', hkc, hkc'⟩ := cornerBend_of_ge (v := (s', τ')) (c := c) (T := T) ha hb hs'
    rw [hk, hk', Prod.mk.injEq] at he
    obtain rfl : τ = τ' := mul_left_cancel₀ hT0.ne' he.2
    refine ⟨?_, rfl⟩
    have hK : 0 < (b - a) / (b - a₁) := div_pos (by linarith) h2
    have hmono : ∀ {u u' k k' : ℝ}, u < u' → (b ≤ u → k = u) →
        (u ≤ b → k = b - (b - u) * ((b - a) / (b - a₁))) → (b ≤ u' → k' = u') →
        (u' ≤ b → k' = b - (b - u') * ((b - a) / (b - a₁))) → k < k' := by
      intro u u' k k' huu e1 e2 e3 e4
      rcases le_or_gt b u with hu | hu
      · rw [e1 hu, e3 (hu.trans huu.le)]
        exact huu
      rcases le_or_gt b u' with hu' | hu'
      · rw [e2 hu.le, e3 hu']
        nlinarith
      · rw [e2 hu.le, e4 hu'.le]
        nlinarith
    simp only at hkb hkb' hkc hkc' he
    rcases lt_trichotomy s s' with hlt | heq | hlt
    · have := hmono hlt hkb hkb' hkc hkc'
      nlinarith [mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left hlt.le hτ.1, mul_pos (sub_pos.2 this) (sub_pos.2 hlt)]
    · exact heq
    · have := hmono hlt hkc hkc' hkb hkb'
      nlinarith [mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left hlt.le hτ.1, mul_pos (sub_pos.2 this) (sub_pos.2 hlt)]
  -- across
  have cross : ∀ {s τ s' τ' : ℝ}, s ∈ Icc a a₁ → a₁ < s' → τ ∈ Icc (0 : ℝ) 1 →
      τ' ∈ Icc (0 : ℝ) 1 → cornerBend a a₁ b c T (s, τ) ≠ cornerBend a a₁ b c T (s', τ') := by
    intro s τ s' τ' hs hs' hτ hτ' he
    obtain ⟨k, hk, hk', hkb, hkb'⟩ :=
      cornerBend_of_ge (v := (s', τ')) (c := c) (T := T) ha hb hs'.le
    rw [cornerBend_of_le ha hb hs, hk', Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    have hle : τ ≤ τ' := by
      have : 0 ≤ (1 - τ) * (c * ((a₁ - s) / (a₁ - a))) :=
        mul_nonneg (sub_nonneg.2 hτ.2) (mul_nonneg hc.le (div_nonneg (by linarith [hs.2]) h1.le))
      nlinarith
    have hka : a < k := by
      simp only at hkb hkb'
      rcases le_or_gt b s' with h | h
      · rw [hkb h]; linarith
      · rw [hkb' h.le, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', mul_div_assoc', div_lt_iff₀ h2]
        exact (mul_lt_mul_of_pos_right (by linarith) (by linarith)).trans_eq (mul_comm _ _)
    simp only at e1
    nlinarith [mul_le_mul_of_nonneg_left hs.2 hτ.1, mul_le_mul_of_nonneg_left hs'.le hτ'.1,
      mul_le_mul_of_nonneg_right hle h1.le, mul_nonneg (sub_nonneg.2 hτ'.2) (sub_pos.2 hka).le,
      mul_pos (sub_pos.2 hka) (sub_pos.2 hs')]
  rintro ⟨s, τ⟩ ⟨hs, hτ⟩ ⟨s', τ'⟩ ⟨hs', hτ'⟩ he
  simp only at hτ hτ'
  rcases le_or_gt s a₁ with h | h <;> rcases le_or_gt s' a₁ with h' | h'
  · exact Prod.ext (near ⟨hs, h⟩ ⟨hs', h'⟩ hτ hτ' he).1 (near ⟨hs, h⟩ ⟨hs', h'⟩ hτ hτ' he).2
  · exact absurd he (cross ⟨hs, h⟩ h' hτ hτ')
  · exact absurd he.symm (cross ⟨hs', h'⟩ h hτ' hτ)
  · exact Prod.ext (far h.le h'.le hτ he).1 (far h.le h'.le hτ he).2

/-- The fold is onto. -/
theorem surjOn_cornerBend :
    SurjOn (cornerBend a a₁ b c T) (Ici a ×ˢ Icc (0 : ℝ) 1) (Ici a ×ˢ Icc 0 T) := by
  rintro ⟨u, h⟩ ⟨hu : a ≤ u, hh0 : 0 ≤ h, hhT : h ≤ T⟩
  have h1 : 0 < a₁ - a := sub_pos.2 ha
  have hT0 : 0 < T := hc.trans hT
  by_cases hfar : a + h / T * (a₁ - a) ≤ u
  · have hτ : h / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hh0 hT0.le, (div_le_one hT0).2 hhT⟩
    set B := max b u
    have hb0 : (cornerBend a a₁ b c T (a₁, h / T)).1 = a + h / T * (a₁ - a) := by
      rw [cornerBend_of_le ha hb ⟨ha.le, le_rfl⟩]
    have hB : (cornerBend a a₁ b c T (B, h / T)).1 = B := by
      rw [cornerBend_of_right_le ha hb (le_max_left _ _)]
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (hb.le.trans (le_max_left _ _))
      ((continuous_cornerBend (a := a) (a₁ := a₁) (b := b) (c := c) (T := T)).comp
        (continuous_id.prodMk continuous_const)).fst.continuousOn
      (show u ∈ Icc (cornerBend a a₁ b c T (a₁, h / T)).1 (cornerBend a a₁ b c T (B, h / T)).1 by
        rw [hb0, hB]; exact ⟨hfar, le_max_right _ _⟩)
    refine ⟨(s, h / T), ⟨ha.le.trans hs.1, hτ⟩, ?_⟩
    obtain ⟨k, -, hk, -⟩ := cornerBend_of_ge (v := (s, h / T)) (c := c) (T := T) ha hb hs.1
    refine Prod.ext hse ?_
    rw [hk]
    exact mul_div_cancel₀ _ hT0.ne'
  rw [not_le] at hfar
  set w := (u - a) / (a₁ - a)
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.2 hu) h1.le
  have hwh : w < h / T := by rw [div_lt_iff₀ h1]; linarith
  have hw1 : w ≤ 1 := hwh.le.trans ((div_le_one hT0).2 hhT)
  have hua : u - a = w * (a₁ - a) := (div_mul_cancel₀ _ h1.ne').symm
  rcases hw0.lt_or_eq with hwpos | hweq
  · let G : ℝ → ℝ := fun τ => T * τ + (1 - τ) * (c * (1 - w / τ))
    have hG : ContinuousOn G (Icc w 1) := fun τ hτ => by
      have : τ ≠ 0 := (hwpos.trans_le hτ.1).ne'
      exact (by fun_prop (disch := assumption) : ContinuousAt G τ).continuousWithinAt
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc hw1 hG (show h ∈ Icc (G w) (G 1) by
      simp only [G, div_self hwpos.ne', sub_self, mul_zero, add_zero, mul_one, zero_mul]
      rw [lt_div_iff₀ hT0] at hwh
      exact ⟨by linarith, hhT⟩)
    have hτ0 : 0 < τ := hwpos.trans_le hτ.1
    have hwτ : w / τ ≤ 1 := (div_le_one hτ0).2 hτ.1
    have hs : a + (u - a) / τ ∈ Icc a a₁ := by
      refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hu) hτ0.le), ?_⟩
      rw [hua, mul_div_right_comm]
      nlinarith
    refine ⟨(a + (u - a) / τ, τ), ⟨hs.1, hτ0.le, hτ.2⟩, ?_⟩
    rw [cornerBend_of_le ha hb hs]
    refine Prod.ext ?_ ?_
    · simp only [add_sub_cancel_left]
      rw [mul_div_cancel₀ _ hτ0.ne']
      ring
    · rw [← hτe]
      simp only [G]
      rw [show a₁ - (a + (u - a) / τ) = (a₁ - a) - (u - a) / τ by ring, hua]
      field_simp
  · have hua' : u = a := by rw [← hweq, zero_mul] at hua; linarith
    subst hua'
    rcases le_or_gt h c with hhc | hhc
    · refine ⟨(a₁ - (a₁ - u) * (h / c), 0), ⟨?_, by simp⟩, ?_⟩
      · show u ≤ a₁ - (a₁ - u) * (h / c)
        have : h / c ≤ 1 := (div_le_one hc).2 hhc
        nlinarith
      · rw [cornerBend_of_le ha hb ⟨by
            have : h / c ≤ 1 := (div_le_one hc).2 hhc
            show u ≤ a₁ - (a₁ - u) * (h / c)
            nlinarith, sub_le_self _ (mul_nonneg h1.le (div_nonneg hh0 hc.le))⟩]
        simp only [zero_mul, add_zero, sub_zero, one_mul, mul_zero, zero_add, sub_sub_cancel,
          Prod.mk.injEq, true_and]
        field_simp
    · refine ⟨(u, (h - c) / (T - c)), ⟨mem_Ici.2 le_rfl, div_nonneg (by linarith) (by linarith),
        (div_le_one (sub_pos.2 hT)).2 (by linarith)⟩, ?_⟩
      rw [cornerBend_left ha hb, mul_div_cancel₀ _ (sub_pos.2 hT).ne']
      exact Prod.ext rfl (by ring)

/-- The bottom goes onto the bottom and the wall up to `c`, and nothing else goes there. -/
theorem cornerBend_bottom_iff (hv : v ∈ Ici a ×ˢ Icc (0 : ℝ) 1) :
    ((cornerBend a a₁ b c T v).2 = 0 ∨
      (cornerBend a a₁ b c T v).1 = a ∧ (cornerBend a a₁ b c T v).2 ≤ c) ↔ v.2 = 0 := by
  obtain ⟨hs : a ≤ v.1, h0, h1'⟩ := hv
  constructor
  · intro h
    rcases le_or_gt v.1 a₁ with hle | hgt
    · rw [cornerBend_of_le ha hb ⟨hs, hle⟩] at h
      simp only at h
      have hl : 0 ≤ (a₁ - v.1) / (a₁ - a) := div_nonneg (by linarith) (sub_pos.2 ha).le
      rcases h with h | ⟨h, h'⟩
      · by_contra hne
        have hpos : 0 < v.2 := h0.lt_of_ne' hne
        by_cases hv1 : v.2 ≤ 1
        · nlinarith [mul_nonneg (sub_nonneg.2 hv1) (mul_nonneg hc.le hl),
            mul_pos (hc.trans hT) hpos]
        · exact absurd h1' hv1
      · by_contra hne
        have hpos : 0 < v.2 := h0.lt_of_ne' hne
        have hva : v.1 = a := by
          rcases mul_eq_zero.1 (show v.2 * (v.1 - a) = 0 by linarith) with e | e
          · exact absurd e hne
          · linarith
        rw [hva, div_self (sub_pos.2 ha).ne', mul_one] at h'
        nlinarith [mul_pos (sub_pos.2 hT) hpos]
    · obtain ⟨k, hk, he, -⟩ := cornerBend_of_ge (c := c) (T := T) ha hb hgt.le
      rw [he] at h
      simp only at h
      rcases h with h | ⟨h, -⟩
      · exact (mul_eq_zero.1 h).resolve_left (hc.trans hT).ne'
      · by_contra hne
        have hpos : 0 < v.2 := h0.lt_of_ne' hne
        nlinarith [mul_lt_mul_of_pos_left (ha.trans hgt) hpos,
          mul_le_mul_of_nonneg_left hk (sub_nonneg.2 h1')]
  · intro h
    rcases le_or_gt v.1 a₁ with hle | hgt
    · right
      rw [cornerBend_of_le ha hb ⟨hs, hle⟩, h]
      have hl : (a₁ - v.1) / (a₁ - a) ≤ 1 := (div_le_one (sub_pos.2 ha)).2 (by linarith)
      exact ⟨by simp, by simp only; nlinarith⟩
    · left
      obtain ⟨k, -, he, -⟩ := cornerBend_of_ge (c := c) (T := T) ha hb hgt.le
      rw [he, h]
      simp

omit hT in
/-- Of the bottom exactly what is beyond `a₁` stays on the bottom. -/
theorem cornerBend_bottom_zero_iff {s : ℝ} (hs : a ≤ s) :
    (cornerBend a a₁ b c T (s, 0)).2 = 0 ↔ a₁ ≤ s := by
  rcases le_or_gt s a₁ with hle | hgt
  · rw [cornerBend_of_le ha hb ⟨hs, hle⟩]
    simp only [mul_zero, sub_zero, one_mul, zero_add, mul_eq_zero, hc.ne', false_or,
      div_eq_zero_iff, (sub_pos.2 ha).ne', or_false, sub_eq_zero]
    exact ⟨fun h => h.le, fun h => le_antisymm h hle⟩
  · obtain ⟨k, -, he, -⟩ := cornerBend_of_ge (v := (s, 0)) (c := c) (T := T) ha hb hgt.le
    rw [he]
    simp [hgt.le]

omit hc hT in
theorem cornerBend_corner : cornerBend a a₁ b c T (a₁, 0) = (a, 0) := by
  rw [cornerBend_of_le ha hb ⟨ha.le, le_rfl⟩]
  simp

end Corner

end Canon.Sutured

end
