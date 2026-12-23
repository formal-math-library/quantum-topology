import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Distances forwards round the circle

`circleGap a b` is how far one goes forwards round `ℝ/ℤ` from `a` to reach `b`, a full turn when
they agree. It orders the points of the circle as seen from `a`.
-/

noncomputable section

namespace Canon

/-- The distance forwards round the circle `ℝ/ℤ` from `a` to `b`, in `(0, 1]`. -/
def circleGap (a b : ℝ) : ℝ := 1 - Int.fract (a - b)

lemma circleGap_pos (a b : ℝ) : 0 < circleGap a b := sub_pos.2 (Int.fract_lt_one _)

lemma circleGap_le_one (a b : ℝ) : circleGap a b ≤ 1 := by
  have := Int.fract_nonneg (a - b)
  unfold circleGap
  linarith

lemma exists_add_circleGap (a b : ℝ) : ∃ k : ℤ, a + circleGap a b = b + k :=
  ⟨⌊a - b⌋ + 1, by unfold circleGap Int.fract; push_cast; ring⟩

lemma circleGap_eq {a b d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) (h : ∃ k : ℤ, a + d = b + k) :
    circleGap a b = d := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := exists_add_circleGap a b
  have := circleGap_pos a b
  have := circleGap_le_one a b
  have : ((k - l : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have : ((-1 : ℤ) : ℝ) < ((k - l : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at *
  obtain rfl : k = l := by omega
  linarith

lemma circleGap_eq_one {a b : ℝ} (h : ∃ k : ℤ, a = b + k) : circleGap a b = 1 :=
  circleGap_eq one_pos le_rfl (h.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩)

@[simp] lemma circleGap_self (a : ℝ) : circleGap a a = 1 := circleGap_eq_one ⟨0, by simp⟩

lemma exists_eq_add_of_circleGap_eq {a b c : ℝ} (h : circleGap a b = circleGap a c) :
    ∃ k : ℤ, b = c + k := by
  obtain ⟨k, hk⟩ := exists_add_circleGap a b
  obtain ⟨l, hl⟩ := exists_add_circleGap a c
  exact ⟨l - k, by push_cast; linarith⟩

lemma circleGap_add {a b c : ℝ} (h : circleGap a b + circleGap b c ≤ 1) :
    circleGap a c = circleGap a b + circleGap b c := by
  obtain ⟨k, hk⟩ := exists_add_circleGap a b
  obtain ⟨l, hl⟩ := exists_add_circleGap b c
  exact circleGap_eq (add_pos (circleGap_pos a b) (circleGap_pos b c)) h
    ⟨k + l, by push_cast; linarith⟩

lemma circleGap_sub {a b c : ℝ} (h : circleGap a b < circleGap a c) :
    circleGap b c = circleGap a c - circleGap a b := by
  obtain ⟨k, hk⟩ := exists_add_circleGap a b
  obtain ⟨l, hl⟩ := exists_add_circleGap a c
  have := circleGap_pos a b
  have := circleGap_le_one a c
  exact circleGap_eq (by linarith) (by linarith) ⟨l - k, by push_cast; linarith⟩

lemma circleGap_add_int_right (a b : ℝ) (k : ℤ) : circleGap a (b + k) = circleGap a b := by
  rw [circleGap, circleGap, show a - (b + (k : ℝ)) = a - b + ((-k : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast]

lemma circleGap_add_int_left (a b : ℝ) (k : ℤ) : circleGap (a + k) b = circleGap a b := by
  rw [circleGap, circleGap, show a + (k : ℝ) - b = a - b + (k : ℝ) by ring, Int.fract_add_intCast]

lemma circleGap_lt_one {a b : ℝ} (h : ¬ ∃ k : ℤ, a = b + k) : circleGap a b < 1 :=
  (circleGap_le_one a b).lt_of_ne fun h₁ => h <| by
    obtain ⟨k, hk⟩ := exists_add_circleGap a b
    exact ⟨k - 1, by push_cast; linarith⟩

lemma circleGap_swap {a b : ℝ} (h : ¬ ∃ k : ℤ, a = b + k) :
    circleGap b a = 1 - circleGap a b := by
  obtain ⟨k, hk⟩ := exists_add_circleGap a b
  have := circleGap_pos a b
  have := circleGap_lt_one h
  exact circleGap_eq (by linarith) (by linarith) ⟨1 - k, by push_cast; linarith⟩

/-- An increasing map that commutes with whole turns keeps the circular order. -/
lemma circleGap_lt_of_strictMono {h : ℝ → ℝ} (hh : StrictMono h)
    (hk : ∀ (t : ℝ) (k : ℤ), h (t + k) = h t + k) {a b c : ℝ}
    (hlt : circleGap a b < circleGap a c) :
    circleGap (h a) (h b) < circleGap (h a) (h c) := by
  have key : ∀ b, circleGap (h a) (h b) = h (a + circleGap a b) - h a := fun b => by
    obtain ⟨k, hb⟩ := exists_add_circleGap a b
    refine circleGap_eq (sub_pos.2 (hh (by linarith [circleGap_pos a b]))) ?_ ⟨k, ?_⟩
    · have := hh.monotone (show a + circleGap a b ≤ a + ((1 : ℤ) : ℝ) by
        push_cast; linarith [circleGap_le_one a b])
      rw [hk] at this
      push_cast at this
      linarith
    · rw [hb, hk]
      ring
  rw [key, key]
  linarith [hh (show a + circleGap a b < a + circleGap a c by linarith)]

lemma circleGap_eq_sub_floor {a b : ℝ} (h : ¬ ∃ k : ℤ, a = b + k) :
    circleGap a b = b - a - ⌊b - a⌋ := by
  obtain ⟨k, hk⟩ := exists_add_circleGap a b
  have := circleGap_pos a b
  have := circleGap_lt_one h
  rw [show ⌊b - a⌋ = -k from Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
  push_cast
  linarith

/-- The circular order of three points depends only on the whole parts of their differences. -/
lemma circleGap_lt_iff {a b c : ℝ} (hb : ¬ ∃ k : ℤ, a = b + k) (hc : ¬ ∃ k : ℤ, a = c + k) :
    circleGap a b < circleGap a c ↔ ⌊b - c⌋ < ⌊b - a⌋ - ⌊c - a⌋ := by
  rw [circleGap_eq_sub_floor hb, circleGap_eq_sub_floor hc, Int.floor_lt, Int.cast_sub]
  constructor <;> intro h <;> linarith

/-- From `a`, a nearby point ahead comes before every point away from the interval between. -/
lemma circleGap_lt_of_window {a b c l r : ℝ} (hl : l ≤ a) (hab : a < b) (hr : b ≤ r)
    (hlr : r < l + 1) (hc : ∀ k : ℤ, c + k ∉ Set.Icc l r) :
    circleGap a b < circleGap a c := by
  rw [circleGap_eq (d := b - a) (sub_pos.2 hab) (by linarith) ⟨0, by simp⟩]
  by_contra h
  obtain ⟨k, hk⟩ := exists_add_circleGap a c
  have := circleGap_pos a c
  exact hc k ⟨by linarith [not_lt.1 h], by linarith [not_lt.1 h]⟩

/-- As `circleGap_lt_of_window`, when the other point may also be `a` itself. -/
lemma circleGap_lt_of_eq_or_notMem {a b c l r : ℝ} (hl : l ≤ a) (hab : a < b) (hr : b ≤ r)
    (hlr : r < l + 1) (hc : c = a ∨ ∀ k : ℤ, c + k ∉ Set.Icc l r) :
    circleGap a b < circleGap a c := by
  obtain rfl | hc := hc
  · rw [circleGap_self, circleGap_eq (d := b - c) (sub_pos.2 hab) (by linarith) ⟨0, by simp⟩]
    linarith
  · exact circleGap_lt_of_window hl hab hr hlr hc

/-- Finitely many separate points on circles have a successor map: it sends each to the first one
forwards from it on its circle, and is bijective. -/
theorem exists_equiv_next {α ι : Type*} [Finite α] (v : α → ι × ℝ)
    (hinj : ∀ x y, (v x).1 = (v y).1 → (∃ k : ℤ, (v x).2 = (v y).2 + k) → x = y) :
    ∃ s : α ≃ α, ∀ x, (v (s x)).1 = (v x).1 ∧
      ∀ z, (v z).1 = (v x).1 → circleGap (v x).2 (v (s x)).2 ≤ circleGap (v x).2 (v z).2 := by
  classical
  have := Fintype.ofFinite α
  choose σ hσ₁ hσ₂ using fun x => (Finset.univ.filter fun z => (v z).1 = (v x).1).exists_min_image
    (fun z => circleGap (v x).2 (v z).2) ⟨x, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
  have hσ : Function.Injective σ := by
    intro x y h
    by_contra hne
    have hxy : (v y).1 = (v x).1 := by rw [← hσ₁ x, h, hσ₁ y]
    have hxy' : ¬ ∃ k : ℤ, (v x).2 = (v y).2 + k := fun hk => hne (hinj x y hxy.symm hk)
    rcases (hσ₂ x y hxy).eq_or_lt with h₁ | h₁
    · have hy : σ x = y :=
        hinj (σ x) y ((hσ₁ x).trans hxy.symm) (exists_eq_add_of_circleGap_eq h₁)
      have h₂ := hσ₂ y x hxy.symm
      rw [← h, hy, circleGap_self] at h₂
      exact (circleGap_lt_one fun ⟨k, hk⟩ => hxy' ⟨-k, by push_cast; linarith⟩).not_ge h₂
    · have hz := circleGap_sub h₁
      have hyz : ¬ ∃ k : ℤ, (v (σ x)).2 = (v y).2 + k := fun ⟨k, hk⟩ => by
        rw [hk, circleGap_add_int_right] at h₁
        exact lt_irrefl _ h₁
      have h₂ := hσ₂ y x hxy.symm
      rw [← h, circleGap_swap hxy', circleGap_swap hyz, hz] at h₂
      linarith [circleGap_pos (v x).2 (v (σ x)).2]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ), fun x => ⟨hσ₁ x, hσ₂ x⟩⟩

end Canon
