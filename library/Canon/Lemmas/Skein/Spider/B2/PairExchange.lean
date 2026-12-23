/-
Crossing the merged chords of a matching.
-/
import Canon.Lemmas.Skein.Spider.B2.MergePictures

/-!
# Exchanging the points of the merged pairs

When merges on a coloured matching show no elliptic picture, exchanging the two points of every
merged pair gives a coloured matching in which the chords of every pair cross.

* `Skein.B2.Clean`: the pairs show no elliptic picture.
* `Skein.B2.swapPairs`, `Skein.B2.conjPairs`: the exchange.
* `Skein.B2.Clean.good_conjPairs`, `Skein.B2.Clean.crosses_conjPairs_self`: the result.
-/

namespace Skein.B2

open Strand

/-- Pairs of single points whose merges show no elliptic picture. -/
structure Clean (P : ℕ → Prop) (w : List Strand) (f : ℕ → ℕ) : Prop where
  good : Good w f
  singles : ∀ p, P p → SinglesAt w p
  sep : ∀ p, P p → ¬ P (p + 1)
  short : ∀ p, P p → f p ≠ p + 1
  uncrossed : ∀ p, P p → ¬ Crosses f p (p + 1)
  noCommon : ∀ p, P p → NoCommon f p
  band : ∀ p q, P p → P q → p + 2 ≤ q → ¬(f (p + 1) = q ∧ f p = q + 1)
  outside : ∀ p q, P p → P q → p + 2 ≤ q → ¬(f (p + 1) = q ∧ Crosses f p (q + 1))
  inside : ∀ p q, P p → P q → p + 2 ≤ q → ¬(f p = q + 1 ∧ Crosses f (p + 1) q)
  circle : ∀ p q r, P p → P q → P r → p + 2 ≤ q → q + 2 ≤ r →
    ¬(f (p + 1) = q ∧ f (q + 1) = r ∧ f p = r + 1)

/-- Two points form one of the pairs. -/
def Joined (P : ℕ → Prop) (u v : ℕ) : Prop :=
  (P u ∧ v = u + 1) ∨ (P v ∧ u = v + 1)

/-- A pair has an end on each of two chords. -/
def SharePair (P : ℕ → Prop) (f : ℕ → ℕ) (a b : ℕ) : Prop :=
  Joined P a b ∨ Joined P a (f b) ∨ Joined P (f a) b ∨ Joined P (f a) (f b)

open Classical in
/-- The exchange of the two points of every pair. -/
noncomputable def swapPairs (P : ℕ → Prop) (x : ℕ) : ℕ :=
  if P x then x + 1 else if ∃ p, P p ∧ x = p + 1 then x - 1 else x

/-- The matching with the ends of every pair exchanged. -/
noncomputable def conjPairs (P : ℕ → Prop) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  swapPairs P (f (swapPairs P x))

variable {P : ℕ → Prop} {w : List Strand} {f : ℕ → ℕ} {a b c p q r u v z : ℕ}

/-- Joining two points is symmetric. -/
theorem Joined.symm (h : Joined P u v) : Joined P v u :=
  Or.symm h

/-- The crossing of two chords is the parity of the comparisons of their ends. -/
theorem crosses_iff_parity (h₁ : b ≠ a) (h₂ : b ≠ f a) (h₃ : f b ≠ a) (h₄ : f b ≠ f a) :
    Crosses f a b ↔ ¬((((a < b) ↔ (a < f b)) ↔ (f a < b)) ↔ (f a < f b)) := by
  simp only [Crosses, Inside]
  omega

namespace Clean

variable (h : Clean P w f)
include h

omit h in
/-- A point is the first or the second of a pair, or outside the pairs. -/
theorem swapPairs_cases (x : ℕ) : (P x ∧ swapPairs P x = x + 1) ∨
    (∃ p, P p ∧ ¬ P x ∧ x = p + 1 ∧ swapPairs P x = p) ∨
    (¬ P x ∧ (∀ p, P p → x ≠ p + 1) ∧ swapPairs P x = x) := by
  by_cases hx : P x
  · exact .inl ⟨hx, by simp [swapPairs, hx]⟩
  by_cases hx' : ∃ p, P p ∧ x = p + 1
  · obtain ⟨p, hp, rfl⟩ := hx'
    exact .inr (.inl ⟨p, hp, hx, rfl, by simp [swapPairs, hx, show ∃ p', P p' ∧ p = p' from
      ⟨p, hp, rfl⟩]⟩)
  · exact .inr (.inr ⟨hx, fun p hp e => hx' ⟨p, hp, e⟩, by simp [swapPairs, hx, hx']⟩)

omit h in
/-- The exchange at the first point of a pair. -/
theorem swapPairs_fst (hp : P p) : swapPairs P p = p + 1 := by simp [swapPairs, hp]

/-- The exchange at the second point of a pair. -/
theorem swapPairs_snd (hp : P p) : swapPairs P (p + 1) = p := by
  simp [swapPairs, h.sep p hp, hp]

/-- The exchange is an involution. -/
theorem swapPairs_swapPairs (x : ℕ) : swapPairs P (swapPairs P x) = x := by
  rcases swapPairs_cases (P := P) x with ⟨hx, e⟩ | ⟨p, hp, -, rfl, e⟩ | ⟨-, -, e⟩
  · rw [e, h.swapPairs_snd hx]
  · rw [e, swapPairs_fst hp]
  · rw [e, e]

/-- Outside single letters nothing is exchanged. -/
theorem getElem?_swapPairs (x : ℕ) : w[swapPairs P x]? = w[x]? := by
  rcases swapPairs_cases (P := P) x with ⟨hx, e⟩ | ⟨p, hp, -, rfl, e⟩ | ⟨-, -, e⟩
  · rw [e, (h.singles x hx).1, (h.singles x hx).2]
  · rw [e, (h.singles p hp).1, (h.singles p hp).2]
  · rw [e]

/-- The exchange changes the order exactly at the pairs. -/
theorem swapPairs_lt_iff (x y : ℕ) :
    swapPairs P x < swapPairs P y ↔ ¬(x < y ↔ Joined P x y) := by
  rcases swapPairs_cases (P := P) x with ⟨hx, ex⟩ | ⟨p, hp, hx, hpx, ex⟩ | ⟨hx, hpx, ex⟩ <;>
  rcases swapPairs_cases (P := P) y with ⟨hy, ey⟩ | ⟨p', hp', hy, hpy, ey⟩ | ⟨hy, hpy, ey⟩ <;>
  simp only [Joined, hx, hy, ex, ey, true_and, false_and, or_false, false_or, iff_false,
    not_not]
  · have : y ≠ x + 1 := fun e => h.sep x hx (e ▸ hy)
    have : x ≠ y + 1 := fun e => h.sep y hy (e ▸ hx)
    omega
  · have : x ≠ p' + 1 := fun e => h.sep p' hp' (e ▸ hx)
    have : p' ≠ x + 1 := fun e => h.sep x hx (e ▸ hp')
    omega
  · have := hpy x hx
    omega
  · have : y ≠ p + 1 := fun e => h.sep p hp (e ▸ hy)
    have : p ≠ y + 1 := fun e => h.sep y hy (e ▸ hp)
    omega
  · have : p' ≠ p + 1 := fun e => h.sep p hp (e ▸ hp')
    have : p ≠ p' + 1 := fun e => h.sep p' hp' (e ▸ hp)
    omega
  · have := hpy p hp
    have : y ≠ p := fun e => hy (e ▸ hp)
    omega
  · have := hpx y hy
    have : x ≠ y := fun e => hx (e ▸ hy)
    omega
  · have := hpx p' hp'
    have : x ≠ p' := fun e => hx (e ▸ hp')
    omega

/-- A point forms a pair with one point at most. -/
theorem joined_unique (h₁ : Joined P u v) (h₂ : Joined P u z) : v = z := by
  rcases h₁ with ⟨hu, rfl⟩ | ⟨hv, rfl⟩ <;> rcases h₂ with ⟨hu', rfl⟩ | ⟨hz, e⟩
  · rfl
  · exact absurd (e ▸ hu) (h.sep z hz)
  · exact absurd hu' (h.sep v hv)
  · omega

/-- The points of a pair are single. -/
theorem single_of_joined (hj : Joined P u v) : w[u]? = some single := by
  rcases hj with ⟨hu, -⟩ | ⟨hv, rfl⟩
  · exact (h.singles u hu).1
  · exact (h.singles v hv).2

/-- Joined points are below the length of the word. -/
theorem lt_of_joined (hj : Joined P u v) : u < w.length ∧ v < w.length :=
  ⟨(List.getElem?_eq_some_iff.1 (h.single_of_joined hj)).1,
    (List.getElem?_eq_some_iff.1 (h.single_of_joined hj.symm)).1⟩

/-- Points of a joined pair are on chords that do not cross. -/
theorem not_crosses_of_joined (hj : Joined P u v) : ¬ Crosses f u v := by
  rcases hj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact h.uncrossed u hu
  · intro hc
    exact h.uncrossed v hv ((h.good.matching.crosses_comm
      (h.good.matching.lt_of_crosses hc).1 (h.good.matching.lt_of_crosses hc).2).1 hc)

/-- Chords with a common pair do not cross. -/
theorem not_crosses_of_sharePair (hj : SharePair P f a b) : ¬ Crosses f a b := by
  rcases hj with hj | hj | hj | hj
  · exact h.not_crosses_of_joined hj
  all_goals
    intro hc
    refine h.not_crosses_of_joined hj ?_
    simpa [h.good.matching.crosses_apply_left, h.good.matching.crosses_apply_right] using hc

/-- No two pairs join the same two chords. -/
theorem twice (hne : b ≠ f a) (h₁ : Joined P a b) (h₂ : Joined P (f a) (f b)) : False := by
  have hm := h.good.matching
  have key : ∀ p q, P p → P q → p + 2 ≤ q →
      (f p = q ∧ f (p + 1) = q + 1) ∨ (f p = q + 1 ∧ f (p + 1) = q) → False := by
    rintro p q hp hq hpq (⟨e, e'⟩ | ⟨e, e'⟩)
    · refine h.uncrossed p hp ?_
      simp only [Crosses, Inside, e, e']
      omega
    · exact h.band p q hp hq hpq ⟨e', e⟩
  have core : ∀ p q, P p → P q →
      (f p = q ∧ f (p + 1) = q + 1) ∨ (f p = q + 1 ∧ f (p + 1) = q) → p ≠ q → False := by
    intro p q hp hq e hpq
    have := h.sep p hp
    have := h.sep q hq
    have n₁ : q ≠ p + 1 := fun e => by subst e; contradiction
    have n₂ : p ≠ q + 1 := fun e => by subst e; contradiction
    rcases Nat.lt_or_gt_of_ne hpq with hl | hl
    · exact key p q hp hq (by omega) e
    · refine key q p hq hp (by omega) ?_
      rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact .inl ⟨by rw [← e, hm.invol], by rw [← e', hm.invol]⟩
      · exact .inr ⟨by rw [← e', hm.invol], by rw [← e, hm.invol]⟩
  have hna := hm.ne a (h.lt_of_joined h₁).1
  rcases h₁ with ⟨hp, e⟩ | ⟨hp, e⟩ <;> rcases h₂ with ⟨hq, e'⟩ | ⟨hq, e'⟩
  · exact core a (f a) hp hq (.inl ⟨rfl, e ▸ e'⟩) hna.symm
  · exact core a (f b) hp hq (.inr ⟨e', e ▸ rfl⟩) fun e'' => hne (by rw [e'', hm.invol])
  · exact core b (f a) hp hq (.inr ⟨e', e ▸ rfl⟩) hne
  · exact core b (f b) hp hq (.inl ⟨rfl, e ▸ e'⟩) (hm.ne b (h.lt_of_joined (.inl ⟨hp, e⟩)).1).symm

/-- The exchange toggles the crossing of chords with a common pair. -/
theorem crosses_conjPairs_iff (h₁ : b ≠ a) (h₂ : b ≠ f a) :
    Crosses (conjPairs P f) (swapPairs P a) (swapPairs P b) ↔
      Crosses f a b ∨ SharePair P f a b := by
  have hm := h.good.matching
  have h₃ : f b ≠ a := fun e => h₂ (by rw [← e, hm.invol])
  have h₄ : f b ≠ f a := fun e => h₁ (hm.injective e)
  have hinj : Function.Injective (swapPairs P) :=
    Function.LeftInverse.injective h.swapPairs_swapPairs
  have hconj : ∀ x, conjPairs P f (swapPairs P x) = swapPairs P (f x) := fun x => by
    rw [conjPairs, h.swapPairs_swapPairs]
  have left : ∀ {u}, Joined P u b → Joined P u (f b) → False := fun j j' =>
    hm.ne b (h.lt_of_joined j).2 (h.joined_unique j j').symm
  have right : ∀ {v}, Joined P a v → Joined P (f a) v → False := fun j j' =>
    hm.ne a (h.lt_of_joined j).1 (h.joined_unique j.symm j'.symm).symm
  have t₁ : Joined P a b → Joined P (f a) (f b) → False := h.twice h₂
  have t₂ : Joined P a (f b) → Joined P (f a) b → False := fun j j' =>
    h.twice h₄ j (by rwa [hm.invol])
  have nc := fun j => h.not_crosses_of_sharePair (a := a) (b := b) j
  rw [crosses_iff_parity h₁ h₂ h₃ h₄] at nc ⊢
  rw [crosses_iff_parity (hinj.ne h₁) (by rw [hconj]; exact hinj.ne h₂)
    (by rw [hconj]; exact hinj.ne h₃) (by rw [hconj, hconj]; exact hinj.ne h₄)]
  simp only [hconj, h.swapPairs_lt_iff, SharePair] at nc ⊢
  have l₁ := left (u := a)
  have l₂ := left (u := f a)
  have r₁ := right (v := b)
  have r₂ := right (v := f b)
  clear left right
  generalize Joined P a b = j₁, Joined P a (f b) = j₂, Joined P (f a) b = j₃,
    Joined P (f a) (f b) = j₄, (a < b) = c₁, (a < f b) = c₂, (f a < b) = c₃,
    (f a < f b) = c₄ at *
  by_cases k₁ : j₁ <;> by_cases k₂ : j₂ <;> by_cases k₃ : j₃ <;> by_cases k₄ : j₄ <;>
    simp_all <;> tauto

/-- A pair and its chord to the other pair do not see crossing partners. -/
theorem not_crosses_partners (h₁ : Joined P u v) (h₂ : Joined P (f u) z) : ¬ Crosses f v z := by
  have hm := h.good.matching
  have key : ∀ {p q}, P p → P q → p + 2 ≤ q →
      (f p = q ∧ Crosses f (p + 1) (q + 1)) ∨ (f p = q + 1 ∧ Crosses f (p + 1) q) ∨
        (f (p + 1) = q ∧ Crosses f p (q + 1)) ∨ (f (p + 1) = q + 1 ∧ Crosses f p q) → False := by
    intro p q hp hq hpq e
    have := h.short p hp
    have := h.short q hq
    have : f q = p + 1 → f (p + 1) = q := fun e => by rw [← e, hm.invol]
    have : f (q + 1) = p + 1 → f (p + 1) = q + 1 := fun e => by rw [← e, hm.invol]
    have : f q = p → f p = q := fun e => by rw [← e, hm.invol]
    have : f (q + 1) = p → f p = q + 1 := fun e => by rw [← e, hm.invol]
    have : f (p + 1) = p → f p = p + 1 := fun e => by rw [← e, hm.invol, e]
    have : f (q + 1) = q → f q = q + 1 := fun e => by rw [← e, hm.invol, e]
    have : f p ≠ f (p + 1) := fun e => by have := hm.injective e; omega
    have : f q ≠ f (q + 1) := fun e => by have := hm.injective e; omega
    have := h.uncrossed p hp
    have := h.uncrossed q hq
    rcases e with ⟨e, hc⟩ | ⟨e, hc⟩ | ⟨e, hc⟩ | ⟨e, hc⟩
    · have : f q = p := by rw [← e, hm.invol]
      simp only [Crosses, Inside] at *
      omega
    · exact h.inside p q hp hq hpq ⟨e, hc⟩
    · exact h.outside p q hp hq hpq ⟨e, hc⟩
    · have : f (q + 1) = p + 1 := by rw [← e, hm.invol]
      simp only [Crosses, Inside] at *
      omega
  intro hc
  obtain ⟨hv, hz⟩ := hm.lt_of_crosses hc
  have hc' := (hm.crosses_comm hv hz).1 hc
  have hu := h.lt_of_joined h₁
  have := hm.ne u hu.1
  rcases h₁ with ⟨hp, e₁⟩ | ⟨hp, e₁⟩ <;> rcases h₂ with ⟨hq, e₂⟩ | ⟨hq, e₂⟩ <;>
    have s₁ := h.sep _ hp <;> have s₂ := h.sep _ hq <;> subst e₁
  · have hfu := hm.invol u
    rcases lt_trichotomy (f u) u with hl | hl | hl
    · have : f u + 1 ≠ u := fun e => s₂ (by rw [e]; exact hp)
      exact key hq hp (by omega) (.inl ⟨hfu, e₂ ▸ hc'⟩)
    · omega
    · have : u + 1 ≠ f u := fun e => s₁ (by rw [e]; exact hq)
      exact key hp hq (by omega) (.inl ⟨rfl, e₂ ▸ hc⟩)
  · have hfu : f (z + 1) = u := by rw [← e₂, hm.invol]
    rcases lt_trichotomy z u with hl | hl | hl
    · have : z + 1 ≠ u := fun e => s₂ (by rw [e]; exact hp)
      exact key hq hp (by omega) (.inr (.inr (.inl ⟨hfu, hc'⟩)))
    · exact absurd (hl ▸ e₂) (h.short u hp)
    · have : u + 1 ≠ z := fun e => s₁ (by rw [e]; exact hq)
      exact key hp hq (by omega) (.inr (.inl ⟨e₂, hc⟩))
  · subst e₂
    have hfu := hm.invol (v + 1)
    rcases lt_trichotomy (f (v + 1)) v with hl | hl | hl
    · have : f (v + 1) + 1 ≠ v := fun e => s₂ (by rw [e]; exact hp)
      exact key hq hp (by omega) (.inr (.inl ⟨hfu, hc'⟩))
    · exact h.short v hp (by rwa [hl] at hfu)
    · have : v + 1 ≠ f (v + 1) := fun e => s₁ (by rw [e]; exact hq)
      exact key hp hq (by omega) (.inr (.inr (.inl ⟨rfl, hc⟩)))
  · have hfu : f (z + 1) = v + 1 := by rw [← e₂, hm.invol]
    rcases lt_trichotomy z v with hl | hl | hl
    · have : z + 1 ≠ v := fun e => s₂ (by rw [e]; exact hp)
      exact key hq hp (by omega) (.inr (.inr (.inr ⟨hfu, hc'⟩)))
    · omega
    · have : v + 1 ≠ z := fun e => s₁ (by rw [e]; exact hq)
      exact key hp hq (by omega) (.inr (.inr (.inr ⟨e₂, hc⟩)))

/-- No three pairs join three chords in a circle. -/
theorem not_circle (h₁ : Joined P u v) (h₂ : Joined P (f v) z) (h₃ : Joined P (f z) (f u)) :
    False := by
  have hm := h.good.matching
  have offs : ∀ {x y}, Joined P x y → ∃ p i, P p ∧ i ≤ 1 ∧ y = p + i ∧ x = p + (1 - i) := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact ⟨x, 1, hx, le_rfl, rfl, rfl⟩
    · exact ⟨y, 0, hy, zero_le_one, rfl, rfl⟩
  have key : ∀ {p q r i j k}, P p → P q → P r → i ≤ 1 → j ≤ 1 → k ≤ 1 → p + 2 ≤ q → q + 2 ≤ r →
      f (p + i) = q + (1 - j) → f (q + j) = r + (1 - k) → f (r + k) = p + (1 - i) → False := by
    intro p q r i j k hp hq hr hi hj hk hpq hqr e₁ e₂ e₃
    have g₁ : f (q + (1 - j)) = p + i := by rw [← e₁, hm.invol]
    have g₂ : f (r + (1 - k)) = q + j := by rw [← e₂, hm.invol]
    have g₃ : f (p + (1 - i)) = r + k := by rw [← e₃, hm.invol]
    have := h.uncrossed p hp
    have := h.uncrossed q hq
    have := h.uncrossed r hr
    have hno := h.circle p q r hp hq hr hpq hqr
    simp only [Crosses, Inside] at *
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] at *
    all_goals omega
  obtain ⟨p, i, hp, hi, e₁, e₁'⟩ := offs h₁
  obtain ⟨q, j, hq, hj, e₂, e₂'⟩ := offs h₂
  obtain ⟨r, k, hr, hk, e₃, e₃'⟩ := offs h₃
  have a₁ : f (p + i) = q + (1 - j) := by rw [← e₁, e₂']
  have a₂ : f (q + j) = r + (1 - k) := by rw [← e₂, e₃']
  have a₃ : f (r + k) = p + (1 - i) := by rw [← e₃, hm.invol, e₁']
  have ne : ∀ {p q i j}, P p → P q → i ≤ 1 → j ≤ 1 → f (p + i) = q + (1 - j) →
      p + 2 ≤ q ∨ q + 2 ≤ p := by
    intro p q i j hp hq hi hj e
    have : q ≠ p + 1 := fun e => h.sep p hp (e ▸ hq)
    have : p ≠ q + 1 := fun e => h.sep q hq (e ▸ hp)
    have : q ≠ p := by
      rintro rfl
      have := hm.ne q (List.getElem?_eq_some_iff.1 (h.singles q hq).1).1
      have := hm.ne (q + 1) (List.getElem?_eq_some_iff.1 (h.singles q hq).2).1
      have := h.short q hq
      have : f (q + 1) = q → f q = q + 1 := fun e => by rw [← e, hm.invol, e]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] at e
      all_goals omega
    omega
  have flip : ∀ {x i y j}, i ≤ 1 → f (x + i) = y + (1 - j) → j ≤ 1 →
      f (y + (1 - j)) = x + (1 - (1 - i)) := fun hi e _ => by
    rw [← e, hm.invol]; omega
  have d₁ := ne hp hq hi hj a₁
  have d₂ := ne hq hr hj hk a₂
  have d₃ := ne hr hp hk hi a₃
  have b₁ := flip hi a₁ hj
  have b₂ := flip hj a₂ hk
  have b₃ := flip hk a₃ hi
  have hi' : 1 - i ≤ 1 := Nat.sub_le _ _
  have hj' : 1 - j ≤ 1 := Nat.sub_le _ _
  have hk' : 1 - k ≤ 1 := Nat.sub_le _ _
  rcases d₁ with d₁ | d₁ <;> rcases d₂ with d₂ | d₂ <;> rcases d₃ with d₃ | d₃
  · omega
  · exact key hp hq hr hi hj hk d₁ d₂ a₁ a₂ a₃
  · exact key hr hp hq hk hi hj d₃ d₁ a₃ a₁ a₂
  · exact key hp hr hq hi' hk' hj' d₃ d₂ b₃ b₂ b₁
  · exact key hq hr hp hj hk hi d₂ d₃ a₂ a₃ a₁
  · exact key hq hp hr hj' hi' hk' d₁ d₃ b₁ b₃ b₂
  · exact key hr hq hp hk' hj' hi' d₂ d₁ b₂ b₁ b₃
  · omega

/-- No three chords cross or share pairs pairwise. -/
theorem no_triangle (hab : b ≠ a ∧ b ≠ f a) (hbc : c ≠ b ∧ c ≠ f b) (hac : c ≠ a ∧ c ≠ f a)
    (k₁ : Crosses f a b ∨ SharePair P f a b) (k₂ : Crosses f b c ∨ SharePair P f b c)
    (k₃ : Crosses f a c ∨ SharePair P f a c) : False := by
  have hm := h.good.matching
  have dec : ∀ {x y}, SharePair P f x y →
      ∃ x' y', (x' = x ∨ x' = f x) ∧ (y' = y ∨ y' = f y) ∧ Joined P x' y' := by
    rintro x y (j | j | j | j)
    · exact ⟨x, y, .inl rfl, .inl rfl, j⟩
    · exact ⟨x, f y, .inl rfl, .inr rfl, j⟩
    · exact ⟨f x, y, .inr rfl, .inl rfl, j⟩
    · exact ⟨f x, f y, .inr rfl, .inr rfl, j⟩
  have jsymm : ∀ {x y}, SharePair P f x y → SharePair P f y x := by
    rintro x y (j | j | j | j)
    · exact .inl j.symm
    · exact .inr (.inr (.inl j.symm))
    · exact .inr (.inl j.symm)
    · exact .inr (.inr (.inr j.symm))
  have move : ∀ {x x' y y'}, (x' = x ∨ x' = f x) → (y' = y ∨ y' = f y) → Crosses f x y →
      Crosses f x' y' := by
    intro x x' y y' hx hy hc
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simpa [hm.crosses_apply_left, hm.crosses_apply_right] using hc
  have comm : ∀ {x y}, Crosses f x y → Crosses f y x := fun hc =>
    (hm.crosses_comm (hm.lt_of_crosses hc).1 (hm.lt_of_crosses hc).2).1 hc
  have txx : ∀ {x y t}, SharePair P f x y → Crosses f x t → Crosses f y t → False := by
    intro x y t j hx hy
    obtain ⟨x', y', ex, ey, j⟩ := dec j
    rcases j with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · exact h.noCommon x' hp t ⟨move ex (.inl rfl) hx, move ey (.inl rfl) hy⟩
    · exact h.noCommon y' hp t ⟨move ey (.inl rfl) hy, move ex (.inl rfl) hx⟩
  have same : ∀ {x u v}, (u = x ∨ u = f x) → (v = x ∨ v = f x) → v = u ∨ v = f u := by
    intro x u v hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hm.invol]
  have apart : ∀ {x y u}, y ≠ x ∧ y ≠ f x → (u = x ∨ u = f x) → (u = y ∨ u = f y) → False := by
    intro x y u hne hu hu'
    have : f x = f y → x = y := fun e => hm.injective e
    have : x = f y → y = f x := fun e => by rw [e, hm.invol]
    rcases hu with rfl | rfl <;> rcases hu' with e | e
    · exact hne.1 e.symm
    · exact hne.2 (this e)
    · exact hne.2 e.symm
    · exact hne.1 (hm.injective e).symm
  have ttx : ∀ {x y t}, t ≠ x ∧ t ≠ f x → SharePair P f y x → SharePair P f y t → Crosses f x t →
      False := by
    intro x y t hne j j' hc
    obtain ⟨u, v, hu, hv, j⟩ := dec j
    obtain ⟨u', z, hu', hz, j'⟩ := dec j'
    rcases same hu hu' with rfl | rfl
    · obtain rfl := h.joined_unique j j'
      exact apart hne hv hz
    · exact h.not_crosses_partners j j' (move hv hz hc)
  rcases k₁ with k₁ | k₁ <;> rcases k₂ with k₂ | k₂ <;> rcases k₃ with k₃ | k₃
  · exact h.good.threeFree a b c (hm.lt_of_crosses k₁).1 (hm.lt_of_crosses k₁).2
      (hm.lt_of_crosses k₂).2 k₁ k₂ k₃
  · exact txx k₃ k₁ (comm k₂)
  · exact txx k₂ (comm k₁) (comm k₃)
  · exact ttx hab (jsymm k₃) (jsymm k₂) k₁
  · exact txx k₁ k₃ k₂
  · exact ttx hbc k₁ k₃ k₂
  · exact ttx hac (jsymm k₁) k₂ k₃
  · obtain ⟨u, v, hu, hv, j₁⟩ := dec k₁
    obtain ⟨v', z, hv', hz, j₂⟩ := dec k₂
    obtain ⟨z', u', hz', hu', j₃⟩ := dec (jsymm k₃)
    rcases same hv hv' with rfl | rfl
    · obtain rfl := h.joined_unique j₁.symm j₂
      exact apart hac hu hz
    rcases same hz hz' with rfl | rfl
    · obtain e := h.joined_unique j₂.symm j₃
      subst e
      exact apart hab hu' (by rcases hv with rfl | rfl <;> simp [hm.invol])
    rcases same hu hu' with rfl | rfl
    · obtain rfl := h.joined_unique j₁ j₃.symm
      exact apart hbc hv (by rcases hz with rfl | rfl <;> simp [hm.invol])
    exact h.not_circle j₁ j₂ j₃

/-- The exchanged matching is a coloured matching without three crossing chords. -/
theorem good_conjPairs : Good w (conjPairs P f) := by
  have hm := h.good.matching
  have hinj : Function.Injective (swapPairs P) :=
    Function.LeftInverse.injective h.swapPairs_swapPairs
  have hlt : ∀ x, swapPairs P x < w.length ↔ x < w.length := fun x => by
    simp only [← not_le, ← List.getElem?_eq_none_iff, h.getElem?_swapPairs]
  have hM : IsMatching w.length (conjPairs P f) := by
    refine ⟨fun x hx => ?_, fun x hx e => ?_, fun x => ?_, fun x hx => ?_⟩
    · rw [conjPairs, hlt, hm.lt_iff, hlt]
      exact hx
    · have e' := congrArg (swapPairs P) e
      rw [conjPairs, h.swapPairs_swapPairs] at e'
      exact hm.ne _ ((hlt x).2 hx) e'
    · simp only [conjPairs, h.swapPairs_swapPairs, hm.invol]
    · rw [conjPairs, hm.outside _ (by have := hlt x; omega), h.swapPairs_swapPairs]
  refine ⟨hM, fun x => ?_, fun x y hx hc => ?_, fun x y t _ _ _ hxy hyt hxt => ?_⟩
  · rw [conjPairs, h.getElem?_swapPairs, h.good.colour, h.getElem?_swapPairs]
  · have hne : swapPairs P y ≠ swapPairs P x := hinj.ne hc.ne.1
    have hne' : swapPairs P y ≠ f (swapPairs P x) := fun e => hc.ne.2 (by
      rw [conjPairs, ← e, h.swapPairs_swapPairs])
    have k := (h.crosses_conjPairs_iff hne hne').1 (by simpa [h.swapPairs_swapPairs] using hc)
    have hx' : w[swapPairs P x]? = some double := by rw [h.getElem?_swapPairs, hx]
    have hfx : w[f (swapPairs P x)]? = some double := by rw [h.good.colour, hx']
    rcases k with k | k | k | k | k
    · exact h.good.double _ _ hx' k
    all_goals
      have := h.single_of_joined k
      simp_all
  · have get : ∀ {x y}, Crosses (conjPairs P f) x y → swapPairs P y ≠ swapPairs P x ∧
        swapPairs P y ≠ f (swapPairs P x) ∧
        (Crosses f (swapPairs P x) (swapPairs P y) ∨
          SharePair P f (swapPairs P x) (swapPairs P y)) := by
      intro x y hc
      have hne : swapPairs P y ≠ swapPairs P x := hinj.ne hc.ne.1
      have hne' : swapPairs P y ≠ f (swapPairs P x) := fun e => hc.ne.2 (by
        rw [conjPairs, ← e, h.swapPairs_swapPairs])
      exact ⟨hne, hne', (h.crosses_conjPairs_iff hne hne').1
        (by simpa [h.swapPairs_swapPairs] using hc)⟩
    obtain ⟨n₁, n₁', k₁⟩ := get hxy
    obtain ⟨n₂, n₂', k₂⟩ := get hyt
    obtain ⟨n₃, n₃', k₃⟩ := get hxt
    generalize swapPairs P x = a, swapPairs P y = b, swapPairs P t = c at *
    exact h.no_triangle ⟨n₁, n₁'⟩ ⟨n₂, n₂'⟩ ⟨n₃, n₃'⟩ k₁ k₂ k₃

/-- The exchanged chords at a pair cross. -/
theorem crosses_conjPairs_self (hp : P p) : Crosses (conjPairs P f) p (p + 1) := by
  have := (h.crosses_conjPairs_iff (a := p + 1) (b := p) (by omega)
    (fun e => h.short p hp ((congrArg f e).trans (h.good.matching.invol _)))).2
      (.inr (.inl (.inr ⟨hp, rfl⟩)))
  rwa [h.swapPairs_snd hp, swapPairs_fst hp] at this

end Clean

end Skein.B2
