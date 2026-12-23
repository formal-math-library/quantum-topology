/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Chords

/-!
# The other end of an arc between two regions

Between a region of a chord system and a region of its dual there is at most one arc, so a
crossing from a coloured place to an uncoloured neighbour determines a second crossing between
the same two regions: `NormalSurfaces.IsChordSystem.existsUnique_other_end`.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

/-- Two places are neighbours on a circle of `K` places. -/
def Neighbours (K p q : ℕ) : Prop :=
  p < K ∧ q < K ∧ (q = p + 1 ∨ p = q + 1 ∨ (p = 0 ∧ q + 1 = K) ∨ (q = 0 ∧ p + 1 = K))

/-- A reflection maps the circle into itself. -/
theorem reflectPlace_lt {K c k : ℕ} (hc : c < K) (hk : k < K) : reflectPlace K c k < K := by
  unfold reflectPlace
  split_ifs <;> omega

/-- A reflection is its own inverse. -/
theorem reflectPlace_reflectPlace {K c k : ℕ} (hc : c < K) (hk : k < K) :
    reflectPlace K c (reflectPlace K c k) = k := by
  unfold reflectPlace
  split_ifs <;> omega

/-- A reflection keeps neighbours. -/
theorem Neighbours.reflect {K c p q : ℕ} (hc : c < K) (h : Neighbours K p q) :
    Neighbours K (reflectPlace K c p) (reflectPlace K c q) := by
  obtain ⟨hp, hq, h⟩ := h
  refine ⟨reflectPlace_lt hc hp, reflectPlace_lt hc hq, ?_⟩
  unfold reflectPlace
  split_ifs <;> omega

namespace IsChordSystem

variable {K : ℕ} {Y : ℕ → Prop} {R : ℕ → ℕ → Prop}

/-- Coloured neighbours are related. -/
theorem rel_of_neighbours (h : IsChordSystem K Y R) {p q : ℕ} (hpq : Neighbours K p q) (hp : Y p)
    (hq : Y q) : R p q := by
  obtain ⟨hpK, hqK, e | e | ⟨e, e'⟩ | ⟨e, e'⟩⟩ := hpq
  · subst e; exact h.succ hqK hp hq
  · subst e; exact h.symm (h.succ hpK hq hp)
  · subst e
    obtain rfl : q = K - 1 := by omega
    exact h.wrap hpK hp hq
  · subst e
    obtain rfl : p = K - 1 := by omega
    exact h.symm (h.wrap hqK hq hp)

/-- The reflected system. -/
theorem reflect (h : IsChordSystem K Y R) {c : ℕ} (hc : c < K) :
    IsChordSystem K (fun k => Y (reflectPlace K c k))
      (fun k l => k < K ∧ l < K ∧ R (reflectPlace K c k) (reflectPlace K c l)) where
  mem _ _ e := ⟨e.1, (h.mem e.2.2).2⟩
  refl _ hp hY := ⟨hp, hp, h.refl (reflectPlace_lt hc hp) hY⟩
  symm _ _ e := ⟨e.2.1, e.1, h.symm e.2.2⟩
  trans _ _ _ e e' := ⟨e.1, e'.2.1, h.trans e.2.2 e'.2.2⟩
  succ p hp hY hY' := ⟨by omega, hp, h.rel_of_neighbours
    (Neighbours.reflect hc ⟨by omega, hp, Or.inl rfl⟩) hY hY'⟩
  wrap hK hY hY' := ⟨hK, by omega, h.rel_of_neighbours
    (Neighbours.reflect hc ⟨hK, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩) hY hY'⟩
  noncrossing p q r s e e' hs := by
    refine ⟨e.1, e'.1, ?_⟩
    have inj : ∀ a b, a < K → b < K → reflectPlace K c a = reflectPlace K c b → a = b :=
      fun a b ha hb hab => by
        rw [← reflectPlace_reflectPlace hc ha, hab, reflectPlace_reflectPlace hc hb]
    rcases eq_or_ne p r with rfl | h1
    · exact h.refl (reflectPlace_lt hc e.1) (h.mem e.2.2).2
    rcases eq_or_ne p s with rfl | h2
    · exact h.symm e'.2.2
    rcases eq_or_ne q r with rfl | h3
    · exact e.2.2
    rcases eq_or_ne q s with rfl | h4
    · exact h.trans e.2.2 (h.symm e'.2.2)
    exact h.noncrossing e.2.2 e'.2.2 fun hss =>
      hs ((sameSide_reflectPlace e.1 e.2.1 e'.1 e'.2.1 h1 h2 h3 h4).1 hss)

/-- The crossings between the regions of a given crossing, when that is from the last place to
the first: there is exactly one other. -/
theorem existsUnique_other_end_of_last (h : IsChordSystem K Y R) (hK : 3 ≤ K) (hp : Y (K - 1))
    (hr : ¬ Y 0) :
    ∃! x : ℕ × ℕ, x ≠ (K - 1, 0) ∧ Neighbours K x.1 x.2 ∧ ¬ Y x.2 ∧ R (K - 1) x.1 ∧
      Unseparated R 0 x.2 := by
  classical
  obtain ⟨w, hw, hwmin⟩ : ∃ w, R (K - 1) w ∧ ∀ x, R (K - 1) x → w ≤ x :=
    ⟨Nat.find ⟨K - 1, h.refl (by omega) hp⟩, Nat.find_spec ⟨K - 1, h.refl (by omega) hp⟩,
      fun x hx => Nat.find_min' _ hx⟩
  have hwK := (h.mem (h.symm hw)).1
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with e | e
    · exact absurd (e ▸ (h.mem (h.symm hw)).2) hr
    · exact e
  have hwl := hwmin _ (h.refl (by omega) hp)
  have hnb : Neighbours K w (w - 1) := ⟨hwK, by omega, Or.inr (Or.inl (by omega))⟩
  have hw1 : ¬ Y (w - 1) := fun hY => by
    have := hwmin _ (h.trans hw (h.rel_of_neighbours hnb (h.mem (h.symm hw)).2 hY))
    omega
  refine ⟨(w, w - 1), ⟨?_, hnb, hw1, hw, fun a b hab => ?_⟩, ?_⟩
  · intro e
    rw [Prod.mk.injEq] at e
    omega
  · have ha := h.mem hab
    have hb := h.mem (h.symm hab)
    have hb0 : b ≠ 0 := fun e => hr (e ▸ hb.2)
    have ha0 : a ≠ 0 := fun e => hr (e ▸ ha.2)
    have haw : a ≠ w - 1 := fun e => hw1 (e ▸ ha.2)
    have hbw : b ≠ w - 1 := fun e => hw1 (e ▸ hb.2)
    by_contra hs
    have hpa : R (K - 1) a := by
      by_contra hpa
      have hpb : ¬ R (K - 1) b := fun e => hpa (h.trans e (h.symm hab))
      have e1 : a ≠ w := fun e => hpa (e ▸ hw)
      have e2 : b ≠ w := fun e => hpb (e ▸ hw)
      have e3 : a ≠ K - 1 := fun e => hpa (by rw [e]; exact h.refl (by omega) hp)
      have e4 : b ≠ K - 1 := fun e => hpb (by rw [e]; exact h.refl (by omega) hp)
      have hc : ¬ SameSide (K - 1) w a b := by
        unfold SameSide at hs ⊢
        omega
      exact hpa (h.noncrossing hw hab hc)
    have := hwmin a hpa
    have := hwmin b (h.trans hpa hab)
    apply hs
    unfold SameSide
    omega
  · rintro ⟨p, r⟩ ⟨hne, ⟨hpK, hrK, hpr⟩, hY, hR, hu⟩
    simp only [ne_eq, Prod.mk.injEq] at hne hY hR hu hpK hrK hpr ⊢
    have h1 := hwmin p hR
    have h2 := hu _ _ hw
    have hrw : r ≠ w := fun e => hY (e ▸ (h.mem (h.symm hw)).2)
    have hrl : r ≠ K - 1 := fun e => hY (e ▸ hp)
    unfold SameSide at h2
    omega

/-- **The other end of an arc.**  A crossing from a coloured place to an uncoloured neighbour has
exactly one other crossing between the same two regions. -/
theorem existsUnique_other_end (h : IsChordSystem K Y R) (hK : 3 ≤ K) {p r : ℕ}
    (hpr : Neighbours K p r) (hp : Y p) (hr : ¬ Y r) :
    ∃! x : ℕ × ℕ, x ≠ (p, r) ∧ Neighbours K x.1 x.2 ∧ ¬ Y x.2 ∧ R p x.1 ∧ Unseparated R r x.2 := by
  -- reflect the crossing to the last and the first place
  have step : ∀ {Y : ℕ → Prop} {R : ℕ → ℕ → Prop}, IsChordSystem K Y R → ∀ {p r : ℕ},
      Neighbours K p r → Y p → ¬ Y r → ∀ {c : ℕ}, c < K →
      (∃! x : ℕ × ℕ, x ≠ (reflectPlace K c p, reflectPlace K c r) ∧ Neighbours K x.1 x.2 ∧
        ¬ Y (reflectPlace K c x.2) ∧
        (reflectPlace K c p < K ∧ x.1 < K ∧
          R (reflectPlace K c (reflectPlace K c p)) (reflectPlace K c x.1)) ∧
        Unseparated (fun k l => k < K ∧ l < K ∧ R (reflectPlace K c k) (reflectPlace K c l))
          (reflectPlace K c r) x.2) →
      ∃! x : ℕ × ℕ, x ≠ (p, r) ∧ Neighbours K x.1 x.2 ∧ ¬ Y x.2 ∧ R p x.1 ∧
        Unseparated R r x.2 := by
    intro Y R h p r hpr hp hr c hc hex
    obtain ⟨x, ⟨hne, hn, hY, ⟨hφp, hx1, hR⟩, hu⟩, huniq⟩ := hex
    rw [reflectPlace_reflectPlace hc hpr.1] at hR
    refine ⟨(reflectPlace K c x.1, reflectPlace K c x.2),
      ⟨fun e => hne ?_, hn.reflect hc, hY, hR, fun a b hab => ?_⟩, ?_⟩
    · rw [Prod.mk.injEq] at e
      exact Prod.ext (by rw [← e.1, reflectPlace_reflectPlace hc hn.1])
        (by rw [← e.2, reflectPlace_reflectPlace hc hn.2.1])
    · have ha := h.mem hab
      have hb := h.mem (h.symm hab)
      have := hu (reflectPlace K c a) (reflectPlace K c b) ⟨reflectPlace_lt hc ha.1,
        reflectPlace_lt hc hb.1, by
          rwa [reflectPlace_reflectPlace hc ha.1, reflectPlace_reflectPlace hc hb.1]⟩
      rw [← reflectPlace_reflectPlace hc hn.2.1] at this
      exact (sameSide_reflectPlace ha.1 hb.1 hpr.2.1 (reflectPlace_lt hc hn.2.1)
        (fun e => hr (e ▸ ha.2)) (fun e => hY (e ▸ ha.2)) (fun e => hr (e ▸ hb.2))
        (fun e => hY (e ▸ hb.2))).1 this
    · rintro ⟨a, b⟩ ⟨hne', hn', hY', hR', hu'⟩
      have := huniq (reflectPlace K c a, reflectPlace K c b) ⟨fun e => hne' ?_,
        hn'.reflect hc, by rwa [reflectPlace_reflectPlace hc hn'.2.1],
        ⟨hφp, reflectPlace_lt hc hn'.1, by
          rwa [reflectPlace_reflectPlace hc hpr.1, reflectPlace_reflectPlace hc hn'.1]⟩, ?_⟩
      · rw [← this, reflectPlace_reflectPlace hc hn'.1, reflectPlace_reflectPlace hc hn'.2.1]
      · rw [Prod.mk.injEq] at e
        exact Prod.ext
          (by rw [← reflectPlace_reflectPlace hc hn'.1, e.1, reflectPlace_reflectPlace hc hpr.1])
          (by rw [← reflectPlace_reflectPlace hc hn'.2.1, e.2,
            reflectPlace_reflectPlace hc hpr.2.1])
      · rintro k l ⟨hk, hl, hkl⟩
        have e1 := (h.mem hkl).2
        have e2 := (h.mem (h.symm hkl)).2
        have := (sameSide_reflectPlace (c := c) (reflectPlace_lt hc hk) (reflectPlace_lt hc hl)
          hpr.2.1 hn'.2.1 (fun e => hr (e ▸ e1)) (fun e => hY' (e ▸ e1))
          (fun e => hr (e ▸ e2)) (fun e => hY' (e ▸ e2))).2 (hu' _ _ hkl)
        rwa [reflectPlace_reflectPlace hc hk, reflectPlace_reflectPlace hc hl] at this
  obtain ⟨hpK, hrK, hcase⟩ := hpr
  refine step h ⟨hpK, hrK, hcase⟩ hp hr hrK ?_
  have h' := h.reflect hrK
  have hr' : reflectPlace K r r = 0 := by simp [reflectPlace]
  have hp' : reflectPlace K r p = 1 ∨ reflectPlace K r p = K - 1 := by
    unfold reflectPlace
    split_ifs <;> omega
  have hY0 : ¬ (fun k => Y (reflectPlace K r k)) 0 := by
    simp only [← hr', reflectPlace_reflectPlace hrK hrK]
    exact hr
  rcases hp' with e | e
  · -- reflect once more, fixing the first place
    have h0 : 0 < K := by omega
    have e1 : reflectPlace K 0 1 = K - 1 := by simp [reflectPlace]
    have e0 : reflectPlace K 0 0 = 0 := by simp [reflectPlace]
    rw [e, hr']
    have hY1 : (fun k => Y (reflectPlace K r k)) 1 := by
      simp only [← e, reflectPlace_reflectPlace hrK hpK]
      exact hp
    have main := existsUnique_other_end_of_last (h'.reflect h0) hK
      (by simpa [← e1, reflectPlace_reflectPlace h0 (show 1 < K by omega)] using hY1)
      (by simpa [e0] using hY0)
    have := step h' (p := 1) (r := 0) ⟨by omega, h0, Or.inr (Or.inl rfl)⟩ hY1 hY0 h0 (by
      rw [e1, e0]
      simpa [and_assoc, show K - 1 < K by omega] using main)
    simpa [and_assoc, show 1 < K by omega] using this
  · rw [e, hr']
    have hYl : (fun k => Y (reflectPlace K r k)) (K - 1) := by
      simp only [← e, reflectPlace_reflectPlace hrK hpK]
      exact hp
    simpa [and_assoc] using existsUnique_other_end_of_last h' hK hYl hY0

end IsChordSystem

end NormalSurfaces
