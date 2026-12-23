/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Tauto

/-!
# Chords on a circle of finitely many places

The places on a circle are numbered `0, …, K - 1`.  Two places are on the same side of a chord
when both or neither lie strictly between its ends.  An equivalence on some of the places that
relates neighbours and has no two crossing chords is recovered from its dual, the relation of the
other places that no chord separates: `NormalSurfaces.exists_dual_chord`.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

/-- The places `r` and `s` are on the same side of the chord with ends `p` and `q`. -/
def SameSide (p q r s : ℕ) : Prop :=
  ((p < r ↔ q < r) ↔ (p < s ↔ q < s))

/-- The sides of a chord form a partition. -/
theorem SameSide.trans {p q r s u : ℕ} (h : SameSide p q r s) (h' : SameSide p q s u) :
    SameSide p q r u := Iff.trans h h'

/-- The sides of a chord form a symmetric relation. -/
theorem SameSide.symm {p q r s : ℕ} (h : SameSide p q r s) : SameSide p q s r := Iff.symm h

/-- A place is on its own side. -/
theorem SameSide.refl (p q r : ℕ) : SameSide p q r r := Iff.rfl

/-- A chord does not depend on the order of its ends. -/
theorem SameSide.swap {p q r s : ℕ} (h : SameSide p q r s) : SameSide q p r s := by
  unfold SameSide at *
  tauto

/-- A chord of length zero separates nothing. -/
theorem sameSide_self (p r s : ℕ) : SameSide p p r s := by
  simp [SameSide]

/-- Neighbouring places are on the same side of every chord between other places. -/
theorem sameSide_succ {p q r : ℕ} (hp : p ≠ r) (hq : q ≠ r) (hp' : p ≠ r + 1) (hq' : q ≠ r + 1) :
    SameSide p q r (r + 1) := by
  unfold SameSide
  omega

/-- The first and the last place are on the same side of every chord between other places. -/
theorem sameSide_wrap {p q K : ℕ} (hp : p < K) (hq : q < K) (hp' : p + 1 ≠ K) (hq' : q + 1 ≠ K)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) : SameSide p q 0 (K - 1) := by
  unfold SameSide
  omega

/-- Of two crossing chords one end pair is on one side of every chord on whose sides the two
chords lie: the dual of a system without crossings has no crossings. -/
theorem sameSide_of_crossing {p q r u s v : ℕ} (hcross : ¬ SameSide r u s v)
    (hru : SameSide p q r u) (hsv : SameSide p q s v) : SameSide p q r s := by
  unfold SameSide at *
  rcases le_total p q with hpq | hpq <;> omega

/-- The reflection of the places `0, …, K - 1` that exchanges `0` and `c`. -/
def reflectPlace (K c k : ℕ) : ℕ :=
  if k ≤ c then c - k else c + K - k

/-- A reflection of the circle keeps the sides of every chord. -/
theorem sameSide_reflectPlace {K c p q r s : ℕ} (hp : p < K) (hq : q < K)
    (hr : r < K) (hs : s < K) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    SameSide (reflectPlace K c p) (reflectPlace K c q) (reflectPlace K c r) (reflectPlace K c s) ↔
      SameSide p q r s := by
  unfold SameSide reflectPlace
  split_ifs <;> omega

variable {K : ℕ} {Y : ℕ → Prop} {R : ℕ → ℕ → Prop}

/-- An equivalence on some of the places of a circle that relates neighbours and has no crossing
chords. -/
structure IsChordSystem (K : ℕ) (Y : ℕ → Prop) (R : ℕ → ℕ → Prop) : Prop where
  /-- Related places are places of the system. -/
  mem : ∀ ⦃p q⦄, R p q → p < K ∧ Y p
  /-- Each place of the system is related to itself. -/
  refl : ∀ ⦃p⦄, p < K → Y p → R p p
  /-- The relation is symmetric. -/
  symm : ∀ ⦃p q⦄, R p q → R q p
  /-- The relation is transitive. -/
  trans : ∀ ⦃p q r⦄, R p q → R q r → R p r
  /-- Neighbours are related. -/
  succ : ∀ ⦃p⦄, p + 1 < K → Y p → Y (p + 1) → R p (p + 1)
  /-- The first and the last place are neighbours. -/
  wrap : 0 < K → Y 0 → Y (K - 1) → R 0 (K - 1)
  /-- No two chords cross. -/
  noncrossing : ∀ ⦃p q r s⦄, R p q → R r s → ¬ SameSide p q r s → R p r

/-- Places that no chord of the system separates. -/
def Unseparated (R : ℕ → ℕ → Prop) (r s : ℕ) : Prop :=
  ∀ a b, R a b → SameSide a b r s

namespace IsChordSystem

/-- A chord crossing one between two related places is a chord of their class. -/
theorem rel_of_crossing (h : IsChordSystem K Y R) {p u v a b : ℕ} (hu : R p u) (hv : R p v)
    (hab : R a b) (hcr : a ≠ u → a ≠ v → b ≠ u → b ≠ v → ¬ SameSide u v a b) : R p a := by
  by_contra hpa
  have hpb : ¬ R p b := fun e => hpa (h.trans e (h.symm hab))
  exact hpa (h.trans hu (h.noncrossing (h.trans (h.symm hu) hv) hab
    (hcr (fun e => hpa (e ▸ hu)) (fun e => hpa (e ▸ hv)) (fun e => hpb (e ▸ hu))
      (fun e => hpb (e ▸ hv)))))

/-- When no place related to `p` is after `q`, a chord of the dual separates them: from after the
last related place round to before the first. -/
theorem exists_dual_chord_wrap (h : IsChordSystem K Y R) {p q u : ℕ} (hp : p < K) (hq : q < K)
    (hYp : Y p) (hYq : Y q) (hlt : p < q) (hu : R p u ∧ u < q)
    (humax : ∀ x, R p x ∧ x < q → x ≤ u) (hur : ¬ Y (u + 1)) (hu' : u + 1 < q)
    (hnext' : ∀ x, R p x → x < q) :
    ∃ r s, r < K ∧ s < K ∧ ¬ Y r ∧ ¬ Y s ∧ Unseparated R r s ∧ ¬ SameSide r s p q := by
  classical
  set S := (Finset.range K).filter fun x => R p x with hS
  have hmemS : ∀ x, x ∈ S ↔ R p x := fun x => by
    simp only [hS, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hx => (h.mem (h.symm hx)).1
  obtain ⟨w, hw, hwmin⟩ := S.exists_min_image id ⟨p, by simp [hmemS, h.refl hp hYp]⟩
  simp only [hmemS, id] at hw hwmin
  have hwp := hwmin p (h.refl hp hYp)
  obtain ⟨s, hs, hYs, hcase⟩ : ∃ s, s < K ∧ ¬ Y s ∧ ((w = 0 ∧ s + 1 = K) ∨ s + 1 = w) := by
    rcases Nat.eq_zero_or_pos w with e | e
    · refine ⟨K - 1, by omega, fun hY => ?_, Or.inl ⟨e, by omega⟩⟩
      subst e
      have := hnext' _ (h.trans hw (h.wrap (by omega) (h.mem (h.symm hw)).2 hY))
      omega
    · refine ⟨w - 1, by omega, fun hY => ?_, Or.inr (by omega)⟩
      have := h.succ (p := w - 1) (by omega) hY (by
        rw [Nat.sub_add_cancel e]; exact (h.mem (h.symm hw)).2)
      rw [Nat.sub_add_cancel e] at this
      have := hwmin _ (h.trans hw (h.symm this))
      omega
  have hpu := humax p ⟨h.refl hp hYp, hlt⟩
  have hsq : w = 0 → q < s := by
    intro e
    rcases hcase with ⟨-, e'⟩ | e'
    · rcases eq_or_ne q s with rfl | hne
      · exact absurd hYq hYs
      · omega
    · omega
  refine ⟨u + 1, s, by omega, hs, hur, hYs, ?_, ?_⟩
  · intro a b hab
    have ha := h.mem hab
    have hb := h.mem (h.symm hab)
    have hau : a ≠ u + 1 := fun e => hur (e ▸ ha.2)
    have hbu : b ≠ u + 1 := fun e => hur (e ▸ hb.2)
    have has : a ≠ s := fun e => hYs (e ▸ ha.2)
    have hbs : b ≠ s := fun e => hYs (e ▸ hb.2)
    by_contra hsep
    have hpa : R p a := h.rel_of_crossing hw hu.1 hab fun e1 e2 e3 e4 => by
        unfold SameSide at hsep ⊢
        rcases hcase with ⟨e, e'⟩ | e' <;> omega
    have hpb := h.trans hpa hab
    have h1 := hwmin a hpa
    have h2 := hwmin b hpb
    have h3 := humax a ⟨hpa, hnext' a hpa⟩
    have h4 := humax b ⟨hpb, hnext' b hpb⟩
    apply hsep
    unfold SameSide
    omega
  · unfold SameSide
    omega

/-- Two places of the system that are not related are separated by a chord of the dual. -/
theorem exists_dual_chord (h : IsChordSystem K Y R) {p q : ℕ} (hp : p < K) (hq : q < K)
    (hYp : Y p) (hYq : Y q) (hpq : ¬ R p q) :
    ∃ r s, r < K ∧ s < K ∧ ¬ Y r ∧ ¬ Y s ∧ Unseparated R r s ∧ ¬ SameSide r s p q := by
  classical
  wlog hlt : p < q generalizing p q
  · have hne : p ≠ q := fun e => hpq (e ▸ h.refl hp hYp)
    obtain ⟨r, s, hr, hs, hYr, hYs, hu, hsep⟩ :=
      this hq hp hYq hYp (fun e => hpq (h.symm e)) (by omega)
    exact ⟨r, s, hr, hs, hYr, hYs, hu, fun e => hsep e.symm⟩
  set S := (Finset.range K).filter fun x => R p x with hS
  have hmemS : ∀ x, x ∈ S ↔ R p x := fun x => by
    simp only [hS, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hx => (h.mem (h.symm hx)).1
  -- the last related place before `q`
  obtain ⟨u, hu, humax⟩ := (S.filter (· < q)).exists_max_image id
    ⟨p, by simp [hmemS, h.refl hp hYp, hlt]⟩
  simp only [Finset.mem_filter, hmemS, id] at hu humax
  have hYu : Y u := (h.mem (h.symm hu.1)).2
  have hur : ¬ Y (u + 1) := by
    intro hY
    have hR := h.trans hu.1 (h.succ (by omega) hYu hY)
    rcases eq_or_ne (u + 1) q with e | e
    · exact hpq (e ▸ hR)
    · have := humax _ ⟨hR, by omega⟩
      omega
  have hu' : u + 1 < q := by
    rcases eq_or_ne (u + 1) q with e | e
    · exact absurd (e ▸ hYq) hur
    · omega
  by_cases hnext : ∃ x, R p x ∧ q < x
  · -- the first related place after `q`
    obtain ⟨v, hv, hvmin⟩ := (S.filter (q < ·)).exists_min_image id
      (by obtain ⟨x, hx, hqx⟩ := hnext; exact ⟨x, by simp [hmemS, hx, hqx]⟩)
    simp only [Finset.mem_filter, hmemS, id] at hv hvmin
    have hvK := (h.mem (h.symm hv.1)).1
    have hsl : ¬ Y (v - 1) := by
      intro hY
      have hR : R (v - 1) v := by
        have := h.succ (p := v - 1) (by omega) hY (by
          rw [Nat.sub_add_cancel (by omega)]; exact (h.mem (h.symm hv.1)).2)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hR' := h.trans hv.1 (h.symm hR)
      rcases eq_or_ne (v - 1) q with e | e
      · exact hpq (e ▸ hR')
      · have := hvmin _ ⟨hR', by omega⟩
        omega
    have hv' : q < v - 1 := by
      rcases eq_or_ne (v - 1) q with e | e
      · exact absurd (e ▸ hYq) hsl
      · omega
    refine ⟨u + 1, v - 1, by omega, by omega, hur, hsl, ?_, ?_⟩
    · intro a b hab
      have ha := h.mem hab
      have hb := h.mem (h.symm hab)
      have hau : a ≠ u + 1 := fun e => hur (e ▸ ha.2)
      have hbu : b ≠ u + 1 := fun e => hur (e ▸ hb.2)
      have hav : a ≠ v - 1 := fun e => hsl (e ▸ ha.2)
      have hbv : b ≠ v - 1 := fun e => hsl (e ▸ hb.2)
      by_contra hsep
      have hpa : R p a := h.rel_of_crossing hu.1 hv.1 hab fun e1 e2 e3 e4 => by
        unfold SameSide at hsep ⊢
        omega
      have hpb := h.trans hpa hab
      have hqa : a ≠ q := fun e => hpq (e ▸ hpa)
      have hqb : b ≠ q := fun e => hpq (e ▸ hpb)
      have h1 : a ≤ u ∨ v ≤ a := by
        rcases lt_or_gt_of_ne hqa with e | e
        · exact Or.inl (humax a ⟨hpa, e⟩)
        · exact Or.inr (hvmin a ⟨hpa, e⟩)
      have h2 : b ≤ u ∨ v ≤ b := by
        rcases lt_or_gt_of_ne hqb with e | e
        · exact Or.inl (humax b ⟨hpb, e⟩)
        · exact Or.inr (hvmin b ⟨hpb, e⟩)
      apply hsep
      unfold SameSide
      omega
    · have := humax p ⟨h.refl hp hYp, hlt⟩
      unfold SameSide
      omega
  · refine exists_dual_chord_wrap h hp hq hYp hYq hlt hu humax hur hu' fun x hx => ?_
    rcases lt_trichotomy x q with e | e | e
    · exact e
    · exact absurd (e ▸ hx) hpq
    · exact absurd ⟨x, hx, e⟩ hnext

end IsChordSystem

end NormalSurfaces
