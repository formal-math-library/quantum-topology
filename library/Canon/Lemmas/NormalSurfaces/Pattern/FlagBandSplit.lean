/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBand

/-!
# What an exchange does to the polygons and components

An exchange of two pairs of a polygon splits or joins polygons, and a band keeps every relation
that contains the components and relates its two new sides.

## Main results

* `NormalSurfaces.FlagMove.circle_or_of_repair`, `circleSetoid_repair_le`: the polygons after an
  exchange.
* `NormalSurfaces.FlagMove.flagSetoid_band_le_of_le`: the components after a band.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} [DecidableEq Φ] {α τ : Perm Φ} {a b : Φ}

/-- An exchange joins only what the new pair joins. -/
theorem circleSetoid_le_repair_sup (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) :
    circleSetoid α τ ≤ circleSetoid α (repair τ a b) ⊔ Setoid.ofPair a (τ a) := by
  obtain ⟨h1, -, h3, -⟩ := repair_apply hτ hτ' hab
  set T := circleSetoid α (repair τ a b) ⊔ Setoid.ofPair a (τ a)
  have hl : circleSetoid α (repair τ a b) ≤ T := le_sup_left
  have hp : T a (τ a) :=
    (le_sup_right : Setoid.ofPair a (τ a) ≤ T) (Setoid.ofPair_rel _ _)
  have hs := fun x => hl (circleSetoid_right α (repair τ a b) x)
  refine circleSetoid_le (fun x => hl (circleSetoid_left _ _ x)) fun x => ?_
  have ha := hs a
  have ha' := hs (τ a)
  rw [h1] at ha
  rw [h3] at ha'
  have hb : T b (τ b) := Setoid.trans' _ (Setoid.symm' _ ha) (Setoid.trans' _ hp ha')
  by_cases e1 : x = a
  · subst e1; exact hp
  by_cases e2 : x = τ a
  · subst e2; rw [hτ]; exact Setoid.symm' _ hp
  by_cases e3 : x = b
  · subst e3; exact hb
  by_cases e4 : x = τ b
  · subst e4; rw [hτ]; exact Setoid.symm' _ hb
  rw [← repair_of_ne hτ e1 e2 e3 e4]
  exact hs x

/-- Two flags of one circle stay on one circle after an exchange, or they are on the circles of
the new pair. -/
theorem circle_or_of_repair (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) {x y : Φ}
    (h : circleSetoid α τ x y) :
    circleSetoid α (repair τ a b) x y ∨
      (circleSetoid α (repair τ a b) x a ∧ circleSetoid α (repair τ a b) (τ a) y) ∨
      (circleSetoid α (repair τ a b) x (τ a) ∧ circleSetoid α (repair τ a b) a y) :=
  (Setoid.sup_ofPair_rel _ _ _ _ _).1 (circleSetoid_le_repair_sup hτ hτ' hab h)

/-- An exchange on one circle only divides it. -/
theorem circleSetoid_repair_le (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b)
    (h : circleSetoid α τ a b) : circleSetoid α (repair τ a b) ≤ circleSetoid α τ := by
  obtain ⟨h1, h2, h3, h4⟩ := repair_apply hτ hτ' hab
  have hr := circleSetoid_right α τ
  refine circleSetoid_le (fun x => circleSetoid_left _ _ x) fun x => ?_
  by_cases e1 : x = a
  · subst e1; rw [h1]; exact h
  by_cases e2 : x = τ a
  · subst e2; rw [h3]
    exact Setoid.trans' _ (Setoid.symm' _ (hr a)) (Setoid.trans' _ h (hr b))
  by_cases e3 : x = b
  · subst e3; rw [h2]; exact Setoid.symm' _ h
  by_cases e4 : x = τ b
  · subst e4; rw [h4]
    exact Setoid.trans' _ (Setoid.symm' _ (hr b))
      (Setoid.trans' _ (Setoid.symm' _ h) (hr a))
  rw [repair_of_ne hτ e1 e2 e3 e4]
  exact hr x

/-- An exchange that leaves the new pair on one circle only joins circles. -/
theorem circleSetoid_le_repair (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b)
    (h : circleSetoid α (repair τ a b) a (τ a)) :
    circleSetoid α τ ≤ circleSetoid α (repair τ a b) :=
  (circleSetoid_le_repair_sup hτ hτ' hab).trans (Setoid.sup_ofPair_eq_self _ h).le

variable {r₀ r₁ r₂ : Perm Φ} {ρ : Φ → Bool}

/-- The second exchange of a band starts from the image of the first new pair. -/
theorem repair_apply_mate (h : IsFlagSurface r₀ r₁ r₂) (hρ₀ : ∀ u, ρ (r₀ u) = ρ u)
    (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (hρ : ρ a = ρ b) {v : Φ} (hv : ρ v = ρ a) :
    repair r₀ a b (r₂ v) = r₂ (r₀ v) := by
  rw [repair_of_ne h.invol₀ (ne_of_half hρ₂ hv) (ne_of_half hρ₂ (hv.trans (hρ₀ a).symm))
    (ne_of_half hρ₂ (hv.trans hρ)) (ne_of_half hρ₂ (hv.trans (hρ.trans (hρ₀ b).symm))), h.comm]

/-- A band keeps a relation that contains the components and relates its two new sides. -/
theorem flagSetoid_band_le_of_le (h : IsFlagSurface r₀ r₁ r₂) (hab : a ≠ b)
    (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (hρ : ρ a = ρ b)
    {S : Setoid Φ} (hle : flagSetoid r₀ r₁ r₂ ≤ S) (hcomp : S a b) :
    flagSetoid (band r₀ r₂ a b) r₁ r₂ ≤ S := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₀ h.ne₀ hab
  have h₀ := fun x => hle (flagSetoid_apply₀ r₀ r₁ r₂ x)
  have h₂ := fun x => hle (flagSetoid_apply₂ r₀ r₁ r₂ x)
  have key : ∀ v, S v (repair r₀ a b v) := fun v => by
    by_cases e1 : v = a
    · subst e1; rw [v1]; exact hcomp
    by_cases e2 : v = r₀ a
    · subst e2; rw [v3]
      exact Setoid.trans' _ (Setoid.symm' _ (h₀ a)) (Setoid.trans' _ hcomp (h₀ b))
    by_cases e3 : v = b
    · subst e3; rw [v2]; exact Setoid.symm' _ hcomp
    by_cases e4 : v = r₀ b
    · subst e4; rw [v4]
      exact Setoid.trans' _ (Setoid.symm' _ (h₀ b))
        (Setoid.trans' _ (Setoid.symm' _ hcomp) (h₀ a))
    rw [repair_of_ne h.invol₀ e1 e2 e3 e4]
    exact h₀ v
  refine flagSetoid_le (fun x => ?_) (fun x => hle (flagSetoid_apply₁ _ _ _ x)) h₂
  rcases exists_half h hρ₂ a x with hx | ⟨v, hv, rfl⟩
  · rw [(band_apply h hab hρ₀ hρ₂ hρ hx).1]
    exact key x
  · rw [(band_apply h hab hρ₀ hρ₂ hρ hv).2]
    exact Setoid.trans' _ (Setoid.symm' _ (h₂ v)) (Setoid.trans' _ (key v) (h₂ _))

variable [Finite Φ]

end NormalSurfaces.FlagMove
