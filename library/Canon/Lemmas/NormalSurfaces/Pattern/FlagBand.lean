/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagReplace

/-!
# Bands

Two sides are cut and their ends joined the other way, on both polygons that meet along them.
The points and the number of sides stay, each of the two polygons is cut once, and at most one
component is added.  So spheres stay spheres when one of the two cuts separates a polygon or when
two components are joined.

## Main results

* `NormalSurfaces.FlagMove.band_apply`: the changed ends on either half.
* `NormalSurfaces.FlagMove.isFlagSurface_band`: the flags after a band are a flag surface.
* `NormalSurfaces.FlagMove.defect_band_le`: a good band does not raise the defect.
* `NormalSurfaces.FlagMove.isSpherical_band`: spheres stay spheres.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} [DecidableEq Φ] {r₀ r₁ r₂ : Perm Φ} {a b : Φ} {ρ : Φ → Bool}

/-- The change of the end after a band between the sides at `a` and `b`: on both polygons `a` is
joined to `b` and the other ends to one another. -/
def band (r₀ r₂ : Perm Φ) (a b : Φ) : Perm Φ :=
  repair (repair r₀ a b) (r₂ a) (r₂ b)

omit [DecidableEq Φ] in
/-- Flags of one half are not each other's mates in the other polygon. -/
theorem ne_of_half (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) {u v : Φ} (e : ρ u = ρ v) : r₂ u ≠ v := by
  rintro rfl
  rw [hρ₂] at e
  cases hu : ρ u <;> simp [hu] at e

/-- The exchange keeps the half of the flags. -/
theorem half_repair (h : IsFlagSurface r₀ r₁ r₂) (hab : a ≠ b)
    (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ : ρ a = ρ b) (u : Φ) : ρ (repair r₀ a b u) = ρ u := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₀ h.ne₀ hab
  by_cases c1 : u = a
  · subst c1; rw [v1, hρ]
  by_cases c2 : u = r₀ a
  · subst c2; rw [v3, hρ₀, hρ₀, hρ]
  by_cases c3 : u = b
  · subst c3; rw [v2, hρ]
  by_cases c4 : u = r₀ b
  · subst c4; rw [v4, hρ₀, hρ₀, hρ]
  rw [repair_of_ne h.invol₀ c1 c2 c3 c4, hρ₀]

/-- **The ends after a band**: on the half of `a` the exchange at `a`, on the other half its
image. -/
theorem band_apply (h : IsFlagSurface r₀ r₁ r₂) (hab : a ≠ b)
    (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (hρ : ρ a = ρ b) {u : Φ}
    (hu : ρ u = ρ a) :
    band r₀ r₂ a b u = repair r₀ a b u ∧
      band r₀ r₂ a b (r₂ u) = r₂ (repair r₀ a b u) := by
  have side : ∀ v, ρ v = ρ a → r₂ v ≠ a ∧ r₂ v ≠ r₀ a ∧ r₂ v ≠ b ∧ r₂ v ≠ r₀ b := fun v hv =>
    ⟨ne_of_half hρ₂ hv, ne_of_half hρ₂ (hv.trans (hρ₀ a).symm), ne_of_half hρ₂ (hv.trans hρ),
      ne_of_half hρ₂ (hv.trans (hρ.trans (hρ₀ b).symm))⟩
  have htwo : ∀ v, ρ v = ρ a → repair r₀ a b (r₂ v) = r₂ (r₀ v) := fun v hv => by
    obtain ⟨h1, h2, h3, h4⟩ := side v hv
    rw [repair_of_ne h.invol₀ h1 h2 h3 h4, h.comm]
  have e₁ := htwo a rfl
  have e₂ := htwo b hρ.symm
  have hsi := repair_repair (a := a) (b := b) h.invol₀
  have hsn := repair_ne (a := a) (b := b) h.ne₀
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₀ h.ne₀ hab
  obtain ⟨w1, w2, w3, w4⟩ := repair_apply hsi hsn (r₂.injective.ne hab)
  rw [e₁, e₂] at w3 w4
  refine ⟨repair_of_ne hsi (ne_of_half hρ₂ hu.symm).symm ?_
    (ne_of_half hρ₂ (hρ.symm.trans hu.symm)).symm ?_, ?_⟩
  · rw [e₁]; exact (ne_of_half hρ₂ ((hρ₀ a).trans hu.symm)).symm
  · rw [e₂]; exact (ne_of_half hρ₂ ((hρ₀ b).trans (hρ.symm.trans hu.symm))).symm
  · by_cases c1 : u = a
    · subst c1; rw [v1]; exact w1
    by_cases c2 : u = r₀ a
    · subst c2; rw [v3]; exact w3
    by_cases c3 : u = b
    · subst c3; rw [v2]; exact w2
    by_cases c4 : u = r₀ b
    · subst c4; rw [v4]; exact w4
    rw [band, repair_of_ne hsi (r₂.injective.ne c1) (by rw [e₁]; exact r₂.injective.ne c2)
      (r₂.injective.ne c3) (by rw [e₂]; exact r₂.injective.ne c4), htwo u hu,
      repair_of_ne h.invol₀ c1 c2 c3 c4]

omit [DecidableEq Φ] in
/-- Every flag is on the half of `a` or the mate of one there. -/
theorem exists_half (h : IsFlagSurface r₀ r₁ r₂) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (a u : Φ) :
    ρ u = ρ a ∨ ∃ v, ρ v = ρ a ∧ u = r₂ v := by
  by_cases hu : ρ u = ρ a
  · exact Or.inl hu
  · refine Or.inr ⟨r₂ u, ?_, (h.invol₂ u).symm⟩
    rw [hρ₂]
    revert hu
    cases ρ u <;> cases ρ a <;> simp

/-- **The flags after a band form a flag surface**, and the halves are kept. -/
theorem isFlagSurface_band (h : IsFlagSurface r₀ r₁ r₂) (hab : a ≠ b)
    (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (hρ : ρ a = ρ b) :
    IsFlagSurface (band r₀ r₂ a b) r₁ r₂ ∧ ∀ u, ρ (band r₀ r₂ a b u) = ρ u := by
  have hval := fun u hu => band_apply h hab hρ₀ hρ₂ hρ (u := u) hu
  have hkeep : ∀ u, ρ (band r₀ r₂ a b u) = ρ u := fun u => by
    rcases exists_half h hρ₂ a u with hu | ⟨v, hv, rfl⟩
    · rw [(hval u hu).1, half_repair h hab hρ₀ hρ]
    · rw [(hval v hv).2, hρ₂, hρ₂, half_repair h hab hρ₀ hρ]
  refine ⟨⟨repair_repair (repair_repair h.invol₀), h.invol₁, h.invol₂, repair_ne (repair_ne h.ne₀),
    h.ne₁, h.ne₂, fun u => ?_, fun u e => ?_⟩, hkeep⟩
  · rcases exists_half h hρ₂ a u with hu | ⟨v, hv, rfl⟩
    · rw [(hval u hu).2, (hval u hu).1]
    · rw [h.invol₂, (hval v hv).2, (hval v hv).1, h.invol₂]
  · have h1 := hkeep u
    rw [e, hρ₂] at h1
    cases hu : ρ u <;> simp [hu] at h1

/-- Flags of the half of `a` are joined to their new ends. -/
theorem flagSetoid_band_apply (h : IsFlagSurface r₀ r₁ r₂) (hab : a ≠ b)
    (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (hρ : ρ a = ρ b) {v : Φ}
    (hv : ρ v = ρ a) : flagSetoid (band r₀ r₂ a b) r₁ r₂ v (repair r₀ a b v) := by
  have := flagSetoid_apply₀ (band r₀ r₂ a b) r₁ r₂ v
  rwa [(band_apply h hab hρ₀ hρ₂ hρ hv).1] at this

/-- Old connections survive a band once the two new sides at `a` are joined. -/
theorem flagSetoid_le_band_sup (h : IsFlagSurface r₀ r₁ r₂) (hab : a ≠ b)
    (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (hρ : ρ a = ρ b) :
    flagSetoid r₀ r₁ r₂ ≤
      flagSetoid (band r₀ r₂ a b) r₁ r₂ ⊔ Setoid.ofPair a (r₀ a) := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₀ h.ne₀ hab
  set N := flagSetoid (band r₀ r₂ a b) r₁ r₂ with hN
  set T := N ⊔ Setoid.ofPair a (r₀ a) with hT
  have hl : N ≤ T := le_sup_left
  have hp : T a (r₀ a) :=
    (le_sup_right : Setoid.ofPair a (r₀ a) ≤ T) (Setoid.ofPair_rel _ _)
  have hstep := fun v hv => flagSetoid_band_apply h hab hρ₀ hρ₂ hρ (v := v) hv
  have hsab : N a b := v1 ▸ hstep a rfl
  have hsab' : N (r₀ a) (r₀ b) := v3 ▸ hstep (r₀ a) (hρ₀ a)
  refine flagSetoid_le (fun x => ?_) (fun x => hl (flagSetoid_apply₁ _ _ _ x))
    fun x => hl (flagSetoid_apply₂ _ _ _ x)
  have h₂ := fun y => hl (flagSetoid_apply₂ (band r₀ r₂ a b) r₁ r₂ y)
  have hb : T b (r₀ b) :=
    Setoid.trans' _ (Setoid.symm' _ (hl hsab)) (Setoid.trans' _ hp (hl hsab'))
  have key : ∀ v, ρ v = ρ a → T v (r₀ v) := fun v hv => by
    by_cases c1 : v = a
    · subst c1; exact hp
    by_cases c2 : v = r₀ a
    · subst c2; rw [h.invol₀]; exact Setoid.symm' _ hp
    by_cases c3 : v = b
    · subst c3; exact hb
    by_cases c4 : v = r₀ b
    · subst c4; rw [h.invol₀]; exact Setoid.symm' _ hb
    have := hl (hstep v hv)
    rwa [repair_of_ne h.invol₀ c1 c2 c3 c4] at this
  rcases exists_half h hρ₂ a x with hx | ⟨v, hv, rfl⟩
  · exact key x hx
  · rw [h.comm]
    exact Setoid.trans' _ (Setoid.symm' _ (h₂ v)) (Setoid.trans' _ (key v hv) (h₂ _))

variable [Finite Φ]

/-- **A good band does not raise the defect.** -/
theorem defect_band_le (h : IsFlagSurface r₀ r₁ r₂) (hab : a ≠ b) (hab' : r₀ a ≠ b)
    (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u) (hρ : ρ a = ρ b)
    (hgood : (circleSetoid r₁ r₀ a b ∧ ∃ ε : Φ → Bool, (∀ x, ε (r₁ x) = !ε x) ∧
        (∀ x, ε (r₀ x) = !ε x) ∧ ε a ≠ ε b) ∨ ¬ flagSetoid r₀ r₁ r₂ a b) :
    defect (band r₀ r₂ a b) r₁ r₂ ≤ defect r₀ r₁ r₂ := by
  obtain ⟨hfs, -⟩ := isFlagSurface_band h hab hρ₀ hρ₂ hρ
  have hval := fun u hu => band_apply h hab hρ₀ hρ₂ hρ (u := u) hu
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₀ h.ne₀ hab
  set s := repair r₀ a b with hs
  set N := flagSetoid (band r₀ r₂ a b) r₁ r₂ with hN
  set T := N ⊔ Setoid.ofPair a (r₀ a) with hT
  have hl : N ≤ T := le_sup_left
  have hp : T a (r₀ a) :=
    (le_sup_right : Setoid.ofPair a (r₀ a) ≤ T) (Setoid.ofPair_rel _ _)
  have hsab : N a b := v1 ▸ flagSetoid_band_apply h hab hρ₀ hρ₂ hρ (v := a) rfl
  have hkp : flagSetoid r₀ r₁ r₂ ≤ T := flagSetoid_le_band_sup h hab hρ₀ hρ₂ hρ
  have hT1 : Nat.card (Quotient N) ≤ Nat.card (Quotient T) + 1 :=
    Setoid.card_quotient_le_sup_ofPair_add_one _ a (r₀ a)
  have hT2 : Nat.card (Quotient T) ≤ Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) :=
    Setoid.card_quotient_le_of_le hkp
  have hT3 : ¬ flagSetoid r₀ r₁ r₂ a b →
      Nat.card (Quotient T) + 1 ≤ Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) := fun hn => by
    have hle : flagSetoid r₀ r₁ r₂ ⊔ Setoid.ofPair a b ≤ T :=
      sup_le hkp (Setoid.eqvGen_le fun x y => by rintro ⟨rfl, rfl⟩; exact hl hsab)
    have := Setoid.card_quotient_le_of_le hle
    have := Setoid.card_quotient_sup_ofPair_of_not_rel _ hn
    omega
  have hT4 : N a (r₀ a) → Nat.card (Quotient N) = Nat.card (Quotient T) := fun e => by
    rw [hT, Setoid.sup_ofPair_eq_self _ e]
  have hcirc : ∀ {x y : Φ}, circleSetoid r₁ (band r₀ r₂ a b) x y → N x y := fun e =>
    flagSetoid_of_circle (Or.inl ((Contraction.circleSetoid_comm _ _).symm ▸ e))
  -- a second exchange that does not separate keeps the two ends in one component
  have hconn : circleSetoid r₁ (band r₀ r₂ a b) (r₂ a) (s (r₂ a)) → N a (r₀ a) := fun e => by
    have e' := hcirc e
    rw [show s (r₂ a) = r₂ (r₀ a) by
      rw [hs, repair_of_ne h.invol₀ (ne_of_half hρ₂ rfl) (ne_of_half hρ₂ (hρ₀ a).symm)
        (ne_of_half hρ₂ hρ) (ne_of_half hρ₂ (hρ.trans (hρ₀ b).symm)), h.comm]] at e'
    exact Setoid.trans' _ (flagSetoid_apply₂ _ _ _ a)
      (Setoid.trans' _ e' (Setoid.symm' _ (flagSetoid_apply₂ _ _ _ (r₀ a))))
  have n₂ : s (r₂ a) ≠ r₂ b := by
    rw [hs, repair_of_ne h.invol₀ (ne_of_half hρ₂ rfl) (ne_of_half hρ₂ (hρ₀ a).symm)
      (ne_of_half hρ₂ hρ) (ne_of_half hρ₂ (hρ.trans (hρ₀ b).symm)), h.comm]
    exact r₂.injective.ne hab'
  have hV : numCircles (band r₀ r₂ a b) r₂ = numCircles r₀ r₂ := by
    have := hfs.card_eq_four_mul
    have := h.card_eq_four_mul
    omega
  have hc := Contraction.numCircles_comm (H := Φ)
  have step₂ := numCircles_repair h.invol₁ h.ne₁ (repair_repair (a := a) (b := b) h.invol₀)
    (repair_ne (a := a) (b := b) h.ne₀) (r₂.injective.ne hab) n₂
  rw [← hs, show repair s (r₂ a) (r₂ b) = band r₀ r₂ a b from rfl] at step₂
  unfold defect eulerChar
  rw [hV, hc (band r₀ r₂ a b) r₁, hc r₀ r₁, ← hN]
  have step₁ := numCircles_repair h.invol₁ h.ne₁ h.invol₀ h.ne₀ hab hab'
  rw [← hs] at step₁
  rcases step₁ with
    ⟨hF, hn, -⟩ | ⟨hF, hr, -⟩ | ⟨hF, hr, -, hno⟩
  · -- the first polygons are joined, so two components are
    rcases hgood with ⟨hsame, -⟩ | hne
    · exact absurd hsame hn
    have := hT3 hne
    rcases step₂ with ⟨h2, -, e⟩ | ⟨h2, -⟩ | ⟨h2, -, e, -⟩
    · have := hT4 (hconn e); omega
    · omega
    · have := hT4 (hconn e); omega
  · rcases step₂ with ⟨h2, -, e⟩ | ⟨h2, -⟩ | ⟨h2, -, e, -⟩
    · have := hT4 (hconn e); omega
    · omega
    · have := hT4 (hconn e); omega
  · rcases hgood with ⟨-, hsign⟩ | hne
    · exact absurd hsign hno
    · exact absurd (flagSetoid_of_circle
        (Or.inl ((Contraction.circleSetoid_comm _ _).symm ▸ hr))) hne

/-- **Spheres stay spheres** under a band that separates a polygon or joins two components. -/
theorem isSpherical_band (h : IsFlagSurface r₀ r₁ r₂) (hsph : IsSpherical r₀ r₁ r₂) (hab : a ≠ b)
    (hab' : r₀ a ≠ b) (hρ₀ : ∀ u, ρ (r₀ u) = ρ u) (hρ₂ : ∀ u, ρ (r₂ u) = !ρ u)
    (hρ : ρ a = ρ b)
    (hgood : (circleSetoid r₁ r₀ a b ∧ ∃ ε : Φ → Bool, (∀ x, ε (r₁ x) = !ε x) ∧
        (∀ x, ε (r₀ x) = !ε x) ∧ ε a ≠ ε b) ∨ ¬ flagSetoid r₀ r₁ r₂ a b) :
    IsSpherical (band r₀ r₂ a b) r₁ r₂ := by
  have h₁ := defect_band_le h hab hab' hρ₀ hρ₂ hρ hgood
  have h₂ := defect_nonneg (isFlagSurface_band h hab hρ₀ hρ₂ hρ).1
  unfold IsSpherical at *
  omega

end NormalSurfaces.FlagMove
