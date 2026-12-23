/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBandSplit
import Canon.Lemmas.NormalSurfaces.Pattern.Pillow

/-!
# Counting on doubled flags

The doubled flags of a pairing `μ` of ends present a surface whose polygons are the circles of
`μ` with the change of the side and those of `μ` with the change of the sheet, whose points and
components are those of the three involutions, and with one side for each pair of `μ`.  For the
pairing of a flag surface the defect is that of the surface.

## Main results

* `NormalSurfaces.FlagMove.two_mul_defect_pillow`: the counts.
* `NormalSurfaces.FlagMove.isSpherical_pillow_iff`: the doubled flags of a surface.
* `NormalSurfaces.FlagMove.isSpherical_pillow_repair`: one exchange between flags of one polygon
  or of two components keeps spheres.
* `NormalSurfaces.FlagMove.circle_or_not_component_pillow`: an exchange that cuts a lens keeps
  flags of one polygon on one polygon or separates them.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} {μ r₀ r₁ r₂ : Perm Φ}

/-- The doubled flags form a flag surface. -/
theorem isFlagSurface_pillow (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x)
    (h₁ : ∀ x, r₁ (r₁ x) = x) (h₁' : ∀ x, r₁ x ≠ x) (h₂ : ∀ x, r₂ (r₂ x) = x)
    (h₂' : ∀ x, r₂ x ≠ x) :
    IsFlagSurface (pillowEnd μ) (pillowSide r₁ r₂) pillowSheet where
  invol₀ := fun ⟨x, b⟩ => Prod.ext (hμ x) rfl
  invol₁ := fun ⟨x, b⟩ => by cases b <;> simp [pillowSide, h₁, h₂]
  invol₂ := fun ⟨x, b⟩ => Prod.ext rfl (Bool.not_not b)
  ne₀ := fun ⟨x, b⟩ e => hμ' x (congrArg Prod.fst e)
  ne₁ := fun ⟨x, b⟩ e => by cases b <;> simp [pillowSide, h₁', h₂'] at e
  ne₂ := fun ⟨x, b⟩ e => Bool.not_ne_self b (congrArg Prod.snd e)
  comm := fun _ => rfl
  ne₀₂ := fun ⟨x, b⟩ e => Bool.not_ne_self b (congrArg Prod.snd e).symm

/-- The polygons of doubled flags. -/
theorem numCircles_pillow_polygons [Finite Φ] :
    numCircles (pillowEnd μ) (pillowSide r₁ r₂) = numCircles μ r₁ + numCircles μ r₂ := by
  have hiff : ∀ p q : Φ × Bool, circleSetoid (pillowEnd μ) (pillowSide r₁ r₂) p q →
      p.2 = q.2 ∧ circleSetoid μ (bif p.2 then r₂ else r₁) p.1 q.1 := by
    intro p q e
    induction e with
    | rel p q e =>
      rcases e with rfl | rfl
      · exact ⟨rfl, circleSetoid_left _ _ _⟩
      · obtain ⟨x, b⟩ := p
        cases b <;> exact ⟨rfl, circleSetoid_right _ _ _⟩
    | refl p => exact ⟨rfl, Setoid.refl' _ _⟩
    | symm p q _ ih => exact ⟨ih.1.symm, Setoid.symm' _ (ih.1 ▸ ih.2)⟩
    | trans p q r _ _ ih ih' => exact ⟨ih.1.trans ih'.1, Setoid.trans' _ ih.2 (ih.1 ▸ ih'.2)⟩
  have hlift : ∀ b x y, circleSetoid μ (bif b then r₂ else r₁) x y →
      circleSetoid (pillowEnd μ) (pillowSide r₁ r₂) (x, b) (y, b) := by
    intro b x y e
    refine circleSetoid_map (fun z => (z, b)) (fun z => rfl) (fun z => ?_) e
    cases b <;> rfl
  unfold numCircles
  rw [← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim
    (Quotient.map (fun x => (x, false)) fun x y e => hlift false x y e)
    (Quotient.map (fun x => (x, true)) fun x y e => hlift true x y e)) ⟨?_, fun q => ?_⟩).symm
  · rintro (u | u) (v | v) e <;> induction u using Quotient.inductionOn <;>
      induction v using Quotient.inductionOn <;> rename_i x y <;>
      have e' := hiff _ _ (Quotient.exact e :)
    · exact congrArg Sum.inl (Quotient.sound e'.2)
    · exact absurd e'.1 (by simp)
    · exact absurd e'.1 (by simp)
    · exact congrArg Sum.inr (Quotient.sound e'.2)
  · induction q using Quotient.inductionOn with
    | _ p =>
      obtain ⟨x, b⟩ := p
      cases b
      · exact ⟨.inl ⟦x⟧, rfl⟩
      · exact ⟨.inr ⟦x⟧, rfl⟩

/-- The points of doubled flags. -/
theorem numCircles_pillow_points :
    numCircles (pillowSide r₁ r₂) (pillowSheet (Φ := Φ)) = numCircles r₁ r₂ := by
  set S := circleSetoid (pillowSide r₁ r₂) (pillowSheet (Φ := Φ))
  have hdown : S ≤ Setoid.comap Prod.fst (circleSetoid r₁ r₂) := by
    refine circleSetoid_le (fun p => ?_) fun p => Setoid.refl' (circleSetoid r₁ r₂) _
    obtain ⟨x, b⟩ := p
    cases b
    exacts [circleSetoid_left r₁ r₂ x, circleSetoid_right r₁ r₂ x]
  have hflip : ∀ x b, S (x, false) (x, b) := fun x b => by
    cases b
    exacts [Setoid.refl' _ _, circleSetoid_right _ _ (x, false)]
  have hup : circleSetoid r₁ r₂ ≤ Setoid.comap (fun x => (x, false)) S :=
    circleSetoid_le (fun x => circleSetoid_left _ _ (x, false)) fun x =>
      show S (x, false) (r₂ x, false) from Setoid.trans' _ (hflip x true)
        (Setoid.trans' _ (circleSetoid_left _ _ (x, true)) (Setoid.symm' _ (hflip _ true)))
  refine (Nat.card_eq_of_bijective (Quotient.map (fun x => (x, false)) fun x y e => hup e)
    ⟨fun u v => ?_, fun q => ?_⟩).symm
  · induction u using Quotient.inductionOn with
    | _ x => induction v using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound (hdown (Quotient.exact e :))
  · induction q using Quotient.inductionOn with
    | _ p => exact ⟨⟦p.1⟧, Quotient.sound (hflip p.1 p.2)⟩

/-- The components of doubled flags. -/
theorem card_flagSetoid_pillow :
    Nat.card (Quotient (flagSetoid (pillowEnd μ) (pillowSide r₁ r₂) pillowSheet)) =
      Nat.card (Quotient (flagSetoid μ r₁ r₂)) := by
  set S := flagSetoid (pillowEnd μ) (pillowSide r₁ r₂) pillowSheet
  have hdown : S ≤ Setoid.comap Prod.fst (flagSetoid μ r₁ r₂) := by
    refine flagSetoid_le (fun p => flagSetoid_apply₀ μ r₁ r₂ p.1) (fun p => ?_)
      fun p => Setoid.refl' (flagSetoid μ r₁ r₂) _
    obtain ⟨x, b⟩ := p
    cases b
    exacts [flagSetoid_apply₁ μ r₁ r₂ x, flagSetoid_apply₂ μ r₁ r₂ x]
  have hflip : ∀ x b, S (x, false) (x, b) := fun x b => by
    cases b
    exacts [Setoid.refl' _ _, flagSetoid_apply₂ _ _ _ (x, false)]
  have hup : flagSetoid μ r₁ r₂ ≤ Setoid.comap (fun x => (x, false)) S :=
    flagSetoid_le (fun x => flagSetoid_apply₀ _ _ _ (x, false))
      (fun x => flagSetoid_apply₁ _ _ _ (x, false)) fun x =>
      show S (x, false) (r₂ x, false) from Setoid.trans' _ (hflip x true)
        (Setoid.trans' _ (flagSetoid_apply₁ _ _ _ (x, true)) (Setoid.symm' _ (hflip _ true)))
  refine (Nat.card_eq_of_bijective (Quotient.map (fun x => (x, false)) fun x y e => hup e)
    ⟨fun u v => ?_, fun q => ?_⟩).symm
  · induction u using Quotient.inductionOn with
    | _ x => induction v using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound (hdown (Quotient.exact e :))
  · induction q using Quotient.inductionOn with
    | _ p => exact ⟨⟦p.1⟧, Quotient.sound (hflip p.1 p.2)⟩

variable [Finite Φ]

/-- **The counts on doubled flags.** -/
theorem two_mul_defect_pillow (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x)
    (h₁ : ∀ x, r₁ (r₁ x) = x) (h₁' : ∀ x, r₁ x ≠ x) (h₂ : ∀ x, r₂ (r₂ x) = x)
    (h₂' : ∀ x, r₂ x ≠ x) :
    2 * defect (pillowEnd μ) (pillowSide r₁ r₂) pillowSheet =
      4 * Nat.card (Quotient (flagSetoid μ r₁ r₂)) + Nat.card Φ -
        2 * (numCircles r₁ r₂ + numCircles μ r₁ + numCircles μ r₂) := by
  have h := (isFlagSurface_pillow hμ hμ' h₁ h₁' h₂ h₂').card_eq_four_mul
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  unfold defect eulerChar
  rw [card_flagSetoid_pillow, numCircles_pillow_polygons, numCircles_pillow_points]
  omega

/-- The doubled flags of a surface are spherical exactly when the surface is. -/
theorem isSpherical_pillow_iff (h : IsFlagSurface r₀ r₁ r₂) :
    IsSpherical (pillowEnd r₀) (pillowSide r₁ r₂) pillowSheet ↔ IsSpherical r₀ r₁ r₂ := by
  have := two_mul_defect_pillow h.invol₀ h.ne₀ h.invol₁ h.ne₁ h.invol₂ h.ne₂
  have := h.card_eq_four_mul
  unfold IsSpherical defect eulerChar at *
  omega

omit [Finite Φ] in
/-- The lens at a side of a flag surface. -/
theorem eq_of_lens (h : IsFlagSurface r₀ r₁ r₂) {a u : Φ} (e : circleSetoid r₂ r₀ a u) :
    u = a ∨ u = r₀ a ∨ u = r₂ a ∨ u = r₂ (r₀ a) := by
  classical
  let T : Set Φ := {a, r₀ a, r₂ a, r₂ (r₀ a)}
  have key : ∀ z, z ∈ T → r₂ z ∈ T ∧ r₀ z ∈ T := by
    intro z hz
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl (h.invol₀ _)⟩
    · exact ⟨Or.inl (h.invol₂ _), Or.inr (Or.inr (Or.inr (h.comm _)))⟩
    · exact ⟨Or.inr (Or.inl (h.invol₂ _)),
        Or.inr (Or.inr (Or.inl (by rw [h.comm, h.invol₀])))⟩
  have hle : circleSetoid r₂ r₀ ≤ Setoid.ker (fun z => z ∈ T) := by
    refine circleSetoid_le (fun z => propext ⟨fun hz => (key z hz).1, fun hz => ?_⟩)
      fun z => propext ⟨fun hz => (key z hz).2, fun hz => ?_⟩
    · rw [← h.invol₂ z]; exact (key _ hz).1
    · rw [← h.invol₀ z]; exact (key _ hz).2
  simpa [T] using (iff_of_eq (hle e)).1 (Or.inl rfl)

variable [DecidableEq Φ] {a b : Φ}

omit [Finite Φ] in
/-- Old connections of the three involutions survive an exchange once the new pair is joined. -/
theorem flagSetoid_le_repair_end_sup (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x) (hab : a ≠ b) :
    flagSetoid μ r₁ r₂ ≤ flagSetoid (repair μ a b) r₁ r₂ ⊔ Setoid.ofPair a (μ a) := by
  set N := flagSetoid (repair μ a b) r₁ r₂
  refine sup_le ?_ ((le_sup_right : circleSetoid r₁ r₂ ≤ N).trans le_sup_left)
  rw [Contraction.circleSetoid_comm]
  refine (circleSetoid_le_repair_sup hμ hμ' hab).trans (sup_le_sup_right ?_ _)
  rw [Contraction.circleSetoid_comm]
  exact le_sup_left

/-- **Half a band keeps spheres** when its sides lie on one polygon, which a changing sign
certifies, or in two components. -/
theorem isSpherical_pillow_repair (h : IsFlagSurface r₀ r₁ r₂) (hsph : IsSpherical r₀ r₁ r₂)
    (hab : a ≠ b) (hab' : r₀ a ≠ b) (hlens : ¬ circleSetoid r₂ r₀ a b)
    (hgood : (circleSetoid r₁ r₀ a b ∧ ∃ ε : Φ → Bool, (∀ x, ε (r₁ x) = !ε x) ∧
        (∀ x, ε (r₀ x) = !ε x) ∧ ε a ≠ ε b) ∨ ¬ flagSetoid r₀ r₁ r₂ a b) :
    IsSpherical (pillowEnd (repair r₀ a b)) (pillowSide r₁ r₂) pillowSheet := by
  have hi := repair_repair (a := a) (b := b) h.invol₀
  have hn := repair_ne (a := a) (b := b) h.ne₀
  have hd := defect_nonneg (isFlagSurface_pillow hi hn h.invol₁ h.ne₁ h.invol₂ h.ne₂)
  have hold := two_mul_defect_pillow h.invol₀ h.ne₀ h.invol₁ h.ne₁ h.invol₂ h.ne₂
  have hnew := two_mul_defect_pillow hi hn h.invol₁ h.ne₁ h.invol₂ h.ne₂
  rw [(isSpherical_pillow_iff h).2 hsph] at hold
  have hc := Contraction.numCircles_comm (H := Φ)
  rw [hc r₀ r₁, hc r₀ r₂] at hold
  rw [hc (repair r₀ a b) r₁, hc (repair r₀ a b) r₂] at hnew
  have hN : ∀ {u v}, circleSetoid r₂ (repair r₀ a b) u v →
      flagSetoid (repair r₀ a b) r₁ r₂ u v := fun {u v} e =>
    (circleSetoid_le (fun x => flagSetoid_apply₂ _ _ _ x) fun x => flagSetoid_apply₀ _ _ _ x) e
  obtain ⟨hL, hjoin⟩ : numCircles r₂ (repair r₀ a b) + 1 = numCircles r₂ r₀ ∧
      flagSetoid (repair r₀ a b) r₁ r₂ a (r₀ a) := by
    rcases numCircles_repair h.invol₂ h.ne₂ h.invol₀ h.ne₀ hab hab' with
      ⟨e, -, e'⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    exacts [⟨e, hN e'⟩, absurd e hlens, absurd e hlens]
  have hsup := flagSetoid_le_repair_end_sup (r₁ := r₁) (r₂ := r₂) h.invol₀ h.ne₀ hab
  rw [Setoid.sup_ofPair_eq_self _ hjoin] at hsup
  have hle := Setoid.card_quotient_le_of_le hsup
  unfold IsSpherical
  rcases hgood with ⟨hsame, hsign⟩ | hne
  · rcases numCircles_repair h.invol₁ h.ne₁ h.invol₀ h.ne₀ hab hab' with
      ⟨-, e, -⟩ | ⟨hF, -, -⟩ | ⟨-, -, -, e⟩
    exacts [absurd hsame e, by omega, absurd hsign e]
  · have hn' : ¬ circleSetoid r₁ r₀ a b := fun e =>
      hne (flagSetoid_of_circle (Or.inl ((Contraction.circleSetoid_comm _ _).symm ▸ e)))
    have hle' : flagSetoid r₀ r₁ r₂ ⊔ Setoid.ofPair a b ≤ flagSetoid (repair r₀ a b) r₁ r₂ := by
      refine sup_le hsup (Setoid.eqvGen_le fun u v => ?_)
      rintro ⟨rfl, rfl⟩
      have := flagSetoid_apply₀ (repair r₀ u v) r₁ r₂ u
      rwa [(repair_apply h.invol₀ h.ne₀ hab).1] at this
    have := Setoid.card_quotient_le_of_le hle'
    have := Setoid.card_quotient_sup_ofPair_of_not_rel _ hne
    rcases numCircles_repair h.invol₁ h.ne₁ h.invol₀ h.ne₀ hab hab' with
      ⟨hF, -, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    exacts [by omega, absurd e hn', absurd e hn']

/-- **An exchange that cuts a lens**: flags of one polygon stay on one polygon or are
separated. -/
theorem circle_or_not_component_pillow (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x)
    (h₁ : ∀ x, r₁ (r₁ x) = x) (h₁' : ∀ x, r₁ x ≠ x) (h₂ : ∀ x, r₂ (r₂ x) = x)
    (h₂' : ∀ x, r₂ x ≠ x) (hab : a ≠ b) (hab' : μ a ≠ b)
    (hsph : IsSpherical (pillowEnd μ) (pillowSide r₁ r₂) pillowSheet)
    (hsph' : IsSpherical (pillowEnd (repair μ a b)) (pillowSide r₁ r₂) pillowSheet)
    (hlens : ¬ circleSetoid r₂ (repair μ a b) a (μ a)) {x y : Φ} (hxy : circleSetoid r₁ μ x y) :
    circleSetoid r₁ (repair μ a b) x y ∨ ¬ flagSetoid (repair μ a b) r₁ r₂ x y := by
  by_cases hone : circleSetoid r₁ (repair μ a b) a (μ a)
  · exact Or.inl (circleSetoid_le_repair hμ hμ' hab hone hxy)
  have hi := repair_repair (a := a) (b := b) hμ
  have hn := repair_ne (a := a) (b := b) hμ'
  have hold := two_mul_defect_pillow hμ hμ' h₁ h₁' h₂ h₂'
  have hnew := two_mul_defect_pillow hi hn h₁ h₁' h₂ h₂'
  rw [hsph] at hold
  rw [hsph'] at hnew
  have hc := Contraction.numCircles_comm (H := Φ)
  rw [hc μ r₁, hc μ r₂] at hold
  rw [hc (repair μ a b) r₁, hc (repair μ a b) r₂] at hnew
  have hsep : ¬ flagSetoid (repair μ a b) r₁ r₂ a (μ a) := fun e => by
    have hsup := flagSetoid_le_repair_end_sup (r₁ := r₁) (r₂ := r₂) hμ hμ' hab
    rw [Setoid.sup_ofPair_eq_self _ e] at hsup
    have := Setoid.card_quotient_le_of_le hsup
    rcases numCircles_repair h₁ h₁' hμ hμ' hab hab' with ⟨-, -, e'⟩ | ⟨hF, -, -⟩ | ⟨-, -, e', -⟩
    · exact hone e'
    swap; · exact hone e'
    rcases numCircles_repair h₂ h₂' hμ hμ' hab hab' with ⟨-, -, e'⟩ | ⟨hL, -, -⟩ | ⟨-, -, e', -⟩
    · exact hlens e'
    swap; · exact hlens e'
    omega
  have hN : ∀ {u v}, circleSetoid r₁ (repair μ a b) u v →
      flagSetoid (repair μ a b) r₁ r₂ u v := fun {u v} e =>
    flagSetoid_of_circle (Or.inl ((Contraction.circleSetoid_comm _ _).symm ▸ e))
  refine (circle_or_of_repair hμ hμ' hab hxy).imp_right fun e eN => hsep ?_
  rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact Setoid.trans' _ (Setoid.symm' _ (hN e))
      (Setoid.trans' _ eN (Setoid.symm' _ (hN e')))
  · exact Setoid.trans' _ (hN e')
      (Setoid.trans' _ (Setoid.symm' _ eN) (hN e))

end NormalSurfaces.FlagMove
