/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagPillow
import Canon.Lemmas.NormalSurfaces.Pattern.FlagReplace

/-!
# Sewing anew on doubled flags

The doubled flags of a pairing of ends stay spherical when the sides round two points are sewn
anew and the first exchange splits a polygon or joins two components.  The points are counted on
the surface that the sides and sheets bound.

* `NormalSurfaces.FlagMove.defect_pillow_repair_le`: the first exchange.
* `NormalSurfaces.FlagMove.isSpherical_pillow_replace`: **spheres stay spheres.**
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} [Finite Φ] {μ r₀ r₂ τ σ : Perm Φ}

/-- The first exchange of the sides on doubled flags does not raise the defect when it splits a
polygon, which a changing sign certifies, or joins two components. -/
theorem defect_pillow_repair_le [DecidableEq Φ] (hμ : ∀ x, μ (μ x) = x)
    (hμ' : ∀ x, μ x ≠ x) (h : IsFlagSurface r₀ τ r₂) {a b : Φ} (hab : a ≠ b) (hab' : τ a ≠ b)
    (hPQ : ¬ circleSetoid r₂ τ a b)
    (hgood : (circleSetoid μ τ a b ∧ ∃ ε : Φ → Bool, (∀ x, ε (μ x) = !ε x) ∧
        (∀ x, ε (τ x) = !ε x) ∧ ε a ≠ ε b) ∨ ¬ flagSetoid μ τ r₂ a b) :
    numCircles r₂ (repair τ a b) + 1 = numCircles r₂ τ ∧
      defect (pillowEnd μ) (pillowSide (repair τ a b) r₂) pillowSheet ≤
        defect (pillowEnd μ) (pillowSide τ r₂) pillowSheet := by
  have hi := repair_repair (a := a) (b := b) h.invol₁
  have hn := repair_ne (a := a) (b := b) h.ne₁
  obtain ⟨hV, hjoin⟩ : numCircles r₂ (repair τ a b) + 1 = numCircles r₂ τ ∧
      circleSetoid r₂ (repair τ a b) a (τ a) := by
    rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab hab' with
      ⟨e, -, e'⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    exacts [⟨e, e'⟩, absurd e hPQ, absurd e hPQ]
  refine ⟨hV, ?_⟩
  have hold := two_mul_defect_pillow (r₁ := τ) hμ hμ' h.invol₁ h.ne₁ h.invol₂ h.ne₂
  have hnew := two_mul_defect_pillow (r₁ := repair τ a b) hμ hμ' hi hn h.invol₂ h.ne₂
  rw [Contraction.numCircles_comm τ r₂] at hold
  rw [Contraction.numCircles_comm (repair τ a b) r₂] at hnew
  -- old connections survive, as the two new sides meet at one point
  have hsup : flagSetoid μ τ r₂ ≤ flagSetoid μ (repair τ a b) r₂ := by
    refine sup_le ?_ ?_
    · refine (circleSetoid_le_repair_sup h.invol₁ h.ne₁ hab).trans ?_
      refine sup_le le_sup_left (Setoid.eqvGen_le ?_)
      rintro u v ⟨rfl, rfl⟩
      exact flagSetoid_of_circle (Or.inr hjoin)
    · rw [Contraction.circleSetoid_comm τ r₂]
      refine (circleSetoid_le_repair_sup h.invol₁ h.ne₁ hab).trans ?_
      refine sup_le ?_ (Setoid.eqvGen_le ?_)
      · exact fun {u v} e => flagSetoid_of_circle (Or.inr e)
      · rintro u v ⟨rfl, rfl⟩
        exact flagSetoid_of_circle (Or.inr hjoin)
  have hle := Setoid.card_quotient_le_of_le hsup
  rcases hgood with ⟨hsame, hsign⟩ | hne
  · rcases numCircles_repair hμ hμ' h.invol₁ h.ne₁ hab hab' with
      ⟨-, e, -⟩ | ⟨hF, -, -⟩ | ⟨-, -, -, e⟩
    exacts [absurd hsame e, by omega, absurd hsign e]
  · have hle' : flagSetoid μ τ r₂ ⊔ Setoid.ofPair a b ≤ flagSetoid μ (repair τ a b) r₂ := by
      refine sup_le hsup (Setoid.eqvGen_le ?_)
      rintro u v ⟨rfl, rfl⟩
      have := flagSetoid_apply₁ μ (repair τ u v) r₂ u
      rwa [(repair_apply h.invol₁ h.ne₁ hab).1] at this
    have := Setoid.card_quotient_le_of_le hle'
    have := Setoid.card_quotient_sup_ofPair_of_not_rel _ hne
    rcases numCircles_repair hμ hμ' h.invol₁ h.ne₁ hab hab' with
      ⟨hF, -, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    exacts [by omega, absurd (flagSetoid_of_circle (Or.inl e)) hne,
      absurd (flagSetoid_of_circle (Or.inl e)) hne]

/-- **Doubled flags stay spherical** when the sides round the two points of `a` and `σ a` are
sewn anew and the first exchange splits a polygon or joins two components. -/
theorem isSpherical_pillow_replace (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x)
    (h : IsFlagSurface r₀ τ r₂)
    (hsph : IsSpherical (pillowEnd μ) (pillowSide τ r₂) pillowSheet) {a : Φ}
    (hσ : ∀ x, σ (σ x) = x) (hσ' : ∀ x, σ x ≠ x)
    (hdiff : ∀ x, τ x ≠ σ x ↔ circleSetoid r₂ τ a x ∨ circleSetoid r₂ τ (σ a) x)
    (hPQ : ¬ circleSetoid r₂ τ a (σ a))
    (hcomm : ∀ x, τ x ≠ σ x → σ (τ x) = τ (σ x))
    (hr₂ : ∀ x, τ x ≠ σ x → σ (r₂ x) = r₂ (σ x) ∧ σ x ≠ r₂ x)
    (hgood : (circleSetoid μ τ a (σ a) ∧ ∃ ε : Φ → Bool, (∀ x, ε (μ x) = !ε x) ∧
        (∀ x, ε (τ x) = !ε x) ∧ ε a ≠ ε (σ a)) ∨ ¬ flagSetoid μ τ r₂ a (σ a)) :
    IsSpherical (pillowEnd μ) (pillowSide σ r₂) pillowSheet := by
  classical
  have ha : τ a ≠ σ a := (hdiff a).2 (Or.inl (Setoid.refl' _ a))
  have hab : a ≠ σ a := (hσ' a).symm
  have hmem : ∀ x, τ x ≠ σ x → τ (σ x) ≠ x := fun x hx e => hx (by
    conv_lhs => rw [← e]
    rw [h.invol₁])
  have hpts := numCircles_replace h hPQ hdiff hσ hσ' hmem hr₂
  obtain ⟨hV, hd⟩ := defect_pillow_repair_le hμ hμ' h hab ha hPQ hgood
  obtain ⟨hcomm', hn⟩ := repair_towards h.invol₁ h.ne₁ hσ hσ' ha hcomm
  set τ' := repair τ a (σ a) with hτ'
  have hp : IsFlagSurface (pillowEnd μ) (pillowSide τ' r₂) pillowSheet :=
    isFlagSurface_pillow hμ hμ' (repair_repair h.invol₁) (repair_ne h.ne₁) h.invol₂ h.ne₂
  have hq : IsFlagSurface (pillowEnd μ) (pillowSide σ r₂) pillowSheet :=
    isFlagSurface_pillow hμ hμ' hσ hσ' h.invol₂ h.ne₂
  -- the sides differ on the first copy alone
  have himage : {p : Φ × Bool | pillowSide τ' r₂ p ≠ pillowSide σ r₂ p} =
      (fun x => (x, false)) '' {x | τ' x ≠ σ x} := by
    ext ⟨x, b⟩
    cases b <;> simp [pillowSide]
  obtain ⟨-, heq⟩ := numCircles_le_and_defect_le_of_commute (r₀ := pillowEnd μ)
    (r₂ := pillowSheet) hq.invol₁ hq.ne₁ _ (pillowSide τ' r₂) rfl hp fun ⟨x, b⟩ hx => by
      cases b
      · simp only [pillowSide] at hx ⊢
        simp only [ne_eq, prodCongrLeft_apply, Prod.mk.injEq, and_true, cond_false] at hx
        simp [hcomm' x hx]
      · exact absurd rfl hx
  rw [himage, Set.ncard_image_of_injective _ fun x y e => congrArg Prod.fst e,
    Contraction.numCircles_comm (pillowSheet (Φ := Φ)) (pillowSide σ r₂), numCircles_pillow_points,
    Contraction.numCircles_comm (pillowSheet (Φ := Φ)) (pillowSide τ' r₂), numCircles_pillow_points,
    Contraction.numCircles_comm σ r₂, Contraction.numCircles_comm τ' r₂] at heq
  have := heq (by omega)
  have := defect_nonneg hq
  unfold IsSpherical at *
  omega

end NormalSurfaces.FlagMove
