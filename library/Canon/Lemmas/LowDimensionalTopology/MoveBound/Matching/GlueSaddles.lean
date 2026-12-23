/-
Polygons other than bigons and the exchange of pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Quads
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.ReplacePieces

/-!
# Flags away from bigons and the exchange of pieces

An exchange of pieces keeps the polygons of the copy and of the rest, so the flags away from bigons
of the new surface are those of the copy and of the rest.

## Main results

* `LowDimensionalTopology.Matching.IsPieceExchange.card_not_comm_add`: the count for flag surfaces.
* `LowDimensionalTopology.Matching.Sheet.PieceShift.card_saddle_surface`: the count for sheets.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {Φ Ψ : Type*} {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ} {h₂ : ∀ φ, r₂ (r₂ φ) = φ}
  {A B : Set Φ} {E : A ⊕ (Bᶜ : Set Φ) ≃ Ψ}

/-- A flag of the copy has a bigon when its original has one. -/
theorem IsPieceExchange.comm_copy_iff (h : IsPieceExchange r₀ r₁ r₂ h₂ A B s₀ s₁ s₂ E) (x : A) :
    s₀ (s₁ (E (.inl x))) = s₁ (s₀ (E (.inl x))) ↔ r₀ (r₁ x.1) = r₁ (r₀ x.1) := by
  have m₀ : r₀ x.1 ∈ A := (h.pieceA.mem₀ _).2 x.2
  have m₁ : r₁ x.1 ∈ A := (h.pieceA.mem₁ _).2 x.2
  rw [h.copy₁ x ⟨_, m₁⟩ rfl, h.copy₀ x ⟨_, m₀⟩ rfl,
    h.copy₀ ⟨_, m₁⟩ ⟨_, (h.pieceA.mem₀ _).2 m₁⟩ rfl,
    h.copy₁ ⟨_, m₀⟩ ⟨_, (h.pieceA.mem₁ _).2 m₀⟩ rfl]
  simp

/-- A flag of the rest has a bigon when it had one. -/
theorem IsPieceExchange.comm_rest_iff (h : IsPieceExchange r₀ r₁ r₂ h₂ A B s₀ s₁ s₂ E)
    (x : (Bᶜ : Set Φ)) :
    s₀ (s₁ (E (.inr x))) = s₁ (s₀ (E (.inr x))) ↔ r₀ (r₁ x.1) = r₁ (r₀ x.1) := by
  have m₀ : r₀ x.1 ∈ Bᶜ := fun e => x.2 ((h.pieceB.mem₀ _).1 e)
  have m₁ : r₁ x.1 ∈ Bᶜ := fun e => x.2 ((h.pieceB.mem₁ _).1 e)
  rw [h.rest₁ x ⟨_, m₁⟩ rfl, h.rest₀ x ⟨_, m₀⟩ rfl,
    h.rest₀ ⟨_, m₁⟩ ⟨_, fun e => m₁ ((h.pieceB.mem₀ _).1 e)⟩ rfl,
    h.rest₁ ⟨_, m₀⟩ ⟨_, fun e => m₀ ((h.pieceB.mem₁ _).1 e)⟩ rfl]
  simp

/-- **An exchange of pieces exchanges their flags away from bigons.** -/
theorem IsPieceExchange.card_not_comm_add [Finite Φ]
    (h : IsPieceExchange r₀ r₁ r₂ h₂ A B s₀ s₁ s₂ E) :
    Nat.card {w : Ψ // s₀ (s₁ w) ≠ s₁ (s₀ w)} +
        Nat.card {x : B // r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)} =
      Nat.card {x : Φ // r₀ (r₁ x) ≠ r₁ (r₀ x)} +
        Nat.card {x : A // r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)} := by
  classical
  have e₁ : Nat.card {w : Ψ // s₀ (s₁ w) ≠ s₁ (s₀ w)} =
      Nat.card {x : A // r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)} +
        Nat.card {x : (Bᶜ : Set Φ) // r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr ((E.symm.subtypeEquiv fun w => ?_).trans
      (Equiv.subtypeSum (p := fun y : A ⊕ (Bᶜ : Set Φ) =>
        y.elim (fun x => r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)) fun x => r₀ (r₁ x.1) ≠ r₁ (r₀ x.1))))
    obtain ⟨y, rfl⟩ := E.surjective w
    rw [E.symm_apply_apply]
    rcases y with x | x
    · exact not_congr (h.comm_copy_iff x)
    · exact not_congr (h.comm_rest_iff x)
  have e₂ : Nat.card {x : Φ // r₀ (r₁ x) ≠ r₁ (r₀ x)} =
      Nat.card {x : B // r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)} +
        Nat.card {x : (Bᶜ : Set Φ) // r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr (((Equiv.Set.sumCompl B).symm.subtypeEquiv fun w => ?_).trans
      (Equiv.subtypeSum (p := fun y : B ⊕ (Bᶜ : Set Φ) =>
        y.elim (fun x => r₀ (r₁ x.1) ≠ r₁ (r₀ x.1)) fun x => r₀ (r₁ x.1) ≠ r₁ (r₀ x.1))))
    obtain ⟨y, rfl⟩ := (Equiv.Set.sumCompl B).surjective w
    rw [Equiv.symm_apply_apply]
    rcases y with x | x <;> exact Iff.rfl
  omega

namespace Sheet.PieceShift

variable {n : ℕ} [NeZero n] {R : Rim n} {S : Sheet R} (X : S.PieceShift)

/-- **The flags away from bigons after the exchange.** -/
theorem card_saddle_surface :
    Nat.card X.surface.Saddle + Nat.card {x : X.B // ¬ S.InBigon x.1} =
      Nat.card S.Saddle + Nat.card {x : X.A // ¬ S.InBigon x.1} :=
  X.isPieceExchange.card_not_comm_add

end Sheet.PieceShift

end LowDimensionalTopology.Matching
