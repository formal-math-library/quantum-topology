/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Flags
import Canon.Lemmas.NormalSurfaces.Pattern.FlagStep

/-!
# The surface of the other side

The two sides of a state have the same surface: exchanging the coloured and the uncoloured point
of a crossing carries the three involutions to those of the other side.

* `NormalSurfaces.State.chi_dual`, `numComponents_dual`, `isSpherical_dual_iff`, `weight_dual`.
* `NormalSurfaces.State.isSpherical_iff_defect`, `NormalSurfaces.State.chi_le`: the defect of the
  surface of a state is not negative and vanishes exactly for spheres.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces

variable {Φ Ψ : Type*}

/-- A map that commutes with two pairs of involutions keeps their circles. -/
theorem circleSetoid_map (e : Φ → Ψ) {a b : Φ → Φ} {a' b' : Ψ → Ψ} (ha : ∀ φ, e (a φ) = a' (e φ))
    (hb : ∀ φ, e (b φ) = b' (e φ)) {φ ψ : Φ} (h : circleSetoid a b φ ψ) :
    circleSetoid a' b' (e φ) (e ψ) :=
  (circleSetoid_le (r := Setoid.comap e (circleSetoid a' b'))
    (fun x => by
      rw [Setoid.comap_rel, ha]
      exact circleSetoid_left a' b' _)
    (fun x => by
      rw [Setoid.comap_rel, hb]
      exact circleSetoid_right a' b' _)) h

/-- A bijection that commutes with two pairs of maps gives as many circles. -/
theorem numCircles_congr (e : Φ ≃ Ψ) {a b : Φ → Φ} {a' b' : Ψ → Ψ}
    (ha : ∀ φ, e (a φ) = a' (e φ)) (hb : ∀ φ, e (b φ) = b' (e φ)) :
    numCircles a b = numCircles a' b' :=
  Nat.card_congr (Quotient.congr e fun φ ψ => ⟨circleSetoid_map e ha hb, fun h => by
    simpa using circleSetoid_map e.symm
      (fun x => e.injective (by simp [ha]) : ∀ x, e.symm (a' x) = a (e.symm x))
      (fun x => e.injective (by simp [hb]) : ∀ x, e.symm (b' x) = b (e.symm x)) h⟩)

/-- A bijection that commutes with three involutions gives as many components. -/
theorem card_flagSetoid_congr (e : Φ ≃ Ψ) {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ}
    (h₀ : ∀ φ, e (r₀ φ) = s₀ (e φ)) (h₁ : ∀ φ, e (r₁ φ) = s₁ (e φ))
    (h₂ : ∀ φ, e (r₂ φ) = s₂ (e φ)) :
    Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) = Nat.card (Quotient (flagSetoid s₀ s₁ s₂)) := by
  refine Nat.card_congr (Quotient.congr e fun φ ψ => ⟨fun h => ?_, fun h => ?_⟩)
  · refine (flagSetoid_le (r := Setoid.comap e (flagSetoid s₀ s₁ s₂))
      (fun x => ?_) (fun x => ?_) fun x => ?_) h <;> rw [Setoid.comap_rel]
    · exact h₀ x ▸ flagSetoid_apply₀ _ _ _ _
    · exact h₁ x ▸ flagSetoid_apply₁ _ _ _ _
    · exact h₂ x ▸ flagSetoid_apply₂ _ _ _ _
  · have := (flagSetoid_le (r := Setoid.comap e.symm (flagSetoid r₀ r₁ r₂))
      (fun x => ?_) (fun x => ?_) fun x => ?_) h
    · simpa [Setoid.comap_rel] using this
    all_goals rw [Setoid.comap_rel]
    · rw [show e.symm (s₀ x) = r₀ (e.symm x) from e.injective (by simp [h₀])]
      exact flagSetoid_apply₀ _ _ _ _
    · rw [show e.symm (s₁ x) = r₁ (e.symm x) from e.injective (by simp [h₁])]
      exact flagSetoid_apply₁ _ _ _ _
    · rw [show e.symm (s₂ x) = r₂ (e.symm x) from e.injective (by simp [h₂])]
      exact flagSetoid_apply₂ _ _ _ _

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} (Q : State g N)

/-- A crossing as one of the other side: the two points exchange their places. -/
def Crossing.swap {Q : State g N} (φ : Q.Crossing) : Q.dual.Crossing :=
  ⟨φ.tetrahedron, φ.face, φ.far, φ.near, φ.onFace_far, φ.onFace_near, φ.adj.symm, φ.far_notMem,
    fun e => e φ.near_mem⟩

/-- The crossings of the two sides correspond. -/
def crossingDualEquiv : Q.Crossing ≃ Q.dual.Crossing where
  toFun := Crossing.swap
  invFun φ := ⟨φ.tetrahedron, φ.face, φ.far, φ.near, φ.onFace_far, φ.onFace_near, φ.adj.symm,
    not_not.1 φ.far_notMem, φ.near_mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exchanging the sides keeps the other end of an arc. -/
theorem swap_endPerm (φ : Q.Crossing) :
    Q.crossingDualEquiv (Q.endPerm φ) = Q.dual.endPerm (Q.crossingDualEquiv φ) := by
  refine (Crossing.IsOtherEnd.endFlip_eq ?_).symm
  obtain ⟨hne, ht, ha, hrel, hdual⟩ := φ.isOtherEnd_endFlip
  refine ⟨fun e => hne (Q.crossingDualEquiv.injective e), ht, ha, hdual, ?_⟩
  change Q.dual.dual.rel (φ.tetrahedron, φ.face) φ.near φ.endFlip.near
  rw [dual_dual]
  exact hrel

/-- Exchanging the sides keeps the other face. -/
theorem swap_sidePerm (φ : Q.Crossing) :
    Q.crossingDualEquiv (Q.sidePerm φ) = Q.dual.sidePerm (Q.crossingDualEquiv φ) :=
  Crossing.eq_sideFlip rfl rfl rfl φ.sideFlip_face_ne

/-- Exchanging the sides keeps the other tetrahedron. -/
theorem swap_sheetPerm (φ : Q.Crossing) :
    Q.crossingDualEquiv (Q.sheetPerm φ) = Q.dual.sheetPerm (Q.crossingDualEquiv φ) :=
  rfl

/-- The other side has the same Euler characteristic. -/
theorem chi_dual : Q.dual.chi = Q.chi := by
  have h₀ := Q.swap_endPerm
  have h₁ := Q.swap_sidePerm
  have h₂ := Q.swap_sheetPerm
  unfold chi eulerChar
  rw [numCircles_congr Q.crossingDualEquiv h₁ h₂, numCircles_congr Q.crossingDualEquiv h₀ h₂,
    numCircles_congr Q.crossingDualEquiv h₀ h₁]

/-- The other side has as many components. -/
theorem numComponents_dual : Q.dual.numComponents = Q.numComponents :=
  (card_flagSetoid_congr Q.crossingDualEquiv Q.swap_endPerm Q.swap_sidePerm Q.swap_sheetPerm).symm

/-- The other side is spherical exactly when the state is. -/
theorem isSpherical_dual_iff : Q.dual.IsSpherical ↔ Q.IsSpherical := by
  rw [IsSpherical, IsSpherical, chi_dual, numComponents_dual]

/-- The other side has the same weight. -/
theorem weight_dual : Q.dual.weight = Q.weight :=
  (Nat.card_congr Q.crossingDualEquiv).symm

/-- Spherical states are those without defect. -/
theorem isSpherical_iff_defect :
    Q.IsSpherical ↔ FlagMove.IsSpherical Q.endPerm Q.sidePerm Q.sheetPerm := by
  unfold IsSpherical FlagMove.IsSpherical FlagMove.defect chi numComponents
  exact ⟨fun h => sub_eq_zero.2 h.symm, fun h => (sub_eq_zero.1 h).symm⟩

/-- The Euler characteristic is at most twice the number of components. -/
theorem chi_le [Finite τ] : Q.chi ≤ 2 * Q.numComponents :=
  sub_nonneg.1 (FlagMove.defect_nonneg Q.isFlagSurface)

end State

end NormalSurfaces
