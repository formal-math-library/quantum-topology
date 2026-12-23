/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.LiftGluing

/-!
# An exact lift descends to a developing surface

The converse of `NormalSurfaces.Haken.isExactSurface_lift`: cocycles on the lifted flags of a
surface are cocycles on the flags of its lift to the copies of the tetrahedra, so a surface
whose lift is exact develops.

* `NormalSurfaces.Haken.develops_of_isExactSurface_lift`: the descent.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  (hκ : ∀ f, κ f * κ (g.partner f) = 1) {x : τ × Fin 10 → ℕ}

/-- **A surface with an exact lift develops.** -/
theorem develops_of_isExactSurface_lift
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hE : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))) :
    FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => κ (φ.tetrahedron, φ.face) := by
  intro H _ F hF₁ hF₂
  let F' : CellFlag (liftCoordinates G x) → H := fun ψ =>
    F ⟨ψ.tetrahedron.1, ψ.face, ψ.corner, ψ.far, ψ.index, ψ.face_ne_corner, ψ.face_ne_far,
      ψ.corner_ne_far, ψ.index_lt⟩ ψ.tetrahedron.2
  have hF' : ∀ φ h, F' (liftFlag φ h) = F φ h := fun _ _ => rfl
  obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := hE H F' (fun ψ => by
      obtain ⟨φ, h, rfl⟩ := exists_liftFlag ψ
      rw [sidePerm_liftFlag, hF', hF', hF₁]) fun ψ => by
      obtain ⟨φ, h, rfl⟩ := exists_liftFlag ψ
      rw [sheetPerm_liftFlag hκ hx, endPerm_liftFlag, endPerm_liftFlag, hF', hF', hF', hF']
      exact hF₂ φ h
  refine ⟨fun φ h => Q (liftFlag φ h), fun φ h => ?_, fun φ h => ?_, fun φ h => ?_⟩
  · simpa only [sidePerm_liftFlag] using hQ₁ (liftFlag φ h)
  · simpa only [sheetPerm_liftFlag hκ hx] using hQ₂ (liftFlag φ h)
  · simpa only [endPerm_liftFlag, hF'] using hQ (liftFlag φ h)

end NormalSurfaces.Haken
