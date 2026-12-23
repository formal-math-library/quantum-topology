/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.State

/-!
# Bands

A band joins the regions of two coloured points in one face and in the face glued to it.

* `NormalSurfaces.State.IsBandAt`: a band at given points of a given face.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- `Q'` arises from `Q` by joining the regions of `p` and `r` in the face `f` and in its
partner. -/
structure IsBandAt (Q Q' : State g N) (f : τ × Fin 4) (p r : Point N) : Prop where
  /-- The first point is coloured on the face. -/
  rel_left : Q.rel f p p
  /-- The second point is coloured on the face. -/
  rel_right : Q.rel f r r
  /-- The regions are different. -/
  not_rel : ¬ Q.rel f p r
  /-- No point changes its colour. -/
  pts_eq : Q'.pts = Q.pts
  /-- The other faces keep their regions. -/
  rel_eq : ∀ h, h ≠ f → h ≠ g.partner f → Q'.rel h = Q.rel h
  /-- In the face only these two regions become one. -/
  rel_iff : ∀ x y, Q'.rel f x y ↔
    Q.rel f x y ∨ Q.rel f x p ∧ Q.rel f r y ∨ Q.rel f x r ∧ Q.rel f p y

/-- A band makes a state larger. -/
theorem IsBandAt.le {Q Q' : State g N} {f : τ × Fin 4} {p r : Point N} (h : IsBandAt Q Q' f p r) :
    Q ≤ Q' := by
  refine ⟨fun t x hx => h.pts_eq ▸ hx, fun k x y hxy => ?_⟩
  by_cases hk : k = f
  · subst hk
    exact (h.rel_iff x y).2 (Or.inl hxy)
  by_cases hk' : k = g.partner f
  · subst hk'
    have hback := Q.rel_map _ x y hxy
    rw [g.partner_partner, g.vertexMap_partner] at hback
    simpa [← Point.map_mul] using Q'.rel_map f _ _ ((h.rel_iff _ _).2 (Or.inl hback))
  · exact h.rel_eq k hk hk' ▸ hxy

end State

end NormalSurfaces
