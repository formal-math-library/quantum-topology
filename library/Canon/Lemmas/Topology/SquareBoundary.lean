/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The boundary of the square

The square `[x, y] × [x, y]` is a manifold with corners.  Its boundary consists of the points
with a coordinate at an end of the interval; it is connected, and it stays connected when the
corner `(x, x)` is taken out.
-/

open Set

open scoped Manifold Fact.Manifold

namespace Manifold

variable (x y : ℝ) [Fact (x < y)]

/-- The boundary of the square `[x, y] × [x, y]` consists of the points with a coordinate at an
end of the interval. -/
theorem mem_boundary_square_iff (p : Icc x y × Icc x y) :
    p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc x y × Icc x y) ↔
      p.1 = ⊥ ∨ p.1 = ⊤ ∨ p.2 = ⊥ ∨ p.2 = ⊤ := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  obtain ⟨a, b⟩ := p
  simp only [Set.prod, mem_union, mem_ofPred_eq, mem_univ, true_and, and_true, mem_insert_iff,
    mem_singleton_iff]
  tauto

/-- For `x < y` the interval `Icc x y` is a connected space. -/
private theorem connectedSpace_Icc : ConnectedSpace (Icc x y) :=
  isConnected_iff_connectedSpace.mp (isConnected_Icc (Fact.out : x < y).le)

/-- The boundary of the square is connected. -/
theorem isPreconnected_boundary_square :
    IsPreconnected (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc x y × Icc x y)) := by
  have := connectedSpace_Icc x y
  have hb : IsPreconnected ((univ : Set (Icc x y)) ×ˢ ({⊥} : Set (Icc x y))) :=
    isPreconnected_univ.prod isPreconnected_singleton
  have ht : IsPreconnected ((univ : Set (Icc x y)) ×ˢ ({⊤} : Set (Icc x y))) :=
    isPreconnected_univ.prod isPreconnected_singleton
  have hl : IsPreconnected (({⊥} : Set (Icc x y)) ×ˢ (univ : Set (Icc x y))) :=
    isPreconnected_singleton.prod isPreconnected_univ
  have hr : IsPreconnected (({⊤} : Set (Icc x y)) ×ˢ (univ : Set (Icc x y))) :=
    isPreconnected_singleton.prod isPreconnected_univ
  have h1 := IsPreconnected.union ((⊥ : Icc x y), (⊥ : Icc x y)) (by simp) (by simp) hb hl
  have h2 := IsPreconnected.union ((⊥ : Icc x y), (⊤ : Icc x y)) (by simp) (by simp) h1 ht
  have h3 := IsPreconnected.union ((⊤ : Icc x y), (⊤ : Icc x y)) (by simp) (by simp) h2 hr
  convert h3 using 1
  ext ⟨a, b⟩
  rw [mem_boundary_square_iff]
  simp only [mem_union, mem_prod, mem_univ, true_and, and_true, mem_singleton_iff]
  tauto

/-- The boundary of the square without the corner `(x, x)` is connected. -/
theorem isPreconnected_boundary_square_diff :
    IsPreconnected (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc x y × Icc x y) \ {(⊥, ⊥)}) := by
  have := connectedSpace_Icc x y
  have hbt : (⊥ : Icc x y) < ⊤ := (Fact.out : x < y)
  have hb : IsPreconnected ((Ioi ⊥ : Set (Icc x y)) ×ˢ ({⊥} : Set (Icc x y))) :=
    isPreconnected_Ioi.prod isPreconnected_singleton
  have ht : IsPreconnected ((univ : Set (Icc x y)) ×ˢ ({⊤} : Set (Icc x y))) :=
    isPreconnected_univ.prod isPreconnected_singleton
  have hl : IsPreconnected (({⊥} : Set (Icc x y)) ×ˢ (Ioi ⊥ : Set (Icc x y))) :=
    isPreconnected_singleton.prod isPreconnected_Ioi
  have hr : IsPreconnected (({⊤} : Set (Icc x y)) ×ˢ (univ : Set (Icc x y))) :=
    isPreconnected_singleton.prod isPreconnected_univ
  have h1 := IsPreconnected.union ((⊥ : Icc x y), (⊤ : Icc x y)) (by simp [hbt]) (by simp) hl ht
  have h2 := IsPreconnected.union ((⊤ : Icc x y), (⊤ : Icc x y)) (by simp) (by simp) h1 hr
  have h3 := IsPreconnected.union ((⊤ : Icc x y), (⊥ : Icc x y)) (by simp) (by simp [hbt]) h2 hb
  convert h3 using 1
  ext ⟨a, b⟩
  have hne : (⊥ : Icc x y) ≠ ⊤ := ne_of_lt hbt
  have ha : a ∈ Ioi (⊥ : Icc x y) ↔ a ≠ ⊥ := mem_Ioi.trans bot_lt_iff_ne_bot
  have hb' : b ∈ Ioi (⊥ : Icc x y) ↔ b ≠ ⊥ := mem_Ioi.trans bot_lt_iff_ne_bot
  simp only [mem_sdiff, mem_boundary_square_iff, mem_singleton_iff, Prod.mk.injEq, mem_union,
    mem_prod, mem_univ, true_and, and_true, ha, hb']
  constructor
  · rintro ⟨h | h | h | h, hc⟩
    · subst h; tauto
    · subst h; tauto
    · subst h; tauto
    · subst h; tauto
  · rintro (((⟨rfl, h⟩ | rfl) | rfl) | ⟨h, rfl⟩)
    · exact ⟨Or.inl rfl, fun h' => h h'.2⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h' => hne h'.2.symm⟩
    · exact ⟨Or.inr (Or.inl rfl), fun h' => hne h'.1.symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h' => h h'.1⟩

end Manifold
