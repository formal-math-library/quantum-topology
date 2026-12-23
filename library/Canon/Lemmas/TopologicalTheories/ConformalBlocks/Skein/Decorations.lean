/-
The decorated surfaces of a marked surface.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor

/-!
# The decorated surfaces of a marked surface

A marked surface with colours of its marked points gives decorated surfaces, one for each choice of
framing vectors on its rays.

## Main results

* `FarTopology.ConformalBlocks.SurfaceDecoration.exists_decorate_eq_iff`: which decorated surfaces
  these are.
-/

open AlgebraicTopology BordismB DGGPR Set
open scoped Manifold

namespace FarTopology.ConformalBlocks.SurfaceDecoration

universe u

variable {C : Type u} {S : MarkedSurface}

/-- **The decorated surfaces of a marked surface** are those on the same surface, with the real span
of the Lagrangian subgroup, whose marks are at the marked points, positive, with their colours and
framed along their rays. -/
theorem exists_decorate_eq_iff {col : S.points → C} {kept : Set S.points} {L hL M hM hM'} :
    (∃ δ : SurfaceDecoration S, δ.decorate col kept = ⟨⟨S.surface, L, hL⟩, M, hM, hM'⟩) ↔
      L = Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian) ∧
      (∀ m ∈ M, ∃ p ∈ kept, m.pt = p ∧ m.positive = true ∧ m.colour = col p ∧
        rayOfNeZero ℝ m.vec m.vec_ne_zero = S.ray p) ∧
      ∀ p ∈ kept, ∃ m ∈ M, m.pt = p := by
  constructor
  · rintro ⟨δ, h⟩
    cases h
    refine ⟨rfl, ?_, fun p hp => ⟨δ.mark col p, ⟨p, hp, rfl⟩, rfl⟩⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl, rfl, rfl, (δ p).2.2⟩
  · rintro ⟨rfl, h, h'⟩
    have hδ : ∀ p : S.points, ∃ v : {v : TangentSpace (𝓡 2) (p : S.surface.carrier) //
        ∃ h : v ≠ 0, rayOfNeZero ℝ v h = S.ray p}, p ∈ kept → ∃ m ∈ M, m.pt = p ∧
          (m.vec : EuclideanSpace ℝ (Fin 2)) = v.1 := by
      intro p
      by_cases hp : p ∈ kept
      · obtain ⟨m, hm, hmp⟩ := h' p hp
        obtain ⟨q, -, hq, -, -, hr⟩ := h m hm
        obtain rfl : q = p := Subtype.ext (hq.symm.trans hmp)
        exact ⟨⟨m.vec, m.vec_ne_zero, hr⟩, fun _ => ⟨m, hm, hmp, rfl⟩⟩
      · exact ⟨⟨(S.ray p).someVector, (S.ray p).someVector_ne_zero, (S.ray p).someVector_ray⟩,
          fun h => absurd h hp⟩
    choose δ hδ using hδ
    have hmark : ∀ p ∈ kept, mark δ col p ∈ M := by
      intro p hp
      obtain ⟨m, hm, hmp, hv⟩ := hδ p hp
      obtain ⟨q, -, hq, ht, hc, -⟩ := h m hm
      obtain rfl : q = p := Subtype.ext (hq.symm.trans hmp)
      obtain ⟨x, t, v, hv0, c⟩ := m
      dsimp only at hq ht hc hv
      subst hq ht hc hv
      exact hm
    have hM0 : mark δ col '' kept = M := by
      refine Set.Subset.antisymm (Set.image_subset_iff.2 hmark) fun m hm => ?_
      obtain ⟨p, hp, hmp, -⟩ := h m hm
      exact ⟨p, hp, hM' (hmark p hp) hm hmp.symm⟩
    subst hM0
    exact ⟨δ, rfl⟩

end FarTopology.ConformalBlocks.SurfaceDecoration
