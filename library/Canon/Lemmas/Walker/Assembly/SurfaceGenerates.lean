/-
The group of a Heegaard surface maps onto those of the two handlebodies.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.HandlebodyLoops
import Canon.Lemmas.Manifold3.Heegaard

/-!
# The loops of a Heegaard surface generate those of the handlebodies

The standard handlebody is the product of a planar domain with an interval, so it is pushed
vertically onto its upper face, which lies in the boundary.  Hence every loop of a handlebody of a
Heegaard splitting is homotopic to one in the surface.

## Main results

* `ComparisonTheorems.Walker.surjective_map_inter_left`,
  `ComparisonTheorems.Walker.surjective_map_inter_right`
-/

open Set Function Topology

namespace ComparisonTheorems.Walker

open Manifold3

variable {M : Type} [TopologicalSpace M] {g : ℕ} {H₁ H₂ : Set M}

/-- The points of the upper face of the standard handlebody lie in its boundary. -/
theorem top_mem_frontier_handlebody {z : ℂ} (hz : z ∈ discWithHoles g) :
    ((z, 1) : ℂ × ℝ) ∈ frontier (handlebody g) := by
  refine ⟨subset_closure ⟨hz, zero_le_one, le_rfl⟩, fun h => ?_⟩
  rw [handlebody, interior_prod_eq, interior_Icc] at h
  exact lt_irrefl _ h.2.2

/-- The boundary of a handlebody, when it is connected, fills the loops of the handlebody. -/
theorem surjective_map_of_homeomorph_handlebody {S H : Set M} (hSH : S ⊆ H) [PathConnectedSpace S]
    (e : H ≃ₜ handlebody g)
    (he : ∀ x : H, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)) (x : S) :
    Surjective (FundamentalGroup.map
      (⟨inclusion hSH, continuous_inclusion hSH⟩ : C(↥S, ↥H)) x) := by
  -- the vertical push
  have hmem : ∀ (t : unitInterval) (y : H),
      (((e y : ℂ × ℝ).1, 1 - t + t * (e y : ℂ × ℝ).2) : ℂ × ℝ) ∈ handlebody g := fun t y => by
    obtain ⟨h1, h2, h3⟩ := (e y).2
    exact ⟨h1, by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  let P : C(unitInterval × H, H) :=
    ⟨fun p => e.symm ⟨_, hmem p.1 p.2⟩, e.symm.continuous.comp (by fun_prop)⟩
  let r : C(H, S) :=
    ⟨fun y => ⟨P (0, y), (he _).2 (by simpa [P] using top_mem_frontier_handlebody (e y).2.1)⟩,
      by fun_prop⟩
  exact FusionFieldTheory.surjective_map_of_homotopy _ r
    ⟨P, fun y => rfl, fun y => by simp [P]⟩ x

variable [T2Space M]

/-- The Heegaard surface is path-connected. -/
theorem pathConnectedSpace_inter (hs : IsHeegaardSplitting g H₁ H₂) :
    PathConnectedSpace ↥(H₁ ∩ H₂) := by
  obtain ⟨f⟩ := hs.nonempty_homeomorph_inter_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  exact f.symm.surjective.pathConnectedSpace f.symm.continuous

/-- The Heegaard surface fills the loops of the first handlebody. -/
theorem surjective_map_inter_left (hs : IsHeegaardSplitting g H₁ H₂) (x : ↥(H₁ ∩ H₂)) :
    Surjective (FundamentalGroup.map (⟨inclusion inter_subset_left,
      continuous_inclusion inter_subset_left⟩ : C(↥(H₁ ∩ H₂), ↥H₁)) x) := by
  obtain ⟨e, he⟩ := hs.exists_homeomorph_fst
  have := pathConnectedSpace_inter hs
  exact surjective_map_of_homeomorph_handlebody _ e
    (fun y => (and_iff_right y.2).trans (he y)) x

/-- The Heegaard surface fills the loops of the second handlebody. -/
theorem surjective_map_inter_right (hs : IsHeegaardSplitting g H₁ H₂) (x : ↥(H₁ ∩ H₂)) :
    Surjective (FundamentalGroup.map (⟨inclusion inter_subset_right,
      continuous_inclusion inter_subset_right⟩ : C(↥(H₁ ∩ H₂), ↥H₂)) x) := by
  obtain ⟨e, he⟩ := hs.exists_homeomorph_snd
  have := pathConnectedSpace_inter hs
  exact surjective_map_of_homeomorph_handlebody _ e
    (fun y => (and_iff_left y.2).trans (he y)) x

end ComparisonTheorems.Walker
