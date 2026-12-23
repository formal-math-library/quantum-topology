/-
Counting cosets near the frontier of an invariant convex set.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Count
import Mathlib.GroupTheory.Coset.Defs

/-!
# Cosets near a frontier

For a group acting properly and coboundedly on hyperbolic 3-space, the cosets of a subgroup `A`
whose orbit point is near the frontier of an `A`-invariant closed convex set are linear in number
in the area of the frontier modulo `A` and in the size of a spanning set modulo `A`.  The
multiplier depends on the group and on the distance alone, not on `A` or the set.

## Main results

* `LowDimensionalTopology.exists_ncard_translates_le`
* `LowDimensionalTopology.exists_card_le_of_cosets_near_frontier`
-/

open MeasureTheory Metric Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped ENNReal

noncomputable section

namespace LowDimensionalTopology

/-- In a proper cobounded action the translates of the points of pairwise inequivalent cosets
have bounded multiplicity, with a bound depending on the radius alone. -/
theorem exists_ncard_translates_le {G X : Type*} [Group G] [PseudoMetricSpace X]
    (φ : G →* (X ≃ᵢ X)) (o : X) {D₀ : ℝ} (hD₀ : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) (R : ℝ) :
    ∃ M : ℕ, ∀ (A : Subgroup G) (T : Finset G), Set.InjOn (fun g : G => (g : G ⧸ A)) T → ∀ p : X,
      {ia : G × A | ia.1 ∈ T ∧ dist p (φ ia.2 (φ ia.1⁻¹ o)) ≤ R}.Finite ∧
      {ia : G × A | ia.1 ∈ T ∧ dist p (φ ia.2 (φ ia.1⁻¹ o)) ≤ R}.ncard ≤ M := by
  refine ⟨{g : G | dist o (φ g o) ≤ D₀ + R}.ncard, fun A T hT p => ?_⟩
  obtain ⟨k, hk⟩ := hD₀ p
  set s := {ia : G × A | ia.1 ∈ T ∧ dist p (φ ia.2 (φ ia.1⁻¹ o)) ≤ R}
  set f : G × A → G := fun ia => k⁻¹ * ((ia.2 : G) * ia.1⁻¹) with hf
  have hmaps : MapsTo f s {g : G | dist o (φ g o) ≤ D₀ + R} := by
    rintro ⟨g, a⟩ ⟨-, hd⟩
    show dist o (φ (k⁻¹ * ((a : G) * g⁻¹)) o) ≤ D₀ + R
    rw [← (φ k).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul,
      IsometryEquiv.mul_apply]
    linarith [dist_triangle (φ k o) p (φ a (φ g⁻¹ o)), dist_comm p (φ k o)]
  have hinj : InjOn f s := by
    rintro ⟨g, a⟩ ⟨hg, -⟩ ⟨g', a'⟩ ⟨hg', -⟩ h
    simp only [hf, mul_right_inj] at h
    have hgg : (g : G ⧸ A) = g' := QuotientGroup.eq.2 (by
      have e : g⁻¹ * g' = (a : G)⁻¹ * a' := by
        rw [show g⁻¹ = (a : G)⁻¹ * ((a : G) * g⁻¹) by group, h]
        group
      rw [e]
      exact mul_mem (inv_mem a.2) a'.2)
    obtain rfl := hT hg hg' hgg
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))
  exact ⟨Set.Finite.of_injOn hmaps hinj (hfin _),
    ncard_le_ncard_of_injOn f hmaps hinj (hfin _)⟩

/-- **Few cosets near the frontier.** -/
theorem exists_card_le_of_cosets_near_frontier {G : Type*} [Group G] [Countable G]
    (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace) {D₀ : ℝ}
    (hD₀ : ∀ x : UpperHalfSpace, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) (D : ℝ) :
    ∃ M : ℕ, ∀ (A : Subgroup G) (P T F : Set UpperHalfSpace),
      (∀ a ∈ P, ∀ b ∈ P, ∀ u, dist a u + dist u b = dist a b → u ∈ P) → IsClosed P →
      (∀ a ∈ A, φ a '' P = P) → (frontier P).Nonempty → T ⊆ P → IsPreconnected T →
      (∀ C : Set UpperHalfSpace, IsClosed C →
        (∀ a ∈ C, ∀ b ∈ C, ∀ u, dist a u + dist u b = dist a b → u ∈ C) → T ⊆ C →
          ∀ p ∈ P, ∃ q ∈ C, dist p q ≤ 1 / 6) →
      (∀ p ∈ frontier P, ∃ a ∈ A, φ a p ∈ F) →
      ∀ Z : Finset UpperHalfSpace, (∀ t ∈ T, ∃ a ∈ A, ∃ z ∈ Z, dist (φ a t) z ≤ 1) →
      ∀ I : Finset G, Set.InjOn (fun g : G => (g : G ⧸ A)) I →
        (∀ g ∈ I, infDist (φ g⁻¹ o) (frontier P) ≤ D) →
        (I.card : ℝ≥0∞) ≤
          M * (μH[2] (frontier P ∩ F) / ENNReal.ofReal (1 / 160000) + Z.card) := by
  obtain ⟨M, hM⟩ := exists_ncard_translates_le φ o hD₀ hfin (D + 1 + 2)
  refine ⟨M, fun A P T F hP hPc hPinv hne hTP hT hgen hF Z hZ I hI hnear => ?_⟩
  refine card_le_of_near_frontier (φ.comp A.subtype) hP hPc (fun a => hPinv a a.2) hTP hT hgen
    (fun p hp => ?_) Z (fun t ht => ?_) I (fun g => φ g⁻¹ o) (D := D + 1) (fun g hg => ?_)
    (fun p => (hM A I hI p).1) fun p => (hM A I hI p).2
  · obtain ⟨a, ha, hap⟩ := hF p hp
    exact ⟨⟨a, ha⟩, hap⟩
  · obtain ⟨a, ha, z, hz, hd⟩ := hZ t ht
    exact ⟨⟨a, ha⟩, z, hz, hd⟩
  · obtain ⟨x, hx, hxd⟩ :=
      (infDist_lt_iff hne).1 (lt_of_le_of_lt (hnear g hg) (lt_add_one D))
    exact ⟨x, hx, hxd.le⟩

end LowDimensionalTopology
