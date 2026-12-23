/-
Segments between the orbit points of a quasiconvex subgroup stay near the orbit.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Core
import Canon.Lemmas.GroupTheory.QuasiconvexWalks

/-!
# Segments of quasiconvex subgroups

For a quasiconvex subgroup the segments between orbit points stay near the orbit.

## Main results

* `LowDimensionalTopology.exists_segment_near_orbit`
-/

open Metric.FourPoint Set

namespace LowDimensionalTopology

variable {G X : Type*} [Group G] [PseudoMetricSpace X] {φ : G →* (X ≃ᵢ X)} {o : X} {δ : ℝ}

/-- Segments between orbit points of a quasiconvex subgroup stay near its orbit. -/
theorem exists_segment_near_orbit
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D₀ : ℝ} (hD₀ : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) {H : Subgroup G}
    (hq : H.IsQuasiconvex S) :
    ∃ R : ℝ, ∀ a ∈ H, ∀ b ∈ H, ∀ f : ℝ → X, f 0 = φ a o →
      f (dist (φ a o) (φ b o)) = φ b o →
      (∀ s ∈ Icc 0 (dist (φ a o) (φ b o)), ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)),
        dist (f s) (f t) = |s - t|) →
      ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)), ∃ h ∈ H, dist (f t) (φ h o) ≤ R := by
  obtain ⟨L, C, hL, hup, hlow⟩ := Group.exists_dist_comparison φ hseg hD₀ hfin hS hgen
  have hconn := SimpleGraph.connected_mulCayley hgen
  obtain ⟨R, hR⟩ := exists_shadow_segment hδ hδ0 hseg hconn hL hup hlow
  obtain ⟨k, hk⟩ := hq.exists_dist_le hgen
  refine ⟨R + (L * k + C), fun a ha b hb f hf0 hf1 hf t ht => ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
  obtain ⟨v, hv, hvd⟩ := (hR a b p (by omega) f hf0 hf1 hf).1 t ht
  obtain ⟨c, hc, hcd⟩ := hk a ha b hb p hp v hv
  refine ⟨c, hc, (dist_triangle _ (φ v o) _).trans (add_le_add hvd ?_)⟩
  refine (hup v c).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hL) le_rfl)
  exact_mod_cast hcd

end LowDimensionalTopology
