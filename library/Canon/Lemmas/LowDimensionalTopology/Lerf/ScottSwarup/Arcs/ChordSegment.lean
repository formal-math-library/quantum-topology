/-
A chord of deep directions in hyperbolic space.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.PlaneCircle
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Complex

/-!
# Segments of uncrossed chords

For a chord of deep directions which no translate separates, there are elements carrying its
ends to a fixed depth whose orbit points in hyperbolic space have their segment near the orbit.

## Main results

* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_chord_segment_bound`: the uniform bound.
-/

open Set Hyperbolic
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Lerf.PlaneVec.Lift

/-- **An uncrossed chord stays near the orbit.**  With constants of the group alone, the ends of
an uncrossed chord have labels of bounded depth with the segment of their orbit points near the
orbit. -/
theorem exists_chord_segment_bound {G : Type} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (L : Lift G) (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace)
    (htor : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) {ε : ℝ} (hε : 0 < ε)
    (hmove : ∀ g : G, g ≠ 1 → ∀ x, ε ≤ dist x (φ g x))
    (hhyp : ∀ g : G, g ≠ 1 → 2 < |(L.mat g).1.trace|) (hne : ∃ g : G, g ≠ 1) :
    ∃ e₀ D : ℝ, 0 < e₀ ∧ ∀ v w, L.IsDeep v → L.IsDeep w → det₂ v w ≠ 0 →
      (∀ g, ¬ Separates v w (act (L.mat g) v) (act (L.mat g) w)) →
      ∃ a b : G, L.Deep e₀ (act (L.mat a⁻¹) v) ∧ L.Deep e₀ (act (L.mat b⁻¹) w) ∧
        ∀ f : ℝ → UpperHalfSpace, f 0 = φ a o → f (dist (φ a o) (φ b o)) = φ b o →
          (∀ s ∈ Icc 0 (dist (φ a o) (φ b o)), ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)),
            dist (f s) (f t) = |s - t|) →
          ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)), ∃ c : G, dist (f t) (φ c o) ≤ D := by
  obtain ⟨F, S, e₀, he₀, h⟩ := L.exists_chordData htor hhyp hne
  obtain ⟨A, hA⟩ := (S.finite_toSet.image fun s => dist o (φ s o)).bddAbove
  obtain ⟨D, hD⟩ := Chords.exists_segment_bound φ o htor hε hmove A F
  refine ⟨e₀, D, he₀, fun v w hv hw hvw hsep => ?_⟩
  obtain ⟨V, i, hinf, K, ⟨c⟩, hmid, hF, Ψ, hΨ, hnext, x, y, hxy, hun, hx, hy⟩ :=
    h v w hv hw hvw hsep
  refine ⟨Ψ x, Ψ y, hx, hy, hD V K c hmid hF Ψ hΨ (fun z => ?_) x y hxy hun⟩
  have h1 := hA ⟨_, hnext z, rfl⟩
  simp only at h1
  rwa [map_mul, map_inv, IsometryEquiv.mul_apply, ← (φ (Ψ z)).dist_eq o,
    IsometryEquiv.apply_inv_self] at h1

end LowDimensionalTopology.Lerf.PlaneVec.Lift
