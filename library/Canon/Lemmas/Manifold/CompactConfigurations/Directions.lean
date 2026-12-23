/-
The directions of coinciding points at a stratum.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Scales

/-!
# The directions of coinciding points

At a point of a stratum any points that coincide lie in a smallest set of the family.  Its screen is
not constant on them: it shows the directions in which they come together.

## Main results

* `Manifold.IsStratumPoint.exists_smallest`: the smallest set.
* `Manifold.IsStratumPoint.exists_screen_ne`: its screen is not constant on the points.
-/

open Jacobi.PointClusters

namespace Manifold.IsStratumPoint

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M} {u : ↥𝒮 → Fin m → E3}
  (h : IsStratumPoint 𝒮 x u) {A : Finset (Fin m)}

include h

/-- Coinciding points lie in a smallest set of the family. -/
theorem exists_smallest (hA : 2 ≤ A.card) (hx : ∀ i ∈ A, ∀ j ∈ A, x i = x j) :
    ∃ T : ↥𝒮, A ⊆ T.1 ∧ ∀ R ∈ 𝒮, A ⊆ R → T.1 ⊆ R := by
  obtain ⟨k, hk⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i, hi, hik, hmin⟩ := exists_forall_pair_subset h.nested hA hk
  obtain ⟨S, hS, hiS, hkS⟩ := ((h.eq_iff i k).1 (hx i hi k hk)).resolve_left hik
  have hne : (𝒮.filter fun R => A ⊆ R).Nonempty := ⟨S, Finset.mem_filter.2 ⟨hS, hmin S hS
    (Finset.insert_subset hiS (Finset.singleton_subset_iff.2 hkS))⟩⟩
  obtain ⟨T, hT, hTmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter] at hT
  refine ⟨⟨T, hT.1⟩, hT.2, fun R hR hAR => ?_⟩
  rcases h.nested T hT.1 R hR with h1 | h1 | h1
  · exact h1
  · exact (Finset.eq_of_subset_of_card_le h1 (hTmin R (Finset.mem_filter.2 ⟨hR, hAR⟩))).ge
  · exact absurd (hAR hk) (Finset.disjoint_left.1 h1 (hT.2 hk))

variable {T : ↥𝒮} (hT : A ⊆ T.1) (hmin : ∀ R ∈ 𝒮, A ⊆ R → T.1 ⊆ R)

include hT hmin

/-- The screen of the smallest set is not constant on the points. -/
theorem exists_screen_ne (hA : 2 ≤ A.card) {k : Fin m} (hk : k ∈ A) : ∃ i ∈ A, u T i ≠ u T k := by
  obtain ⟨i, hi, hik, hm⟩ := exists_forall_pair_subset h.nested hA hk
  refine ⟨i, hi, fun e => ?_⟩
  obtain ⟨R, hR, hRT, hiR, hkR⟩ := (h.separates T i (hT hi) k (hT hk) e).resolve_left hik
  exact hRT.2 (hmin R hR (hm R hR
    (Finset.insert_subset hiR (Finset.singleton_subset_iff.2 hkR))))

end Manifold.IsStratumPoint
