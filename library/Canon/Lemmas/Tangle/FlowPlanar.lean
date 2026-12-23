import Canon.Lemmas.CombinatorialMap.Surgery
import Canon.Lemmas.Tangle.CrossingTurn
import Canon.Lemmas.Tangle.EndTurn
import Canon.Lemmas.Tangle.Flow

/-!
# Planar tangle codes and face potentials

A tangle code `D : TangleB.RawPD a b` is planar (`TangleB.RawPD.IsPlanar`) when the diagram drawn on
the sphere, with the outside of the strip contracted to a vertex, satisfies Euler's formula.  This
file states planarity in the two forms in which it is used to prove that a construction of codes
preserves planarity:

* `TangleB.RawPD.numPieces_eq_numOrbits`, `TangleB.RawPD.isPlanar_iff_euler`
  (`Canon/Lemmas/Tangle/Pieces.lean`): the count of connected pieces in the definition is the
  number of orbits of the darts under the arcs and the turns, so planarity is Euler's formula
  for the numbers of orbits;
* `TangleB.RawPD.isPlanar_iff_hasPotentials`: a code is planar exactly when every rational
  one-cycle of the map of its darts (turn about the vertices, arcs) is the coboundary of a
  function on faces (`CombinatorialMapB.HasPotentials`);
* `TangleB.RawPD.isPlanar_iff_forall_isFacePotential`: the same for integer flows
  (`TangleB.RawPD.IsFlow`, `TangleB.RawPD.IsFacePotential`).
-/

open Equiv CombinatorialMapB

namespace TangleB

namespace RawPD

variable {a b : ℕ} (D : RawPD a b)

/-- A flow is orthogonal to the rational functions that are constant around the vertices. -/
theorem IsFlow.sum_mul_eq_zero {D : RawPD a b} {z : D.Dart → ℤ} (hz : D.IsFlow z) (u : D.Dart → ℚ)
    (hu : ∀ d, u (D.rotPerm d) = u d) : ∑ d, u d * (z d : ℚ) = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∑ c : D.Crossing, ∑ i : ZMod 4, u (Sum.inl (c, i)) * (z (Sum.inl (c, i)) : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h2 : ∑ i : ZMod 4, u (Sum.inl (c, i)) * (z (Sum.inl (c, i)) : ℚ) =
        u (Sum.inl (c, 0)) * ∑ i : ZMod 4, (z (Sum.inl (c, i)) : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Perm.SameCycle.apply_eq_of_invariant hu (D.sameCycle_rotPerm_inl c i)]
    rw [h2, ← Int.cast_sum, hz.2 c, Int.cast_zero, mul_zero]
  have h3 : ∑ p : Fin a ⊕ Fin b, u (Sum.inr p) * (z (Sum.inr p) : ℚ) = 0 := by
    rcases isEmpty_or_nonempty (Fin a ⊕ Fin b) with he | ⟨⟨p₀⟩⟩
    · exact Finset.sum_eq_zero fun p _ => (he.false p).elim
    · have h4 : ∑ p : Fin a ⊕ Fin b, u (Sum.inr p) * (z (Sum.inr p) : ℚ) =
          u (Sum.inr p₀) * ∑ p : Fin a ⊕ Fin b, (z (Sum.inr p) : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by
          rw [Perm.SameCycle.apply_eq_of_invariant hu (D.sameCycle_rotPerm_inr p₀ p)]
      rw [h4, ← Int.cast_sum, hz.sum_inr, Int.cast_zero, mul_zero]
  rw [h1, h3, add_zero]

/-- On a planar tangle code every rational one-cycle is the coboundary of a function on
faces. -/
theorem IsPlanar.hasPotentials {D : RawPD a b} (hD : D.IsPlanar) :
    HasPotentials D.rotPerm D.edgePerm :=
  hasPotentials_of_euler _ _ D.edge_edge D.edge_ne hD.euler

/-- A tangle code on which every integer flow has a rational face potential is planar. -/
theorem isPlanar_of_forall_isFacePotential
    (h : ∀ z : D.Dart → ℤ, D.IsFlow z → ∃ g : D.Dart → ℚ, D.IsFacePotential z g) :
    D.IsPlanar := by
  rw [isPlanar_iff_euler]
  refine euler_of_integer_cycles_coboundaries D.rotPerm D.edgePerm D.edge_edge D.edge_ne
    fun z hz hcyc => ?_
  have hflow : D.IsFlow z := by
    refine ⟨hz, fun c => ?_⟩
    have h3 := hcyc (Sum.elim (fun x => if x.1 = c then 1 else 0) fun _ => 0) (by
      rintro (x | p)
      · rw [rotPerm_apply_inl]
        rfl
      · rfl)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h3
    simpa using h3
  exact h z hflow

/-- A tangle code whose map of darts has face potentials is planar. -/
theorem isPlanar_of_hasPotentials (h : HasPotentials D.rotPerm D.edgePerm) : D.IsPlanar := by
  refine D.isPlanar_of_forall_isFacePotential fun z hz => ?_
  obtain ⟨g, hg1, hg2⟩ := h (fun d => (z d : ℚ))
    (fun d => by
      show ((z (D.edge d) : ℤ) : ℚ) = -(z d : ℚ)
      rw [hz.1 d, Int.cast_neg])
    (fun u hu => hz.sum_mul_eq_zero u hu)
  exact ⟨g, hg1, hg2⟩

/-- A tangle code is planar exactly when every rational one-cycle of its map of darts is the
coboundary of a function on faces. -/
theorem isPlanar_iff_hasPotentials : D.IsPlanar ↔ HasPotentials D.rotPerm D.edgePerm :=
  ⟨fun h => h.hasPotentials, D.isPlanar_of_hasPotentials⟩

/-- On a planar tangle code every integer flow has a rational face potential. -/
theorem IsPlanar.exists_isFacePotential {D : RawPD a b} (hD : D.IsPlanar) {z : D.Dart → ℤ}
    (hz : D.IsFlow z) : ∃ g : D.Dart → ℚ, D.IsFacePotential z g := by
  obtain ⟨g, hg1, hg2⟩ := hD.hasPotentials (fun d => (z d : ℚ))
    (fun d => by
      show ((z (D.edge d) : ℤ) : ℚ) = -(z d : ℚ)
      rw [hz.1 d, Int.cast_neg])
    (fun u hu => hz.sum_mul_eq_zero u hu)
  exact ⟨g, hg1, hg2⟩

/-- A tangle code is planar exactly when every integer flow on it has a rational face
potential. -/
theorem isPlanar_iff_forall_isFacePotential :
    D.IsPlanar ↔ ∀ z : D.Dart → ℤ, D.IsFlow z → ∃ g : D.Dart → ℚ, D.IsFacePotential z g :=
  ⟨fun h _ hz => h.exists_isFacePotential hz, D.isPlanar_of_forall_isFacePotential⟩

end RawPD

end TangleB
