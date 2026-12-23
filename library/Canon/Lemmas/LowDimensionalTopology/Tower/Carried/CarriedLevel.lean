/-
States of levels with places that move in one subgroup.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LiftClasses
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Transition

/-!
# Carried levels

Give each zero of a level in general position a place in a group, so that nearby zeros of one
tetrahedron differ in a subgroup and mates across a face differ by the translation of the face.
Then each lifted class of the state moves in one coset of the subgroup, so the state is carried.

* `LowDimensionalTopology.Tower.isCarried_traceState`.
-/

open Filter Set Topology TetrahedralGluing NormalSurfaces NormalSurfaces.Haken
open LowDimensionalTopology.Tower.Carried (IsCarried liftSetoid liftSetoid_le)

namespace LowDimensionalTopology.Tower

variable {τ G : Type} [Finite τ] [Group G] {g : TetrahedralGluing τ} {N : ℕ} {f : g.space → ℝ}

/-- **The state of a level whose places move in a subgroup is carried by it.** -/
theorem isCarried_traceState (hf : IsInGeneralPosition g f) (hN : IsFine g f N)
    {κ : τ × Fin 4 → G} (Λ : Subgroup G) (w : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G)
    (hloc : ∀ t z, readTetrahedron f t z = 0 → ∀ᶠ z' in 𝓝 z,
      readTetrahedron f t z' = 0 → (w ⟨t, z⟩)⁻¹ * w ⟨t, z'⟩ ∈ Λ)
    (hκ : ∀ (φ : τ × Fin 4) (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) φ.2 = 0 →
      readTetrahedron f φ.1 z = 0 →
      w ⟨φ.1, z⟩ = κ φ * w (gluedPoint g φ z)) :
    IsCarried (traceState hf hN).endPerm (traceState hf hN).sidePerm (traceState hf hN).sheetPerm
      (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
  have : Finite (traceState hf hN).Crossing := State.instFiniteCrossing _
  let v : (traceState hf hN).Crossing → G := fun φ => w (overCrossing hf hN φ).1
  -- the coset at a lifted crossing
  let c : (traceState hf hN).Crossing × G → G ⧸ Λ := fun q => QuotientGroup.mk (q.2 * v q.1)
  have hend : ∀ φ, (QuotientGroup.mk (v φ.endFlip) : G ⧸ Λ) = QuotientGroup.mk (v φ) := by
    intro φ
    have hsee : Sees hf hN φ (overCrossing hf hN φ.endFlip).1 :=
      (sees_endFlip_iff hf hN φ _).1 (sees_crossingPlace hf hN φ.endFlip)
    obtain ⟨z, hz⟩ : ∃ z, (overCrossing hf hN φ.endFlip).1 = ⟨φ.tetrahedron, z⟩ :=
      ⟨_, Sigma.ext hsee.1 HEq.rfl⟩
    rw [hz] at hsee
    show (QuotientGroup.mk (w _) : G ⧸ Λ) = _
    rw [hz]
    refine apply_eq_of_sees (A := fun z => (QuotientGroup.mk (w ⟨φ.tetrahedron, z⟩) : G ⧸ Λ))
      (fun z hz => (hloc φ.tetrahedron z hz.2).mono fun z' h h' =>
        (QuotientGroup.eq.2 (h h'.2)).symm) hsee (sees_crossingPlace hf hN φ)
  have hsheet : ∀ φ, v φ = κ (φ.tetrahedron, φ.face) * v φ.sheetFlip := fun φ => by
    show _ = _ * w (overCrossing hf hN φ.sheetFlip).1
    rw [overCrossing_sheetFlip]
    exact hκ (φ.tetrahedron, φ.face) _ (crossingPlace_face hf hN φ) (overCrossing hf hN φ).2
  have hle : liftSetoid (traceState hf hN).endPerm (traceState hf hN).sidePerm
      (traceState hf hN).sheetPerm (fun φ => κ (φ.tetrahedron, φ.face)) ≤ Setoid.ker c := by
    refine liftSetoid_le (fun q => ?_) (fun q => rfl) fun q => ?_
    · show q.2 • (QuotientGroup.mk (v q.1) : G ⧸ Λ) = q.2 • QuotientGroup.mk (v q.1.endFlip)
      rw [hend]
    · show (QuotientGroup.mk (q.2 * v q.1) : G ⧸ Λ) =
        QuotientGroup.mk (q.2 * κ (q.1.tetrahedron, q.1.face) * v q.1.sheetFlip)
      rw [mul_assoc, ← hsheet]
  intro p
  refine ⟨p.2 * v p.1, range fun φ => (v φ)⁻¹, finite_range _, fun q hq => ?_⟩
  exact ⟨(p.2 * v p.1)⁻¹ * (q.2 * v q.1), QuotientGroup.eq.1 (hle hq), (v q.1)⁻¹, ⟨q.1, rfl⟩,
    by group⟩

end LowDimensionalTopology.Tower
