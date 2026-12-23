/-
Diagrams with a further closed surface.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion

/-!
# Closed surfaces in diagrams

A closed surface in the open unit ball, off the balls and the surface of a diagram, may be added to
the diagram.

## Main results

* `StatementNotions.exists_addClosed`: the diagram with the further surface.
-/

open scoped Manifold ContDiff
open Lasagna Metric Set

noncomputable section

namespace StatementNotions

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **A further closed surface** of a diagram. -/
theorem exists_addClosed {ι : Type} [Finite ι] {L : ι → SphereLink} {K : SphereLink}
    (D : Diagram L K) (Z : Surface (𝓡 4) E4) (hb : Z.boundary = ∅) (hZ : Z.carrier ⊆ ball 0 1)
    (hball : ∀ i, Disjoint Z.carrier (D.ball i).image)
    (hD : Disjoint D.surface.carrier Z.carrier) :
    ∃ D' : Diagram L K, D'.ball = D.ball ∧
      D'.surface.carrier = D.surface.carrier ∪ Z.carrier ∧
      D'.surface.boundary = D.surface.boundary ∧
      D'.surface.frames = D.surface.frames ∪ Z.frames ∧
      D'.surface.normal = D.surface.normal ∪ Z.normal := by
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := Surface.exists_union D.surface Z hD
  rw [hb, union_empty] at hSb
  have hcross : ∀ (φ : Ball (Manifold.Orientation.euclidean 4)) (M : SphereLink),
      D.surface.Crosses φ M → Disjoint Z.carrier (range φ.sphereMap) → S.Crosses φ M := by
    rintro φ M ⟨h1, h2, h3⟩ hφ
    refine ⟨by rw [hSc, union_inter_distrib_right, hφ.inter_eq, union_empty, h1], fun v hv => ?_,
      h3.trans (hSn ▸ subset_union_left)⟩
    obtain ⟨a, ha, hm⟩ := h2 v hv
    exact ⟨a, ha, hSf ▸ Or.inl hm⟩
  have hrange : ∀ i, range (D.ball i).sphereMap ⊆ (D.ball i).image := by
    rintro i _ ⟨p, rfl⟩
    exact mem_image_of_mem _ (sphere_subset_closedBall p.2)
  refine ⟨{
    ball := D.ball
    surface := S
    disjoint' := D.disjoint'
    inter_image' := fun i => by
      rw [hSc, union_inter_distrib_right, (hball i).inter_eq, union_empty, D.inter_image' i]
    crosses' := fun i => hcross _ _ (D.crosses' i) ((hball i).mono_right (hrange i))
    image_subset' := D.image_subset'
    carrier_subset' := hSc ▸ union_subset D.carrier_subset' (hZ.trans ball_subset_closedBall)
    crosses_standard' := hcross _ _ D.crosses_standard' (disjoint_left.2 ?_)
    boundary_eq' := hSb.trans D.boundary_eq' }, rfl, hSc, hSb, hSf, hSn⟩
  rintro _ hx ⟨p, rfl⟩
  have h := mem_ball_zero_iff.1 (hZ hx)
  exact h.ne (mem_sphere_zero_iff_norm.1 p.2)

end StatementNotions

end
