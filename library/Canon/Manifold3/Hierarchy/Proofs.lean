/-
Haken: a hierarchy of a triangulated Haken manifold can be computed.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.TopManifold.EuclideanOrientationPair
import Canon.Manifold3.Hierarchy.Proofs.First
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete
import Canon.Manifold3.Hierarchy.Proofs.InputPieces
import Canon.Manifold3.Hierarchy.Proofs.PlanSearch
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest
import Canon.Manifold3.Hierarchy.Statements

/-!
# Hierarchies by algorithm

A search through all plans, with a test of the cuts, prints a hierarchy of every triangulated
Haken manifold and of every ball.

## Main results

* `Manifold3.exists_algorithm_hierarchy_proved`: hierarchies can be computed.
-/

open Set Metric Topology NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

namespace Manifold3

/-- **Haken**: a hierarchy of a triangulated Haken manifold or ball can be computed.

Route: this departs from the algorithms of Haken and of Jaco and Oertel: there is no complexity
of hierarchies and no bound on candidates by fundamental normal surfaces.  All lists of steps are
tried (`exists_algorithm_hierarchy_of_firstCut`) and each step is checked.  Incompressibility is
decided by a test of the rim in double covers instead of a search for compressing discs
(`witnessTest`, sound by `not_nullhomotopic_of_forall_isPassingRim`, exact by
`forall_isPassingRim_of_isPi1Injective`); it needs manifolds without involutions in fundamental
groups, which holds of the inputs by the sphere theorem (`isIrreducible_and_eq_one_of_mul_self`,
`eq_one_of_mul_self`), and cuts keep this and irreducibility (`eq_one_of_mul_self_band_compl`,
`isIrreducible_of_isCutAlong`).  Retriangulating a cut: `nonempty_homeomorph_cutList`, unique by
collars (`nonempty_homeomorph_of_isCutAlong`).  Moise's Hauptvermutung: cone points instead of
smoothing (`exists_piecewiseAffine_bijOn`), so that certificates are complete
(`exists_homeoTest_eq_true`).  That some list passes: the loop theorem
(`isPi1Injective_of_isWitness`, `exists_essentialDisc`) and normal surfaces give the first cut
(`exists_isLeastDeveloping_of_isPi1Haken` and `exists_injective_coordinates` in a closed
manifold, `exists_seamFree_coordinates` in the double when the boundary is injective,
`exists_reduced_not_rimPotential` and `exists_disc_of_pattern` when it compresses).  A manifold
with boundary has a map to the circle and so an incompressible surface
(`exists_circleMap_no_lift_edge`, `exists_componentCut`), Haken's finiteness ends the cuts
(`not_forall_isStageChain_univ`), and the surfaces are found smooth and realised flat in new
lists (`exists_flatRealisation`, `hasPlan_of_bounded`). -/
theorem exists_algorithm_hierarchy_proved :
    ∃ f : ℕ × List (List ℕ) →. List (ℕ × List (List ℕ)) ×
        List (List (List ℕ × ℕ × ℕ)) × List (List (List ℕ) × List (List ℕ) × List (List ℕ)),
      Partrec f ∧
        ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) ∨
            Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ∃ out, out ∈ f c ∧ IsHierarchyDescription c out := by
  refine exists_algorithm_hierarchy_of_firstCut
    (P := fun X _ => (Canon.IsOrientableManifold 3 X ∧ Manifold3.IsIrreducible X ∧
      ∀ (x : X) (g : FundamentalGroup X x), g * g = 1 → g = 1) ∧
        Nonempty (TopManifold.Orientation 3 X))
    exists_homeoTest_eq_true (fun {X Y} _ _ e h => ?_) (fun h => ⟨.ofOther h.1.1.1, h.2⟩)
    (fun d l hd h ht => ?_) (fun d l h => h.1) computable_witnessTest (fun c hc => ?_)
    (exists_firstCut isExactTest_witnessTest)
  · obtain ⟨⟨ho, hi, hg⟩, ⟨o⟩⟩ := h
    exact ⟨⟨ho.of_homeomorph e, hi.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
      e.symm.isClosedEmbedding.isClosed_range,
      fun y g hg2 => eq_one_of_mul_self_of_homeomorph e.symm hg y g hg2⟩,
      FiniteTypeFoundations.nonempty_orientation_of_injective (.ofOther (ho.of_homeomorph e).1)
        (.ofOther ho.1) o e.symm.continuous e.symm.injective⟩
  · obtain ⟨h₁, ⟨o⟩⟩ := h
    obtain ⟨hcl, hcP, hpts, S, Z, hS, hw, hZ, f, hf⟩ := stage_of_witnessTest d l hd h₁ ht
    exact ⟨hcl, ⟨hcP, FiniteTypeFoundations.nonempty_orientation_of_injective (.ofOther hcP.1.1)
      (.ofOther h₁.1.1) o (continuous_subtype_val.comp f.continuous)
      (Subtype.val_injective.comp f.injective)⟩, hpts, S, Z, hS, hw, hZ, f, hf⟩
  · refine ⟨⟨?_, isIrreducible_and_eq_one_of_mul_self hc⟩, ?_⟩
    · rcases hc with ⟨-, -, hM, ⟨o⟩, -⟩ | ⟨⟨b⟩⟩
      · exact isOrientableManifold_of_orientation hM o
      · exact isOrientableManifold_ball.of_homeomorph b.symm
    · rcases hc with ⟨-, -, -, ho, -⟩ | ⟨⟨b⟩⟩
      · exact ho
      · exact FiniteTypeFoundations.nonempty_orientation_of_injective
          (TopManifold.isTopologicalManifold_closedBall.of_homeomorph b.symm)
          TopManifold.isTopologicalManifold_euclideanSpace
          (TopManifold.exists_opposite_euclidean_orientations 3).choose
          (continuous_subtype_val.comp b.continuous) (Subtype.val_injective.comp b.injective)

end Manifold3
