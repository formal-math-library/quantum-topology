import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.PointClass

/-!
# The class of a path modulo its ends

In a path connected space two points of a subset `B` are the ends of a path.  Its class in the
relative homology of degree one modulo `B` has the difference of the two points as its boundary.

## Main results

* `Published3.SingularHomology.exists_boundary_eq`: such a class exists.
-/

open AlgebraicTopology

namespace Published3.SingularHomology

variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]

/-- Two points `x` and `y` of a subset `B` of a path connected space `X`: there is a class of
`H_1(X, B)` whose boundary is the class of `y` minus the class of `x`. -/
theorem exists_boundary_eq [PathConnectedSpace X] (B : Set X) (x y : B) :
    ∃ v : relativeHomology R Set.univ B (Set.subset_univ B) 1,
      (relativeHomology.boundary R Set.univ B (Set.subset_univ B) 0).hom v =
        pointClass R y - pointClass R x := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (x : X) y
  let σ : C(stdSimplex ℝ (Fin 2), X) :=
    (γ : C(unitInterval, X)).comp ⟨stdSimplexHomeomorphUnitInterval, by fun_prop⟩
  have h0 : σ (stdSimplex.vertex 0) = x :=
    (congrArg γ stdSimplexHomeomorphUnitInterval_zero).trans γ.source
  have h1 : σ (stdSimplex.vertex 1) = y :=
    (congrArg γ stdSimplexHomeomorphUnitInterval_one).trans γ.target
  refine ⟨relativeHomology.ofSimplex R _ _ (Set.subset_univ _) 1 σ,
    (relativeHomology.boundary_ofSimplex_one R _ _ (Set.subset_univ _) σ (fun _ => Set.mem_univ _)
      (h0 ▸ x.2) (h1 ▸ y.2)).trans ?_⟩
  have e0 : (⟨σ (stdSimplex.vertex 0), h0 ▸ x.2⟩ : B) = x := Subtype.ext h0
  have e1 : (⟨σ (stdSimplex.vertex 1), h1 ▸ y.2⟩ : B) = y := Subtype.ext h1
  rw [e0, e1]
  rfl

end Published3.SingularHomology
