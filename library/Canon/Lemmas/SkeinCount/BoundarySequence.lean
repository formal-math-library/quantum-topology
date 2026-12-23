/-
The boundary of relative classes and the classes of the manifold.
-/
import Canon.Lemmas.FurtherNotions.SkeinCountTests.TimeSlices

/-!
# The exact sequence of a family of branes

## Main results

* `SkeinsOnBranes.BraneFamily.boundaryClass_eq_zero_iff`: the relative classes without boundary are
  those which come from classes of the manifold.
-/

open Set AlgebraicTopology CategoryTheory FurtherNotions.SkeinCountTests
open scoped Manifold ContDiff

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : P → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M)

/-- Sending all places to one is homotopic to the identity, with no part held fixed. -/
private theorem map_timeSlice_comp_fst (s : P) (n : ℕ) :
    relativeHomology.map ℤ ((timeSlice X s).comp ContinuousMap.fst : C(X × P, X × P))
      (subset_univ ∅) (subset_univ (∅ : Set (X × P))) (mapsTo_univ _ _) (mapsTo_empty _ _) n =
        𝟙 _ :=
  (relativeHomology.map_eq_of_homotopy ℤ (mapsTo_empty _ _) (mapsTo_empty _ _)
    (g := ContinuousMap.id _)
    ⟨fun p => (p.1.1, (1 - (p.2 : ℝ)) • s + (p.2 : ℝ) • p.1.2), by fun_prop⟩
    (fun x => by simp [timeSlice]) (fun x => by simp) (fun x hx => hx.elim) n).trans
    (relativeHomology.map_id ℤ _ _ _ n)

/-- **The exact sequence of the pairs `(X, L_s)`.**  The relative classes with boundary zero are
those which come from classes of `X`, at each `s`. -/
theorem boundaryClass_eq_zero_iff (s : P) {z : B.RelativeClass} :
    B.boundaryClass z = 0 ↔ z ∈ (B.absoluteClass s).range := by
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ _ 1 z).1 hz
    let w' := (relativeHomology.fromAbsolute ℤ (univ : Set (X × P)) ∅ (subset_univ _) 2).hom w
    refine ⟨(relativeHomology.map ℤ (ContinuousMap.fst : C(X × P, X)) (subset_univ ∅)
      (subset_univ ∅) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom w', ?_⟩
    let q := relativeHomology.map ℤ (ContinuousMap.id (X × P)) (subset_univ ∅)
      (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_empty _ _) 2
    have hq : relativeHomology.fromAbsolute ℤ (univ : Set (X × P)) ∅ (subset_univ _) 2 ≫ q =
        relativeHomology.fromAbsolute ℤ (univ : Set (X × P)) (track B.map) (subset_univ _) 2 := by
      rw [relativeHomology.fromAbsolute_naturality, restrictPair_id, singularChainMap_id,
        HomologicalComplex.homologyMap_id, Category.id_comp]
    have key : relativeHomology.map ℤ (ContinuousMap.fst : C(X × P, X)) (subset_univ ∅)
          (subset_univ ∅) (mapsTo_univ _ _) (mapsTo_empty _ _) 2 ≫
        relativeHomology.map ℤ (timeSlice X s) (subset_univ ∅) (subset_univ (track B.map))
          (mapsTo_univ _ _) (mapsTo_empty _ _) 2 = q := by
      have h := relativeHomology.map_comp ℤ ((timeSlice X s).comp ContinuousMap.fst :
        C(X × P, X × P)) (ContinuousMap.id _) (subset_univ ∅) (subset_univ ∅)
        (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_empty _ _) (mapsTo_univ _ _)
        (mapsTo_empty _ _) 2
      rw [map_timeSlice_comp_fst, Category.id_comp] at h
      rw [← relativeHomology.map_comp]
      exact h
    exact (congrArg (fun f => f.hom w') key).trans (congrArg (fun f => f.hom w) hq)
  · rintro ⟨c, rfl⟩
    have h := congrArg (fun f => f.hom c) (relativeHomology.boundary_naturality ℤ (timeSlice X s)
      (subset_univ ∅) (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_empty _ _) 1)
    refine h.symm.trans ?_
    have h0 : (relativeHomology.boundary ℤ (univ : Set X) ∅ (subset_univ ∅) 1).hom c = 0 := by
      obtain ⟨x, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
        (subset_univ (∅ : Set X)) 2).2 c
      exact congrArg (fun f : (singularChainComplexB ℤ (univ : Set X)).homology 2 ⟶
        (singularChainComplexB ℤ (∅ : Set X)).homology 1 => f.hom x)
        (relativeHomology.fromAbsolute_comp_boundary ℤ (univ : Set X) ∅ (subset_univ _) 1)
    exact (congrArg _ h0).trans (LinearMap.map_zero _)

end SkeinsOnBranes.BraneFamily
