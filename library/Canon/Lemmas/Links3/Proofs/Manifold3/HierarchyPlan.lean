import Canon.Manifold3.Hierarchy.Proofs

/-!
# Certified plans of hierarchies

The algorithm that computes hierarchies searches through plans: a plan lists the successive
triangulations and the normal coordinates of the surfaces, with certificates for each step, and a
test checks it.  The plans that pass are official descriptions of hierarchies, and every Haken
manifold has one.

## Main results

* `Published3.Links.HierarchyPlan.isHierarchyDescription_of_planTest`: plans that pass.
* `Published3.Links.HierarchyPlan.exists_planTest`: there are enough of them.
-/

open Metric Manifold3 NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open NormalSurfaces.Retriangulate

namespace Published3.Links.HierarchyPlan

/-- What the test relies on: the space is an oriented irreducible manifold, and its fundamental
groups have no involutions. -/
private def IsAdmitted (X : Type) [TopologicalSpace X] : Prop :=
  (Canon.IsOrientableManifold 3 X ∧ Manifold3.IsIrreducible X ∧
    ∀ (x : X) (g : FundamentalGroup X x), g * g = 1 → g = 1) ∧
      Nonempty (TopManifold.Orientation 3 X)

private theorem IsAdmitted.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : IsAdmitted X) : IsAdmitted Y := by
  obtain ⟨⟨ho, hi, hg⟩, ⟨o⟩⟩ := h
  exact ⟨⟨ho.of_homeomorph e, hi.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
    e.symm.isClosedEmbedding.isClosed_range,
    fun y g hg2 => eq_one_of_mul_self_of_homeomorph e.symm hg y g hg2⟩,
    FiniteTypeFoundations.nonempty_orientation_of_injective (.ofOther (ho.of_homeomorph e).1)
      (.ofOther ho.1) o e.symm.continuous e.symm.injective⟩

private theorem IsAdmitted.isTopologicalManifold {X : Type} [TopologicalSpace X]
    (h : IsAdmitted X) :
    TopManifold.IsTopologicalManifold 3 X ∧ Nonempty (TopManifold.Orientation 3 X) :=
  ⟨.ofOther h.1.1.1, h.2⟩

/-- Haken manifolds and balls are admitted. -/
private theorem isAdmitted {X : Type} [TopologicalSpace X] (h : IsTopologicalHaken X ∨
    Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) : IsAdmitted X := by
  refine ⟨⟨?_, isIrreducible_and_eq_one_of_mul_self h⟩, ?_⟩
  · rcases h with ⟨-, -, hM, ⟨o⟩, -⟩ | ⟨⟨b⟩⟩
    · exact isOrientableManifold_of_orientation hM o
    · exact isOrientableManifold_ball.of_homeomorph b.symm
  · rcases h with ⟨-, -, -, ho, -⟩ | ⟨⟨b⟩⟩
    · exact ho
    · exact FiniteTypeFoundations.nonempty_orientation_of_injective
        (TopManifold.isTopologicalManifold_closedBall.of_homeomorph b.symm)
        TopManifold.isTopologicalManifold_euclideanSpace
        (TopManifold.exists_opposite_euclidean_orientations 3).choose
        (continuous_subtype_val.comp b.continuous) (Subtype.val_injective.comp b.injective)

/-- A step that passes cuts an admitted manifold along a recorded surface. -/
private theorem IsAdmitted.stage (d : ℕ × List (List ℕ)) (l : List ℕ) (hd : IsTetrahedronList d)
    (h : IsAdmitted (tetrahedraSpace d)) (ht : witnessTest d l = true) :
    IsTetrahedronList (cutList d l) ∧ IsAdmitted (tetrahedraSpace (cutList d l)) ∧
      ((cutPoints d l).length = (cutList d l).1 + 1 ∧
        ∀ a ∈ cutPoints d l, a.length = d.1 + 1 ∧ 0 < a.sum) ∧
      ∃ S Z : Set (tetrahedraSpace d), IsTopologicalHaken.IsWitness S ∧
        IsRecordedIn d (recordList d l) S ∧ IsCutAlong S Z ∧
          ∃ f : tetrahedraSpace (cutList d l) ≃ₜ Z, ∀ x,
            ((f x : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) =
              pointMap d.1 (cutPoints d l) (cutList d l).1 x := by
  obtain ⟨h₁, ⟨o⟩⟩ := h
  obtain ⟨hcl, hcP, hpts, S, Z, hS, hw, hZ, f, hf⟩ := stage_of_witnessTest d l hd h₁ ht
  exact ⟨hcl, ⟨hcP, FiniteTypeFoundations.nonempty_orientation_of_injective (.ofOther hcP.1.1)
    (.ofOther h₁.1.1) o (continuous_subtype_val.comp f.continuous)
    (Subtype.val_injective.comp f.injective)⟩, hpts, S, Z, hS, hw, hZ, f, hf⟩

/-- **A plan that passes describes a hierarchy** of the Haken manifold, or ball, that the list `d`
of tetrahedra triangulates: the plan names the successive triangulations, the normal coordinates
of the surfaces and the inclusions. -/
theorem isHierarchyDescription_of_planTest {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (h : IsTopologicalHaken (tetrahedraSpace d) ∨
      Nonempty (tetrahedraSpace d ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {s : List PlanStep} {es : List HomeoCert} (hs : planTest witnessTest cutList d s es = true) :
    IsHierarchyDescription d
      (d :: s.map fun a => a.2.1, planRecords d s, planMaps cutPoints d s) :=
  NormalSurfaces.Haken.isHierarchyDescription_of_planTest (P := IsAdmitted)
    IsAdmitted.of_homeomorph IsAdmitted.isTopologicalManifold IsAdmitted.stage s es d hd
    (isAdmitted h) hs

/-- **There are enough plans**: every triangulated Haken manifold and every ball has one that
passes, for its list `quadList c` of tetrahedra. -/
theorem exists_planTest {c : ℕ × List (List ℕ)} (h : IsTopologicalHaken (tetrahedraSpace c) ∨
    Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ s es, planTest witnessTest cutList (quadList c) s es = true := by
  have hP := isAdmitted h
  obtain ⟨e⟩ := nonempty_homeomorph_quadList hP.isTopologicalManifold.1
  rcases h with h | ⟨⟨b⟩⟩
  · obtain ⟨l, hl, hplan⟩ := exists_firstCut isExactTest_witnessTest c h
    obtain ⟨hcl, hcP, -⟩ :=
      (hP.of_homeomorph e.symm).stage _ l isTetrahedronList_quadList hl
    obtain ⟨d, cert, s, es, hd, hh, hp⟩ := exists_planTest_of_hasPlan (P := IsAdmitted)
      exists_homeoTest_eq_true IsAdmitted.of_homeomorph IsAdmitted.isTopologicalManifold
      IsAdmitted.stage (fun d l h => h.1) hplan _ hcl hcP (Homeomorph.refl _)
    refine ⟨(l, d, cert) :: s, es, ?_⟩
    rw [planTest_cons, Bool.and_eq_true, stepCheck, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hl, hd⟩, hh⟩, hp⟩
  · obtain ⟨es, hes⟩ := exists_endTest exists_homeoTest_eq_true isTetrahedronList_quadList
      ((e.trans b).trans (Homeomorph.uniqueProd (Fin 1) _).symm)
    exact ⟨[], es, (planTest_nil _ _).trans hes⟩

end Published3.Links.HierarchyPlan
