/-
Plans of cuts give plans that pass the test of the search.
-/
import Canon.Manifold3.Hierarchy.Proofs.Assembly
import Canon.Manifold3.Hierarchy.Proofs.Plan

/-!
# Plans pass the search

When every homeomorphism of listed manifolds has a certificate, a plan of what is left after a
first cut gives a list of steps that passes the test.  So the algorithm of hierarchies exists as
soon as every Haken manifold has a first cut with a plan.

## Main results

* `NormalSurfaces.Haken.exists_planTest_of_hasPlan`.
* `NormalSurfaces.Haken.exists_algorithm_hierarchy_of_firstCut`.
-/

open Set Metric Topology Manifold3 NormalSurface NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken

variable (hhomeo : ∀ {c d : ℕ × List (List ℕ)}, IsTetrahedronList c → IsTetrahedronList d →
    TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c) →
    (tetrahedraSpace c ≃ₜ tetrahedraSpace d) → ∃ cert, homeoTest c d cert = true)
include hhomeo

/-- A union of finitely many balls passes the end test. -/
theorem exists_endTest {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d) {n : ℕ}
    (e : tetrahedraSpace d ≃ₜ Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ es, endTest d es = true := by
  classical
  have hcert : ∀ l ∈ d.2, ∃ cert,
      homeoTest (componentList d l) (4, [[1, 2, 3, 4]]) cert = true := by
    intro l hl
    obtain ⟨⟨z, hz⟩, -⟩ := isConnected_componentList (ne_nil_and_le_of_isTetrahedronList hd) hl
    set x : tetrahedraSpace d := ⟨z, tetrahedraSpace_componentList_subset hl hz⟩
    have hcomp : (tetrahedraSpace (componentList d l) : Set (Fin (d.1 + 1) → ℝ)) =
        Subtype.val '' connectedComponent x := by
      rw [← connectedComponentIn_eq (ne_nil_and_le_of_isTetrahedronList hd) hl hz,
        connectedComponentIn_eq_image x.2]
    have himg : e '' connectedComponent x = {(e x).1} ×ˢ univ := by
      have h := e.image_connectedComponentIn (mem_univ x)
      rw [connectedComponentIn_univ, image_univ, e.surjective.range_eq, connectedComponentIn_univ]
        at h
      rw [h]
      have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      refine Subset.antisymm (fun p hp => ⟨?_, trivial⟩)
        ((isPreconnected_singleton.prod isPreconnected_univ).subset_connectedComponent
          ⟨rfl, trivial⟩)
      exact ((isPreconnected_connectedComponent.image _ continuous_fst.continuousOn).subsingleton
        (mem_image_of_mem _ hp) (mem_image_of_mem _ mem_connectedComponent))
    obtain ⟨b⟩ := Hierarchy.nonempty_homeomorph_one
    let f : tetrahedraSpace (componentList d l) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (((Homeomorph.setCongr hcomp).trans (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
        ((e.image _).trans (Homeomorph.setCongr himg))).trans
          ((Homeomorph.Set.prod _ _).trans ((Homeomorph.uniqueProd _ _).trans
            (Homeomorph.Set.univ _)))
    exact hhomeo (isTetrahedronList_componentList hd hl) Hierarchy.isTetrahedronList_one
      (TopManifold.isTopologicalManifold_closedBall.of_homeomorph f.symm) (f.trans b)
  choose cert hcert using hcert
  refine ⟨d.2.attach.map fun l => cert l.1 l.2, ?_⟩
  simp only [endTest, componentsList, List.all_eq_true, List.mem_map, List.any_eq_true]
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨_, ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, hcert l hl⟩

variable {test : ℕ × List (List ℕ) → List ℕ → Bool} {step : ℕ × List (List ℕ) → List ℕ → Prop}
  {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (hcongr : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y], (X ≃ₜ Y) → P X → P Y)
  (hPO : ∀ {X : Type} [TopologicalSpace X], P X →
    TopManifold.IsTopologicalManifold 3 X ∧ Nonempty (TopManifold.Orientation 3 X))
  (hsound : ∀ d l, IsTetrahedronList d → P (tetrahedraSpace d) → test d l = true →
    IsTetrahedronList (cutList d l) ∧ P (tetrahedraSpace (cutList d l)) ∧
      ((cutPoints d l).length = (cutList d l).1 + 1 ∧
        ∀ a ∈ cutPoints d l, a.length = d.1 + 1 ∧ 0 < a.sum) ∧
      ∃ S Z : Set (tetrahedraSpace d), IsTopologicalHaken.IsWitness S ∧
        IsRecordedIn d (recordList d l) S ∧ IsCutAlong S Z ∧
          ∃ f : tetrahedraSpace (cutList d l) ≃ₜ Z, ∀ x,
            ((f x : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) =
              pointMap d.1 (cutPoints d l) (cutList d l).1 x)
  (hpass : ∀ d l, step d l → test d l = true)
include hcongr hPO hsound hpass

/-- **A plan gives steps that pass**, after a first list with the space of the plan. -/
theorem exists_planTest_of_hasPlan {X : Type} [TopologicalSpace X]
    (h : Hierarchy.HasPlan step X) :
    ∀ d, IsTetrahedronList d → P (tetrahedraSpace d) →
      (tetrahedraSpace d ≃ₜ X) →
      ∃ d' cert s es, isTetraListTest d' = true ∧ homeoTest d d' cert = true ∧
        planTest test cutList d' s es = true := by
  induction h with
  | balls e =>
    intro d hd hP f
    have hM := (hPO hP).1
    obtain ⟨cert, hcert⟩ := hhomeo hd hd hM (Homeomorph.refl _)
    obtain ⟨es, hes⟩ := exists_endTest hhomeo hd (f.trans e.symm)
    exact ⟨d, cert, [], es, isTetraListTest_of_isTetrahedronList hd, hcert,
      (planTest_nil d es).trans hes⟩
  | @cut X _ d₁ hd₁ V _ y _ hstep e _ ih =>
    intro d hd hP f
    obtain ⟨cert, hcert⟩ := hhomeo hd hd₁ (hPO hP).1 (f.trans e.symm)
    have htest := hpass _ _ hstep
    obtain ⟨hcl, hcP, -⟩ := hsound _ _ hd₁ (hcongr (f.trans e.symm) hP) htest
    obtain ⟨d₂, cert₂, s, es, hl₂, hh₂, hp⟩ := ih _ hcl hcP (Homeomorph.refl _)
    refine ⟨d₁, cert, (coordinateList y, d₂, cert₂) :: s, es,
      isTetraListTest_of_isTetrahedronList hd₁, hcert, ?_⟩
    rw [planTest_cons, Bool.and_eq_true, stepCheck, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨htest, hl₂⟩, hh₂⟩, hp⟩

/-- **The algorithm of hierarchies from first cuts with plans.** -/
theorem exists_algorithm_hierarchy_of_firstCut (htest : Computable₂ test)
    (hP : ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) ∨
      Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      P (tetrahedraSpace c))
    (hfirst : ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) →
      ∃ l, test (quadList c) l = true ∧
        Hierarchy.HasPlan step (tetrahedraSpace (cutList (quadList c) l))) :
    ∃ f : ℕ × List (List ℕ) →. List (ℕ × List (List ℕ)) ×
        List (List (List ℕ × ℕ × ℕ)) × List (List (List ℕ) × List (List ℕ) × List (List ℕ)),
      Partrec f ∧
        ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) ∨
            Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ∃ out, out ∈ f c ∧ IsHierarchyDescription c out := by
  refine exists_algorithm_hierarchy_of hcongr hPO hsound htest hP
    fun c hc => ?_
  rcases hc with hH | ⟨⟨b⟩⟩
  · have hPc := hP c (Or.inl hH)
    obtain ⟨l, hl, hplan⟩ := hfirst c hH
    obtain ⟨e⟩ := nonempty_homeomorph_quadList (hPO hPc).1
    obtain ⟨hcl, hcP, -⟩ := hsound _ _ isTetrahedronList_quadList (hcongr e.symm hPc) hl
    obtain ⟨d, cert, s, es, hd, hh, hp⟩ := exists_planTest_of_hasPlan hhomeo hcongr hPO hsound
      hpass hplan _ hcl hcP (Homeomorph.refl _)
    refine ⟨(l, d, cert) :: s, es, ?_⟩
    rw [planTest_cons, Bool.and_eq_true, stepCheck, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hl, hd⟩, hh⟩, hp⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_quadList
      (TopManifold.isTopologicalManifold_closedBall.of_homeomorph b.symm)
    obtain ⟨es, hes⟩ := exists_endTest hhomeo isTetrahedronList_quadList
      ((e.trans b).trans (Homeomorph.uniqueProd (Fin 1) _).symm)
    exact ⟨[], es, (planTest_nil _ _).trans hes⟩

end NormalSurfaces.Haken
