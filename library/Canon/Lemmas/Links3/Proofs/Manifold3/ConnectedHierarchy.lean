import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Lemmas.Links3.Proofs.Manifold3.HierarchyPlan
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Reduction

/-!
# Plans and hierarchies

The existence of hierarchies is proved with plans: a space has a plan if it is a union of balls, or
if it can be cut along a connected surface, given by numbers of discs in a triangulation, so that
the rest has a plan.  A connected irreducible space has a plan if and only if it has a hierarchy.

## Main results

* `Published3.Links.ConnectedHierarchy.hasPlan_iff`
-/

open Set Metric Manifold3 NormalSurface NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

namespace Published3.Links.ConnectedHierarchy

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X]

/-- A connected space with a plan is a Haken manifold or a ball. -/
private theorem haken_or_ball (h : HasPlan (IsStageStep witnessTest) X) :
    IsTopologicalHaken X ∨ Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  cases h with
  | @balls _ _ n e =>
    obtain ⟨x⟩ := (inferInstance : ConnectedSpace X).toNonempty
    have := e.symm.surjective.connectedSpace e.symm.continuous
    have : Unique (Fin n) := ⟨⟨(e.symm x).1⟩, fun i =>
      PreconnectedSpace.constant inferInstance continuous_fst (x := (i, (e.symm x).2))⟩
    exact .inr ⟨e.symm.trans (Homeomorph.uniqueProd _ _)⟩
  | @cut _ _ d _ _ _ _ _ hs e _ =>
    obtain ⟨-, -, hM, hi, -, -, S, -, -, -, -, hS, -⟩ := hs
    obtain ⟨hM', ho⟩ := (Export.isOrientableManifold_iff_orientation (by norm_num)).1 hM
    exact .inl (isTopologicalHaken_of_homeomorph e ⟨compactSpace_tetrahedraSpace,
      e.symm.surjective.connectedSpace e.symm.continuous, hM', ho, hi, S, hS⟩)

/-- A Haken manifold given by a list of tetrahedra has a plan. -/
private theorem hasPlan_of_haken {c : ℕ × List (List ℕ)}
    (h : IsTopologicalHaken (tetrahedraSpace c)) :
    HasPlan (IsStageStep witnessTest) (tetrahedraSpace c) := by
  obtain ⟨hc, hconn, hM, ho, hi, -⟩ := id h
  have hor := (Export.isOrientableManifold_iff_orientation (n := 3) (by norm_num)).2 ⟨hM, ho⟩
  obtain hb | hb := (TopManifold.boundary 3 (tetrahedraSpace c)).eq_empty_or_nonempty
  · obtain ⟨e⟩ := nonempty_homeomorph_quadList hM
    have hd := isTopologicalHaken_of_homeomorph e.symm h
    obtain ⟨V, y, hlab, hy, hw, hconn'⟩ := exists_first_surface_of_closed
      isTetrahedronList_quadList hd (by rw [← TopManifold.image_boundary e.symm, hb, image_empty])
    obtain ⟨-, hcon, -, -, hi', -⟩ := id hd
    have hor' := hor.of_homeomorph e.symm
    obtain ⟨ht, hplan⟩ := hasPlan_cutList isExactTest_witnessTest isTetrahedronList_quadList hor'
      hi' hlab hy hw hconn'
    refine .cut isTetrahedronList_quadList hlab hy ⟨ht, isTetrahedronList_quadList, hor', hi', V, y,
      flatSet V y, hlab, hy, rfl, ?_, hw, hconn'⟩ e hplan
    ext p
    constructor
    · rintro ⟨q, ⟨t, z, hz, hp⟩, rfl⟩
      exact mem_iUnion.2 ⟨t, z, hz, hp⟩
    · intro hp
      obtain ⟨t, z, hz, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨V', hlab', -, -, -, hV'⟩ := exists_memberLabels isTetrahedronList_quadList
      obtain rfl : V' = V :=
        funext fun t => funext fun b => Fin.ext ((hlab' t b).symm.trans (hlab t b))
      exact ⟨⟨placeMap V' t z, (hV' _).2 ⟨t, z, rfl⟩⟩, ⟨t, z, hz, rfl⟩, rfl⟩
  · exact hasPlan_of_bounded isExactTest_witnessTest hor hi fun x => by
      rwa [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]

/-- **Plans and hierarchies.** A connected irreducible space has a plan, whose steps are cuts along
connected surfaces that pass the test of the algorithm, if and only if one of its triangulations has
a description of a hierarchy. -/
theorem hasPlan_iff (hi : Manifold3.IsIrreducible X) :
    HasPlan (IsStageStep witnessTest) X ↔
      ∃ c out, Nonempty (tetrahedraSpace c ≃ₜ X) ∧ IsHierarchyDescription c out := by
  constructor
  · intro h
    obtain ⟨d, hd, ⟨e⟩, -⟩ := h.exists_list
    have key {c : ℕ × List (List ℕ)} (f : tetrahedraSpace c ≃ₜ X) :
        IsTopologicalHaken (tetrahedraSpace c) ∨
          Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (haken_or_ball h).imp (isTopologicalHaken_of_homeomorph f.symm) fun ⟨b⟩ => ⟨f.trans b⟩
    obtain ⟨f⟩ := nonempty_homeomorph_quadList (c := d) ((key e).elim (·.2.2.1) fun ⟨b⟩ =>
      TopManifold.isTopologicalManifold_closedBall.of_homeomorph b.symm)
    obtain ⟨s, es, hs⟩ := HierarchyPlan.exists_planTest (key e)
    exact ⟨_, _, ⟨f.trans e⟩, HierarchyPlan.isHierarchyDescription_of_planTest
      isTetrahedronList_quadList (key (f.trans e)) hs⟩
  · rintro ⟨c, out, ⟨e⟩, n, Y, S, ⟨⟨hc, hM, ho⟩, h0, hS, hb⟩, -⟩
    have := e.symm.surjective.connectedSpace e.symm.continuous
    have hi' : Manifold3.IsIrreducible (tetrahedraSpace c) :=
      hi.of_isOpenEmbedding_of_isClosed_range e.isOpenEmbedding e.isClosedEmbedding.isClosed_range
    refine HasPlan.of_homeomorph ?_ e
    cases n with
    | zero =>
      obtain ⟨x⟩ := (inferInstance : ConnectedSpace (tetrahedraSpace c)).toNonempty
      have hY : Y (Fin.last 0) = univ := h0
      have hx := hb x (hY ▸ mem_univ x)
      rw [hY, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hx
      obtain ⟨b⟩ := hx
      exact .balls (n := 1)
        ((Homeomorph.uniqueProd _ _).trans (b.symm.trans (Homeomorph.Set.univ _)))
    | succ n =>
      obtain ⟨-, -, -, hw, -⟩ := hS 0
      have hY : Y (Fin.castSucc 0) = univ := h0
      exact hasPlan_of_haken ⟨hc, inferInstance, hM, ho, hi', _, isWitness_image_of_isOpenEmbedding
        hw (hY ▸ isOpen_univ).isOpenEmbedding_subtypeVal
          (by rw [Subtype.range_coe, hY]; exact isClosed_univ) hM⟩

end Published3.Links.ConnectedHierarchy
