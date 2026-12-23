import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalMirror
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingTransfer

/-!
# Adjunctions in a set of edges, read backwards

When a bisimplicial space is isomorphic to itself read backwards, left adjoints in a set of edges
closed under reading backwards give right adjoints in it.

## Main definitions and results

* `HigherCat.Bridge.HasTriangleDataIn`: adjunctions with given units and counits in a set of edges.
* `HigherCat.Bridge.HasTriangleDataIn.reverse`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {Q : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))}
  {i j : Fin 5}

/-- Every edge of the pinned space that lies in the set `Q` is, up to paths, the edge `ij` of a
chain with a unit and a counit satisfying the triangle identities, all of whose edges lie in `Q`. -/
def HasTriangleDataIn (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (Q : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))) (i j : Fin 5) : Prop :=
  ∀ (h : IsPinned (pinned Y)) (p : levelPoint (pinned Y) 1),
    SSet.π₀.mk (mapPoint (pinnedι Y) p) ∈ Q →
    ∃ (ω : levelPoint (pinned Y) 4)
      (a : h.Cell (edgeOf (pinned Y) ω 1 2) (edgeOf (pinned Y) ω 3 4))
      (b : h.Cell (edgeOf (pinned Y) ω 0 1) (edgeOf (pinned Y) ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : h.Cell (edgeOf (pinned Y) ω 1 1) (edgeOf (pinned Y) ω 1 3))
      (ε : h.Cell (edgeOf (pinned Y) ω 0 2) (edgeOf (pinned Y) ω 2 2)), h.IsTriangleData a b η ε ∧
        SSet.π₀.mk (edgeOf (pinned Y) ω i j) = SSet.π₀.mk p ∧
        ∀ θ : ⦋1⦌ ⟶ ⦋4⦌, SSet.π₀.mk (levelMap θ (mapPoint (pinnedι Y) ω)) ∈ Q

/-- Units and counits with the triangle identities present adjunctions. -/
theorem HasTriangleDataIn.hasAdjunctionsIn (H : HasTriangleDataIn Y Q i j)
    (h : IsPinned (pinned Y)) : HasAdjunctionsIn Y Q i j := fun p hp =>
  have ⟨ω, a, b, _, _, η, ε, hd, hp, hθ⟩ := H h p hp
  ⟨ω, _, _, h.unitCounitCellOf_of_isTriangleData a b η ε hd, hp, hθ⟩

/-- **Left adjoints in a set closed under reading backwards give right adjoints in it.** -/
theorem HasTriangleDataIn.reverse (H : HasTriangleDataIn Y Q 2 3) (e : reverseFirst.obj Y ≅ Y)
    (hQ : ∀ c ∈ Q, SSet.mapπ₀ ((e.hom.app (op ⦋1⦌)).app (op ⦋0⦌)) c ∈ Q)
    (hQ' : ∀ c ∈ Q, (SSet.mapπ₀ ((e.inv.app (op ⦋1⦌)).app (op ⦋0⦌)) c :
      SSet.π₀ ((Y _⦋1⦌) _⦋0⦌)) ∈ Q) : HasTriangleDataIn Y Q 1 2 := by
  intro h q hq
  let E := pinnedReverseIso e
  have hι : E.inv ≫ reverseFirst.map (pinnedι Y) = pinnedι Y ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, pinnedReverseIso_hom_comp_pinnedι, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  let q' : levelPoint (pinned Y) 1 := mapPoint E.inv q
  have hq' : SSet.π₀.mk (mapPoint (pinnedι Y) q') ∈ Q := by
    have k := hQ' _ hq
    have k' : mapPoint (pinnedι Y) q' = mapPoint (pinnedι Y ≫ e.inv) q :=
      congrArg (fun f => mapPoint f q) hι
    rw [k']
    exact k
  obtain ⟨ω, a, b, _, _, η, ε, hd, hω, hθ⟩ := H h q' hq'
  obtain ⟨a', b', ia, ib, η', ε', hd'⟩ := IsPinned.exists_isTriangleData_antiMap E.hom h h hd
  refine ⟨antiPoint E.hom ω, a', b', ia, ib, η', ε', hd', ?_, fun θ => ?_⟩
  · rw [← IsPinned.antiPoint_edgeOf E.hom ω (i := 1) (j := 2) (by decide)]
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (?_ : antiPoint E.hom q' = q))
    · exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg
        (SSet.mapπ₀ ((E.hom.app (op ⦋1⦌)).app (op ⦋0⦌))) hω).trans (SSet.mapπ₀_mk _ _))
    · show mapPoint (E.inv ≫ E.hom) q = q
      rw [Iso.inv_hom_id]
      rfl
  · have k : mapPoint (pinnedι Y) (antiPoint E.hom ω) = antiPoint e.hom (mapPoint (pinnedι Y) ω) :=
      congrArg (fun f : reverseFirst.obj (pinned Y) ⟶ Y => antiPoint f ω)
        (pinnedReverseIso_hom_comp_pinnedι e)
    rw [k, levelMap_antiPoint]
    exact hQ _ (hθ (SimplexCategory.rev.map θ))

end HigherCat.Bridge
