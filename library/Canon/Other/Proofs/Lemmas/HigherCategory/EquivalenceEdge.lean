import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic

/-!
# Transport of equivalence edges
-/

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

/-- Being an equivalence depends only on the underlying simplex of an edge. -/
theorem isEquivalenceEdge_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (h : e.edge = e'.edge) (he : IsEquivalenceEdge_o e) : IsEquivalenceEdge_o e' := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  exact he

/-- A map sends the simplex of an equivalence to that of an equivalence. -/
theorem isEquivalenceEdge_mk'_app {X Y : SSet.{u}} {e : X _⦋1⦌}
    (he : IsEquivalenceEdge_o (Edge.mk' e)) (f : X ⟶ Y) :
    IsEquivalenceEdge_o (Edge.mk' (f.app _ e)) := by
  obtain ⟨I⟩ := he
  refine isEquivalenceEdge_of_edge_eq (e := (Edge.mk' e).map f) rfl ?_
  exact ⟨{ inv := I.inv.map f
           homInvId := (Edge.map_id (f := f) _) ▸ I.homInvId.map f
           invHomId := (Edge.map_id (f := f) _) ▸ I.invHomId.map f }⟩

/-- An equivalence stays one when the object it lies over is replaced by an equal one. -/
theorem isEquivalenceEdge_of_map_eqToHom {C : Type*} [Category C] {F : C ⥤ SSet.{u}} {c c' : C}
    (h : c = c') (w : (F.obj c) _⦋1⦌)
    (hw : IsEquivalenceEdge_o (Edge.mk' ((F.map (eqToHom h)).app (op ⦋1⦌) w))) :
    IsEquivalenceEdge_o (Edge.mk' w) := by
  subst h
  rwa [eqToHom_refl, F.map_id] at hw

/-- Maps carry cores into cores. -/
theorem core_le_preimage {X Y : SSet.{u}} (f : X ⟶ Y) : core X ≤ (core Y).preimage f := by
  intro m s hs g
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (f.app _ (X.map g.op s))) ?_
    (isEquivalenceEdge_mk'_app (hs g) f)
  exact NatTrans.naturality_apply f g.op s

end SSet
