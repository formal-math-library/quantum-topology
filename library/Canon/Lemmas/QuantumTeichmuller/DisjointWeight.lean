/-
The edges and weights of a disjoint union.
-/
import Canon.QuantumTeichmuller.LeveledMoves
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The edges and weights of a disjoint union

The edges of a disjoint union of ordered triangulations are those of the summands, and the weight
of an edge is the weight in its summand.

* `OrderedTriangulation.edge_disjointUnion_inl_iff`, `edge_disjointUnion_inr_iff`,
  `edge_disjointUnion_inl_ne_inr`: the edges.
* `OrderedTriangulation.Shape.weight_disjointUnion_inl`, `weight_disjointUnion_inr`: the weights.
* `OrderedTriangulation.weight_disjointUnion_forall_iff`: all edges have weight `2π` exactly if
  they have it in both summands.
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-- An edge of a disjoint union in its summand. -/
def disjointUnionEdge : (X.disjointUnion Y).Edge → X.Edge ⊕ Y.Edge :=
  Quot.lift
    (fun x : (X.Tet ⊕ Y.Tet) × TetEdge =>
      Sum.elim (fun t => .inl (X.edge t x.2)) (fun t => .inr (Y.edge t x.2)) x.1) <| by
    rintro ⟨t | t, s⟩ ⟨u, s'⟩ ⟨i, j, k, hp, hu, hs, hs'⟩ <;> cases hu <;>
      refine congrArg _ (Quot.sound ⟨i, j, k, fun e => hp ?_, rfl, hs, hs'⟩) <;>
      · change ((_ : X.Tet ⊕ Y.Tet), _) = _
        rw [e]
        rfl

/-- Two edges of the first summand agree in the union exactly if they agree in the summand. -/
theorem edge_disjointUnion_inl_iff (t t' : X.Tet) (s s' : TetEdge) :
    (X.disjointUnion Y).edge (.inl t) s = (X.disjointUnion Y).edge (.inl t') s' ↔
      X.edge t s = X.edge t' s' := by
  refine ⟨fun h => Sum.inl.inj (congrArg disjointUnionEdge h :), fun h => ?_⟩
  exact congrArg (Quot.map (fun x : X.Tet × TetEdge => ((Sum.inl x.1 : X.Tet ⊕ Y.Tet), x.2))
    (rb := (X.disjointUnion Y).EdgeStep) (fun a b ⟨i, j, k, hp, hu, hs, hs'⟩ =>
      ⟨i, j, k, fun e => hp (Prod.ext (Sum.inl.inj (congrArg Prod.fst e :))
        (congrArg Prod.snd e :)), congrArg Sum.inl hu, hs, hs'⟩)) h

/-- Two edges of the second summand agree in the union exactly if they agree in the summand. -/
theorem edge_disjointUnion_inr_iff (t t' : Y.Tet) (s s' : TetEdge) :
    (X.disjointUnion Y).edge (.inr t) s = (X.disjointUnion Y).edge (.inr t') s' ↔
      Y.edge t s = Y.edge t' s' := by
  refine ⟨fun h => Sum.inr.inj (congrArg disjointUnionEdge h :), fun h => ?_⟩
  exact congrArg (Quot.map (fun x : Y.Tet × TetEdge => ((Sum.inr x.1 : X.Tet ⊕ Y.Tet), x.2))
    (rb := (X.disjointUnion Y).EdgeStep) (fun a b ⟨i, j, k, hp, hu, hs, hs'⟩ =>
      ⟨i, j, k, fun e => hp (Prod.ext (Sum.inr.inj (congrArg Prod.fst e :))
        (congrArg Prod.snd e :)), congrArg Sum.inr hu, hs, hs'⟩)) h

/-- Edges of different summands differ. -/
theorem edge_disjointUnion_inl_ne_inr (t : X.Tet) (u : Y.Tet) (s s' : TetEdge) :
    (X.disjointUnion Y).edge (.inl t) s ≠ (X.disjointUnion Y).edge (.inr u) s' :=
  fun h => Sum.inl_ne_inr (congrArg disjointUnionEdge h :)

/-- The weight of an edge of the first summand. -/
theorem Shape.weight_disjointUnion_inl (α : X.Shape) (β : Y.Shape) (t : X.Tet) (s : TetEdge) :
    (α.disjointUnion β).weight ((X.disjointUnion Y).edge (.inl t) s) = α.weight (X.edge t s) := by
  classical
  unfold Shape.weight
  rw [Fintype.sum_prod_type]
  change ∑ x : X.Tet ⊕ Y.Tet, _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [edge_disjointUnion_inl_iff, (edge_disjointUnion_inl_ne_inr _ _ _ _).symm, if_false,
    Finset.sum_const_zero, add_zero]
  rfl

/-- The weight of an edge of the second summand. -/
theorem Shape.weight_disjointUnion_inr (α : X.Shape) (β : Y.Shape) (t : Y.Tet) (s : TetEdge) :
    (α.disjointUnion β).weight ((X.disjointUnion Y).edge (.inr t) s) = β.weight (Y.edge t s) := by
  classical
  unfold Shape.weight
  rw [Fintype.sum_prod_type]
  change ∑ x : X.Tet ⊕ Y.Tet, _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [edge_disjointUnion_inr_iff, edge_disjointUnion_inl_ne_inr, if_false,
    Finset.sum_const_zero, zero_add]
  rfl

/-- All weights of a union are `2π` exactly if all weights of both summands are. -/
theorem weight_disjointUnion_forall_iff (α : X.Shape) (β : Y.Shape) :
    (∀ d, (α.disjointUnion β).weight d = 2 * Real.pi) ↔
      (∀ d, α.weight d = 2 * Real.pi) ∧ ∀ d, β.weight d = 2 * Real.pi := by
  refine ⟨fun h => ⟨fun d => ?_, fun d => ?_⟩, fun ⟨h₁, h₂⟩ d => ?_⟩
  · obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep d
    exact (Shape.weight_disjointUnion_inl α β t s).symm.trans (h _)
  · obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep d
    exact (Shape.weight_disjointUnion_inr α β t s).symm.trans (h _)
  · obtain ⟨⟨t | t, s⟩, rfl⟩ := Quot.exists_rep d
    · exact (Shape.weight_disjointUnion_inl α β t s).trans (h₁ _)
    · exact (Shape.weight_disjointUnion_inr α β t s).trans (h₂ _)

end QuantumTeichmuller.OrderedTriangulation

end
