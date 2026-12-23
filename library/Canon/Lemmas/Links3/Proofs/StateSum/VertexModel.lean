import Canon.Bridge.Proofs.Diagram.Code
import Canon.Other.Proofs.Lemmas.KnotPolynomial.DiagramNetwork
import Canon.Published3.StateSum.VertexModel

/-!
# State sums over labellings of the edges of a diagram are vertex models

The edges of an oriented diagram `Canon.LinkDiagram` are named by the visits of crossings at which
they end.  For a planar diagram they are, with the free circles, the edges of the official code.
The weight of a labelling and the sum of all these weights are those of the vertex model in which
the weight of a crossing depends on the labels before and after it; the free circles give factors
of their own, which the sum over the labellings of the other edges leaves out.

## Main definitions and results

* `Published3.Links.visitEdgeEquiv`: the edges are named by the visits of crossings and the free
  circles.
* `Published3.Links.vertexStateWeight_eq_stateWeight`: the weights of a labelling agree.
* `Published3.Links.vertexStateSum_eq_stateWeightSum`: the state sums agree.
-/

namespace Published3.Links

open Diagram Finset

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- The visit of a crossing at which the edge through a slot ends. -/
def visitOfEdge (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  D.visitOfSlot (if D.isOutgoing x then D.edge x else x)

/-- Both ends of an edge give the same visit. -/
theorem visitOfEdge_edge (x : Fin D.numCrossings × Fin 4) :
    visitOfEdge D (D.edge x) = visitOfEdge D x := by
  rw [visitOfEdge, visitOfEdge, D.isOutgoing_edge]
  cases D.isOutgoing x
  · exact congrArg D.visitOfSlot (D.edge_edge x)
  · rfl

/-- The edges of a planar oriented diagram: for each visit of a crossing the edge that ends there,
and the free circles. -/
def visitEdgeEquiv : (Fin D.numCrossings × Bool) ⊕ Fin D.numFreeCircles ≃
    (PD.ofUnoriented D.toUnorientedDiagram h).Edge :=
  Equiv.sumCongr
    { toFun := fun v => Quotient.mk _ (v.1, D.inSlot v.1 v.2)
      invFun := Quotient.lift (visitOfEdge D) (by
        rintro x _ (rfl | rfl)
        · rfl
        · exact (visitOfEdge_edge D x).symm)
      left_inv := fun v => by
        change visitOfEdge D (v.1, D.inSlot v.1 v.2) = v
        rw [visitOfEdge, D.isOutgoing_inSlot]
        exact D.visitOfSlot_inSlot v.1 v.2
      right_inv := fun q => by
        induction q using Quotient.inductionOn with | _ x => ?_
        refine Quotient.sound (s := (PD.ofUnoriented D.toUnorientedDiagram h).edgeSetoid) ?_
        have key : ∀ x : Fin D.numCrossings × Fin 4,
            x = ((visitOfEdge D x).1, D.inSlot (visitOfEdge D x).1 (visitOfEdge D x).2) ∨
              x = D.edge ((visitOfEdge D x).1,
                D.inSlot (visitOfEdge D x).1 (visitOfEdge D x).2) := by
          intro x
          rw [visitOfEdge]
          cases hx : D.isOutgoing x
          · exact Or.inl (D.inSlot_visitOfSlot hx).symm
          · exact Or.inr ((D.edge_edge x).symm.trans (congrArg D.edge
              (D.inSlot_visitOfSlot ((D.isOutgoing_edge x).trans (congrArg not hx))).symm))
        exact key x }
    (.refl _)

/-- The edge by which a strand enters a crossing. -/
theorem visitEdgeEquiv_symm_inSlot (c : Fin D.numCrossings) (b : Bool) :
    (visitEdgeEquiv D h).symm
      ((PD.ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.inSlot c b)) = .inl (c, b) :=
  (visitEdgeEquiv D h).symm_apply_apply (.inl (c, b))

/-- The edge by which a strand leaves a crossing. -/
theorem visitEdgeEquiv_symm_outSlot (c : Fin D.numCrossings) (b : Bool) :
    (visitEdgeEquiv D h).symm
      ((PD.ofUnoriented D.toUnorientedDiagram h).edgeOf (c, D.outSlot c b)) =
        .inl (D.nextVisit (c, b)) := by
  change Sum.inl (visitOfEdge D (c, D.outSlot c b)) = _
  rw [visitOfEdge, D.isOutgoing_outSlot]
  rfl

variable {ι R : Type*} [CommRing R] (W : Bool → ι → ι → ι → ι → R)
  (μ : Fin D.numCrossings × Bool → ι → R) (ν : Fin D.numFreeCircles → ι → R)

/-- The weight of a crossing as a function of the labels of its four darts, given as a function of
the labels before and after the crossing, those of the upper strand first. -/
def crossingWeight (c : Fin D.numCrossings) (f : ZMod 4 → ι) : R :=
  W (D.isPositive c) (f (D.inSlot c true)) (f (D.inSlot c false))
    (f (D.outSlot c true)) (f (D.outSlot c false))

/-- The weight of a labelling of the edges between the crossings is its weight in the vertex model,
up to the weights of the free circles. -/
theorem vertexStateWeight_eq_stateWeight (l : Fin D.numCrossings × Bool → ι)
    (k : Fin D.numFreeCircles → ι) :
    vertexStateWeight (PD.ofUnoriented D.toUnorientedDiagram h) (S := fun _ => ι)
      (crossingWeight D W) (fun e => Sum.elim μ ν ((visitEdgeEquiv D h).symm e))
      (fun e => Sum.elim l k ((visitEdgeEquiv D h).symm e)) =
        D.stateWeight W μ l * ∏ i, ν i (k i) := by
  refine Eq.trans (congrArg₂ (· * ·) (prod_congr rfl fun c _ => ?_) ?_) (mul_assoc _ _ _).symm
  · have hin := fun b => congrArg (Sum.elim l k) (visitEdgeEquiv_symm_inSlot D h c b)
    have hout := fun b => congrArg (Sum.elim l k) (visitEdgeEquiv_symm_outSlot D h c b)
    exact congr (congr (congr (congrArg (W _) (hin true)) (hin false)) (hout true)) (hout false)
  · exact (Fintype.prod_equiv (visitEdgeEquiv D h).symm _
      (fun v => Sum.elim μ ν v (Sum.elim l k v)) fun _ => rfl).trans (Fintype.prod_sum_type _)

/-- **The state sums agree**: the sum of the weights of all labellings of the edges between the
crossings is the state sum of the vertex model, up to the factors of the free circles. For a diagram
without free circles the two are equal. -/
theorem vertexStateSum_eq_stateWeightSum [Fintype ι] :
    vertexStateSum (PD.ofUnoriented D.toUnorientedDiagram h) (S := fun _ => ι)
      (crossingWeight D W) (fun e => Sum.elim μ ν ((visitEdgeEquiv D h).symm e)) =
        D.stateWeightSum W μ * ∏ i, ∑ x, ν i x := by
  classical
  rw [Canon.LinkDiagram.stateWeightSum, Fintype.prod_sum, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow _ _ ι).symm.trans
    ((visitEdgeEquiv D h).arrowCongr (.refl ι))) _ _ fun p => ?_).symm
  exact (vertexStateWeight_eq_stateWeight D h W μ ν p.1 p.2).symm

end Published3.Links
