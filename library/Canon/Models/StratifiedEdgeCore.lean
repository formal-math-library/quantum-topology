import Canon.AlgebraicTopology.SimplicialSet.Marked.StratifiedCore
import Canon.AlgebraicTopology.Quasicategory.Complicial.Saturated

universe u

open CategoryTheory Simplicial Opposite

namespace StratifiedEdgeCore

open SSet SSet.Stratified

/-- On a `1`-trivial stratified simplicial set, the edge core of its edge marking is its `0`-core,
as subcomplexes of the same simplicial set: an edge-wise condition suffices, since every simplex
of dimension `≥ 2` is thin.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5 (Definition 1.5.1, n-core). -/
theorem marked_core_edgeMarking (X : Stratified.{u}) (hX : IsNTrivial 1 X) :
    Marked.core (edgeMarking X) = coreSubcomplex 0 X := by
  ext n x
  constructor
  · intro hx k f _
    cases k with
    | zero => exact hx f
    | succ m =>
      rw [hX (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
      trivial
  · intro hx f
    exact hx 0 f le_rfl

/-- On a `1`-trivial stratified simplicial set, a simplex lies in the edge core of the edge
marking iff it lies in the `0`-core.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5 (Definition 1.5.1, n-core). -/
theorem mem_marked_core_edgeMarking_iff (X : Stratified.{u}) (hX : IsNTrivial 1 X) (n : ℕ)
    (x : X.toSSet _⦋n⦌) :
    x ∈ (Marked.core (edgeMarking X)).obj (op ⦋n⦌) ↔ x ∈ (coreSubcomplex 0 X).obj (op ⦋n⦌) :=
  Iff.of_eq (congrArg (fun A : X.toSSet.Subcomplex ↦ x ∈ A.obj (op ⦋n⦌))
    (marked_core_edgeMarking X hX))

/-- On a `1`-trivial stratified simplicial set `X`, the edge core functor of marked simplicial
sets at the edge marking of `X` and the `0`-core functor of stratified simplicial sets at `X` give
the same simplicial set.
On objects only.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5 (Definition 1.5.1, n-core). -/
theorem marked_coreFunctor_obj_edgeMarking (X : Stratified.{u}) (hX : IsNTrivial 1 X) :
    Marked.coreFunctor.obj (edgeMarking X) = ((core 0).obj X).toSSet :=
  congrArg (fun A : X.toSSet.Subcomplex ↦ (A : SSet.{u})) (marked_core_edgeMarking X hX)

end StratifiedEdgeCore
