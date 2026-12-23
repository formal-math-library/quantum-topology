/-
The constituents and the senses of the joints at the ends of the edges of a cut clasper.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Chart
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CutEdge

/-!
# The ends of a cut clasper

The old ends of a clasper with one edge cut carry the data of the clasper; at the new ends there are
leaves, joined without reversal.

## Main results

* `Links5.CutEdge.edgeData_cutEnd`, `Links5.CutEdge.edgeData_new`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Links5.CutEdge

open Canon.GraphClasper
open Canon.Clasper (Constituent joint edgeTurn joinMap IsEdgeCut)
open Canon.UnknotTube (V)
open Clasper.StarModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (P : Canon.GraphClasper o.toOther)

/-- The sense of a joint is the only one through which the charts agree. -/
theorem reversalAt_eq (x : Σ v, Fin (P.kind v).numEnds) {s : Bool} (h : ∀ r ∈ joint,
    P.constituentChart x.1 ((P.kind x.1).turn x.2 r) =
      P.edgeChart (P.endEquiv x).1 (edgeTurn (P.endEquiv x).2 (joinMap s r))) :
    reversalAt P x = s := by
  have hr : (!₂[5, 1, 0] : V) ∈ joint := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num
  have h1 := (joined_reversalAt P x hr).symm.trans (h _ hr)
  have h2 := congrArg (fun p : V => p 1) (Canon.Clasper.edgeTurn_injective _
    (edgeChart_injective _ h1))
  generalize reversalAt P x = t at h2
  cases s <;> cases t <;> simp [joinMap] at h2 ⊢ <;> norm_num at h2

/-- The data of an edge, read at an end. -/
theorem edgeData_attach (i : Fin P.numEdges × Bool) :
    edgeData P i.1 i.2 = (P.kind (P.attach i).1, reversalAt P (P.attach i)) := rfl

variable (e : Fin P.numEdges) {K : Bool → V → V} (hK : IsEdgeCut K)

/-- The data at the old ends. -/
theorem edgeData_cutEnd (i : Fin P.numEdges × Bool) :
    edgeData (P.cutEdge e hK) (P.cutEnd e i).1 i.2 = edgeData P i.1 i.2 := by
  have hi : P.endEquiv (P.attach i) = i := endEquiv_attach
  refine (edgeData_attach (P.cutEdge e hK) (P.cutEnd e i)).trans ?_
  have hx : (P.cutEdge e hK).endEquiv ((P.cutEdge e hK).attach (P.cutEnd e i)) = P.cutEnd e i :=
    endEquiv_attach
  rw [attach_cutEdge_old] at hx ⊢
  refine Prod.ext (P.cutKind_apply (.inl (P.attach i).1)) (reversalAt_eq _ _ fun p hp => ?_)
  rw [hx]
  have h1 := joined_reversalAt P (P.attach i) hp
  rw [hi] at h1
  simp only [cutEdge, Equiv.symm_apply_apply, Sum.elim_inl,
    turn_cast (P.cutKind_apply (.inl (P.attach i).1))]
  refine h1.trans ?_
  obtain ⟨f, b⟩ := i
  by_cases hf : f = e
  · subst hf
    rw [cutEnd_self, cutEdgeChart_piece, comp_apply,
      hK.fix_joint _ (mem_image_of_mem _ (Canon.Clasper.joinMap_mem_joint _ hp))]
    rfl
  · rw [cutEnd_of_ne (show (f, b).1 ≠ e from hf), P.cutEdgeChart_of_ne e K hf]
    rfl

/-- The data at the new ends. -/
theorem edgeData_new (b : Bool) :
    edgeData (P.cutEdge e hK) (P.cutPiece e b) (!b) = (.leaf, false) := by
  refine (edgeData_attach (P.cutEdge e hK) (P.cutPiece e b, !b)).trans ?_
  have hx : (P.cutEdge e hK).endEquiv ((P.cutEdge e hK).attach (P.cutPiece e b, !b)) =
      (P.cutPiece e b, !b) := endEquiv_attach
  rw [attach_cutEdge_new] at hx ⊢
  refine Prod.ext (P.cutKind_apply (.inr b)) (reversalAt_eq _ _ fun p _ => ?_)
  rw [hx]
  simp only [cutEdge, Equiv.symm_apply_apply, Sum.elim_inr, cutEdgeChart_piece,
    turn_cast (P.cutKind_apply (.inr b))]
  rw [Canon.ClasperModels.turn_eq_self (by simp : Constituent.leaf ≠ .node)]
  rfl

end Links5.CutEdge
