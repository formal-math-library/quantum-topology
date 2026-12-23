import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.OuterPicture
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledCircles
import Canon.Other.Proofs.LinkHomology.BarNatan.Cut

/-!
# The diagram held by an outer picture

An outer picture and a planar piece for its first hole whose strands run as its rim asks form a
planar link diagram, cut along the outer picture.

## Main results

* `Canon.OuterPicture.Fits.exists_diagram_cut`.
-/

noncomputable section

namespace Canon.OuterPicture

open BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {n : ℕ} {P : OuterPicture n} {L : Link} {c : ℝ × ℝ} {r ρ : ℝ}
  {W : VirtualTangleDiagram n}

/-- The outer picture filled with a piece is a diagram cut along it. -/
theorem Fits.exists_diagram_cut (h : P.Fits L c r ρ) (hW : W.IsPlanar)
    (hflag : ∀ o, W.isInward o = !(P.rim o).2) :
    ∃ (D : LinkDiagram) (_ : (ofLinkDiagram D).IsPlanar),
      Nonempty (Cut P.code (P.pieces W) (ofLinkDiagram D)) := by
  have hin : ∀ i, (P.pieces W i).isInward = fun j => !(P.lists i j).2 :=
    Fin.cases (funext hflag) fun i => funext (h.isFilling i).isInward_eq
  let F := P.code.orientedFill h.isPiece.isDirected (P.pieces W) hin
  let U := fun i => (P.pieces W i).toUnorientedVirtualTangleDiagram
  have hF : ∀ x, (ofLinkDiagram F.toLinkDiagram).edge x = F.edge x := by
    rintro (x | o)
    · show Sum.map id id (Sum.inl (Equiv.sumEmpty _ _ (F.edge (Sum.inl x)))) = F.edge (Sum.inl x)
      cases F.edge (Sum.inl x) with
      | inl y => rfl
      | inr o => exact o.elim0
    · exact o.elim0
  refine ⟨F.toLinkDiagram, ?_, ⟨{
    crossing := P.code.fillCrossing U
    circle := (P.code.fillFreeEquiv U).symm
    isPositive_eq := fun i x => ?_
    isDirected := by
      rw [show (fun i => (P.pieces W i).isInward) = fun i j => !(P.lists i j).2 from funext hin,
        show (ofLinkDiagram F.toLinkDiagram).isInward = _ from funext fun o => o.elim0]
      exact h.isPiece.isDirected
    isRenumbering := fun x => ?_ }⟩⟩
  · have hplanar : (P.code.fill U).IsPlanar := P.code.isPlanar_fill (P.isPlanar_pieces hW)
    have hiso : IsIso (ofLinkDiagram F.toLinkDiagram).toUnorientedVirtualTangleDiagram
        (P.code.fill U) := by
      refine ⟨rfl, Equiv.refl _, fun _ => false, fun x => ?_⟩
      have hmap : ∀ y : Fin (P.code.fill U).numCrossings × Fin 4 ⊕ Fin 0,
          Sum.map (fun q : Fin (P.code.fill U).numCrossings × Fin 4 =>
            (q.1, q.2 + if false then 2 else 0)) id y = y := by
        rintro (⟨q, t⟩ | o) <;> simp
      exact (hmap _).trans ((hF x).trans (congrArg _ (hmap x).symm))
    exact hiso.isPlanar_iff.2 hplanar
  · have key : ∀ q : Σ i, Fin (P.pieces W i).numCrossings, q = ⟨i, x⟩ →
        (P.pieces W q.1).isPositive q.2 = (P.pieces W i).isPositive x := by rintro _ rfl; rfl
    exact key _ (Equiv.symm_apply_apply _ _)
  · have he : ∀ y, renumberPlace (D := P.code.fill U)
        (D' := (ofLinkDiagram F.toLinkDiagram).toUnorientedVirtualTangleDiagram)
        ((P.code.fillCrossing U).symm.trans (P.code.fillCrossing U)) y = y := by
      rintro (⟨p, s⟩ | o)
      · exact congrArg (fun q => Sum.inl (q, s)) ((P.code.fillCrossing U).apply_symm_apply p)
      · rfl
    exact (he _).trans ((hF x).symm.trans (congrArg _ (he x).symm))

end Canon.OuterPicture

end
