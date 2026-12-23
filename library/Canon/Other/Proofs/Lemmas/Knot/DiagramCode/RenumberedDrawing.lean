import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Transport
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Normalise

/-!
# Drawings of renumbered diagrams

A drawing pulled back along a relabelling keeps the places of the crossings and the course of each
edge and free circle; in particular every drawing of a diagram gives one of the diagram with the
crossings renumbered.

## Main definitions

* `LinkDiagram.renumberRelabelling`, `LinkDiagram.renumberRelabellingBack`: a diagram and itself
  renumbered are relabelled to each other;
* `LinkDiagram.Drawing.renumber`.

## Main results

* `LinkDiagram.Drawing.liesOn_pullback`, `LinkDiagram.Drawing.edgeInside_pullback`;
* `LinkDiagram.Drawing.edgeInside_edge`: an edge has the same points seen from either end.
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram) {m : ℕ} (σ : Fin D.numCrossings ≃ Fin m)

/-- A diagram is relabelled to itself renumbered. -/
def renumberRelabelling : D.Relabelling (D.renumber σ) where
  crossing := σ
  circle := Equiv.refl _
  isPositive_eq c := congrArg D.isPositive (σ.symm_apply_apply c)
  edge_eq x := (renumber_edge σ x).symm

/-- A renumbered diagram is relabelled back to the diagram. -/
def renumberRelabellingBack : (D.renumber σ).Relabelling D where
  crossing := σ.symm
  circle := Equiv.refl _
  isPositive_eq _ := rfl
  edge_eq x := by
    obtain ⟨y, rfl⟩ : ∃ y, Prod.map σ id y = x :=
      ⟨Prod.map σ.symm id x, Prod.ext (σ.apply_symm_apply x.1) rfl⟩
    refine (congrArg (Prod.map σ.symm id) (renumber_edge σ y)).trans ?_
    exact (Prod.ext (σ.symm_apply_apply _) rfl :
      Prod.map σ.symm id (Prod.map σ id (D.edge y)) = D.edge y).trans
      (congrArg D.edge (Prod.ext (σ.symm_apply_apply y.1) rfl :
        Prod.map σ.symm id (Prod.map σ id y) = y)).symm

variable {D} {D' : LinkDiagram} {L : Link}

namespace Drawing

section Pullback

variable (V : D'.Drawing L) (M : D.Relabelling D')

/-- Pulling back keeps the course of each edge and free circle. -/
theorem liesOn_pullback (r : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    (p : Fin L.numComponents × ℝ) : (V.pullback M).LiesOn r p ↔ V.LiesOn (M.point r) p := by
  rcases r with ⟨c, s⟩ | k
  · have hout : ∀ b, D'.outSlot (M.crossing c) b = D.outSlot c b := fun b => by
      simp [outSlot, M.isPositive_eq]
    simp only [LiesOn, Relabelling.point, Sum.map_inl, Prod.map_apply, id, hout]
    rfl
  · exact Iff.rfl

/-- Pulling back keeps edges inside a set of the plane. -/
theorem edgeInside_pullback (x : Fin D.numCrossings × Fin 4) (U : Set (ℝ × ℝ)) :
    (V.pullback M).EdgeInside x U ↔ V.EdgeInside (Prod.map M.crossing id x) U :=
  forall_congr' fun p => imp_congr_left (V.liesOn_pullback M (.inl x) p)

end Pullback

/-- An edge has the same points seen from either end. -/
theorem edgeInside_edge (V : D.Drawing L) (x : Fin D.numCrossings × Fin 4) (U : Set (ℝ × ℝ)) :
    V.EdgeInside (D.edge x) U ↔ V.EdgeInside x U :=
  ⟨fun h p hp => h p (V.liesOn_edge hp),
    fun h p hp => h p (by simpa [D.edge_edge] using V.liesOn_edge hp)⟩

/-- The drawing of a diagram with the crossings renumbered. -/
def renumber (V : D.Drawing L) {m : ℕ} (σ : Fin D.numCrossings ≃ Fin m) :
    (D.renumber σ).Drawing L :=
  V.pullback (D.renumberRelabellingBack σ)

end Drawing

end Canon.LinkDiagram

end
