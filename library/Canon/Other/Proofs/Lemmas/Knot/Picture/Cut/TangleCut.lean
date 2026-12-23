import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillPiece
import Canon.Other.Proofs.LinkHomology.BarNatan.Cut

/-!
# The cuts of a tangle over a disc

A piece in a disc and tangles that fill its holes cut the code of the tangle over the disc: the
crossings correspond by places and the closed curves by components.

## Main results

* `Link.IsTangleIn.exists_cut`
-/

noncomputable section

open Set Function

namespace Canon.Link

variable {L : Link} {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {D : VirtualTangleDiagram l} {point₀ : Fin D.numCrossings → ℝ × ℝ}
  {ends₀ : Fin D.numCrossings → Fin 4 → PictureEnd}
  {circle₀ : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A tangle over a disc is cut by a piece there and planar fillings of its holes. -/
theorem IsTangleIn.exists_cut (hD : L.IsTangleIn R.centre R.radius D point₀ ends₀ rim circle₀)
    (hA : L.IsPiece R hole rim circle A.arc) (hT : ∀ i, (T i).IsPlanar)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i)) :
    ∃ K : BarNatan.Cut A T D,
      (∀ i x, point₀ (K.crossing ⟨i, x⟩) = point i x) ∧
        ∀ z, circle₀ (K.circle z) =
          L.filledCircle ends hole rim circle circle' (Equiv.sumAssoc _ _ _ z) := by
  obtain ⟨σ, hσ, hsign, hedge, τ, hτ⟩ := IsTangleIn.exists_fill_iso hA hT hfill hD
  refine ⟨{
    crossing := finSigmaFinEquiv.trans σ
    circle := (Equiv.sumAssoc _ _ _).trans τ
    isPositive_eq := fun i x => ?_
    isDirected := by
      rw [show (fun i => (T i).isInward) = fun i j => !(hole i j).2 from
          funext fun i => funext (hfill i).isInward_eq,
        show D.isInward = fun o => !(rim o).2 from funext hD.isInward_eq]
      exact hA.isDirected
    isRenumbering := fun x => ?_ }, hσ, fun z => hτ _⟩
  · refine (hsign (finSigmaFinEquiv ⟨i, x⟩)).trans ?_
    have key : ∀ q : Σ i, Fin (T i).numCrossings, q = ⟨i, x⟩ →
        (T q.1).isPositive q.2 = (T i).isPositive x := by rintro _ rfl; rfl
    exact key _ (finSigmaFinEquiv.symm_apply_apply _)
  · have he : ∀ y, UnorientedVirtualTangleDiagram.renumberPlace
        (D := A.fill fun i => (T i).toUnorientedVirtualTangleDiagram)
        (D' := D.toUnorientedVirtualTangleDiagram)
        ((A.fillCrossing fun i => (T i).toUnorientedVirtualTangleDiagram).symm.trans
          (finSigmaFinEquiv.trans σ)) y = Sum.map (Prod.map σ id) id y := fun y => by
      rcases y with ⟨p, s⟩ | o
      · exact congrArg (fun q => Sum.inl (σ q, s)) (Equiv.apply_symm_apply _ p)
      · rfl
    rw [he, he]
    exact hedge x

end Canon.Link

end
