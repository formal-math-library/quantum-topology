import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RefinedColumnCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section

/-!
# The map of a column in the order of a refinement

If the holes of a pair of cuts of a column refine those of a coarser piece at both times, the
refining data being carried by one map of space, then the map of the column is that of the
composite cuts, in whose terms the maps at the coarser holes are read.

## Main results

* `LinkCobordism.ColumnCut.exists_map_eq_refined`.
-/

noncomputable section

open Set Function

namespace Canon

namespace LinkCobordism.ColumnCut

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ} {W W' : DrawnDiagram}

/-- **The map of a column along a refinement**: the composite cuts at the two times give the map
of the column, the holes in the order of the refinement. -/
theorem exists_map_eq_refined (K : T.ColumnCut c r s t W.drawing W'.drawing) (hst : s ≤ t)
    (hW : T.IsSliceAt s W.link) (hW' : T.IsSliceAt t W'.link)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ z o, φ (K.hole z o).1 = K.motion.spaceMap (K.hole z o).1)
    (hφ' : ∀ q, φ '' K.circle q = K.motion.spaceMap '' K.circle q) {d : ℕ} {k : Fin d → ℕ}
    {R R' : PictureRegion d} {A : ArcCode k 0} {hole hole' : ∀ i, Fin (k i) → PictureEnd}
    {circle circle' : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hend : ∀ i, Prod.map φ id ∘ hole i = hole' i) (hC : ∀ q, φ '' circle q = circle' q)
    (hpict : ∀ i u, W.link.shadow i u ∈ openRoundDisc R.centre R.radius)
    (hpict' : ∀ i u, W'.link.shadow i u ∈ openRoundDisc R'.centre R'.radius)
    {n : Fin d → ℕ} {ξ : ∀ i, Fin (n i) → Fin (1 + K.numOutside)}
    {E : ∀ i, ArcCode (fun j => K.numEnds (ξ i j)) (k i)}
    {circ : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (href : W.link.IsRefinedPiece R A hole (fun o => o.elim0) circle
      (fun i j => K.region.hole (ξ i j)) E (fun i j => K.hole (ξ i j)) circ)
    (href' : W'.link.IsRefinedPiece R' A hole' (fun o => o.elim0) circle'
      (fun i j => (K.region.hole (ξ i j)).map K.motion.planeMap) E
      (fun i j x => Prod.map K.motion.spaceMap id (K.hole (ξ i j) x)) fun i q => φ '' circ i q)
    (hbij : Bijective fun p : Fin (∑ i, n i) =>
      ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) :
    ∃ (cC : Cut (A.comp E) (flatPieces fun i j => K.tangle (ξ i j))
          (VirtualTangleDiagram.ofLinkDiagram W.diagram))
      (cD : Cut (A.comp E) (flatPieces fun i j => K.tangle' (ξ i j))
          (VirtualTangleDiagram.ofLinkDiagram W'.diagram)),
      (∀ {U : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (U i).numCrossings → ℝ × ℝ}
          {ends : ∀ i, Fin (U i).numCrossings → Fin 4 → PictureEnd}
          {inner : ∀ i, Fin (U i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
          (cA : Cut A U (VirtualTangleDiagram.ofLinkDiagram W.diagram))
          (cE : ∀ i, Cut (E i) (fun j => K.tangle (ξ i j)) (U i)),
          (∀ i x, W.drawing.crossingPoint (cA.crossing ⟨i, x⟩) = point i x) →
          (∀ z, W.drawing.circleSet (cA.circle z) = W.link.filledCircle ends hole
            (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ z)) →
          (∀ i j x, point i ((cE i).crossing ⟨j, x⟩) = K.point (ξ i j) x) →
          (∀ i z, inner i ((cE i).circle z) = W.link.filledCircle (fun j => K.ends (ξ i j))
            (fun j => K.hole (ξ i j)) (hole i) (circ i) (fun j => K.innerCircle (ξ i j))
              (Equiv.sumAssoc _ _ _ z)) →
          Cut.IsRefinement cA cE cC) ∧
      (∀ {U : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (U i).numCrossings → ℝ × ℝ}
          {ends : ∀ i, Fin (U i).numCrossings → Fin 4 → PictureEnd}
          {inner : ∀ i, Fin (U i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
          (cA : Cut A U (VirtualTangleDiagram.ofLinkDiagram W'.diagram))
          (cE : ∀ i, Cut (E i) (fun j => K.tangle' (ξ i j)) (U i)),
          (∀ i x, W'.drawing.crossingPoint (cA.crossing ⟨i, x⟩) = point i x) →
          (∀ z, W'.drawing.circleSet (cA.circle z) = W'.link.filledCircle ends hole'
            (fun o => o.elim0) circle' inner (Equiv.sumAssoc _ _ _ z)) →
          (∀ i j x, point i ((cE i).crossing ⟨j, x⟩) = K.point' (ξ i j) x) →
          (∀ i z, inner i ((cE i).circle z) = W'.link.filledCircle (fun j => K.ends' (ξ i j))
            (fun j x => Prod.map K.motion.spaceMap id (K.hole (ξ i j) x)) (hole' i)
            (fun q => φ '' circ i q) (fun j => K.innerCircle' (ξ i j))
              (Equiv.sumAssoc _ _ _ z)) →
          Cut.IsRefinement cA cE cD) ∧
      ∀ g : K.discBracket ⟶ K.discBracket', K.map g = (toKobUpToSign ℤ).map
        (cC.map cD W.drawing.isPlanar_ofLinkDiagram W'.drawing.isPlanar_ofLinkDiagram
          (hT := fun _ => K.isPlanar _) (hT' := fun _ => K.isPlanar' _)
          fun p => slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g
            (ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)) := by
  obtain ⟨cC, cD, hA, hA', h, hI, hI'⟩ :=
    K.exists_refined_cuts hst hW hW' φ hφ hφ' hend hC hpict hpict' href href' hbij
  exact ⟨cC, cD, hA, hA', fun g => toKobUpToSign_map_eq ((hI.map_eq_or_eq_neg hI' (hT := K.isPlanar)
    (hT' := K.isPlanar') W.drawing.isPlanar_ofLinkDiagram W'.drawing.isPlanar_ofLinkDiagram
    (slotFamily K.discHole g)).imp (fun e => ⟨Homotopy.ofEq e⟩) fun e => ⟨Homotopy.ofEq e⟩)⟩

end LinkCobordism.ColumnCut

end Canon

end
