import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillingUnique
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedFilling
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RenumberingMap

/-!
# A column without events

When no event takes place during a column, the motion carries the tangle over the disc at the
first time to that at the last, up to a numbering. Then the map of the relabelling that follows
the motion is the map of the column given by a renumbering map over the disc.

## Main results

* `Canon.LinkCobordism.ColumnCut.exists_renumberingMap`.
-/

noncomputable section

namespace Canon.LinkCobordism.ColumnCut

open CategoryTheory BarNatan LinkHomology Set Function
open UnorientedVirtualTangleDiagram (IsRenumbering)

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing)

/-- When no event takes place the motion carries every piece of the cut at the first time to a
piece that differs from that at the last time by a renumbering. -/
theorem exists_renumberings (hcol : T.IsColumn centre radius a b) (hL : T.IsSliceAt a X.link)
    (hL' : T.IsSliceAt b Y.link) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) :
    ∃ (σ : ∀ i, Fin (K.tangle i).numCrossings ≃ Fin (K.tangle' i).numCrossings)
      (τ : ∀ i, Fin (K.tangle i).numFreeCircles ≃ Fin (K.tangle' i).numFreeCircles),
      ∀ i, (∀ x, K.point' i (σ i x) = K.motion.planeMap (K.point i x)) ∧
        (∀ x, K.ends' i (σ i x) = fun j => Prod.map K.motion.spaceMap id (K.ends i x j)) ∧
        (∀ z, K.innerCircle' i (τ i z) = K.motion.spaceMap '' K.innerCircle i z) ∧
        (∀ x, (K.tangle' i).isPositive (σ i x) = (K.tangle i).isPositive x) ∧
        IsRenumbering (D := K.cut.pieces i) (D' := K.cut'.pieces i) (σ i) := by
  have hmov : ∀ i, Y.link.IsFilling
      (((PictureRegion.ofDisc (0, 0) K.largeRadius centre radius K.outside).hole i).map
        K.motion.planeMap) (fun j => Prod.map K.motion.spaceMap id (K.hole i j)) (K.tangle i)
      (fun x => K.motion.planeMap (K.point i x))
      (fun x j => Prod.map K.motion.spaceMap id (K.ends i x j))
      fun z => K.motion.spaceMap '' K.innerCircle i z := fun i => by
    have h := K.isFilling i
    induction i using Fin.addCases with
    | left z =>
      simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left,
          PictureHole.map] at h ⊢
      exact K.motion.isFilling_map hcol hL hL' hgen h
    | right x =>
      simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right] at h ⊢
      exact h.map_crossing _ _
  choose σ τ h using fun i => (hmov i).exists_renumbering (K.isFilling' i)
  exact ⟨σ, τ, h⟩

/-- The pieces away from the disc are unchanged crossings. -/
theorem unchanged_crossing {i : Fin (1 + K.numOutside)} (hi : i ≠ K.discHole) :
    K.tangle i = K.tangle' i ∧ (K.tangle i).numCrossings = 1 ∧
      (K.tangle i).numFreeCircles = 0 := by
  induction i using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
  | right x =>
    have hf := K.isFilling (Fin.natAdd 1 x)
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right] at hf
    rcases hf.refines with ⟨c, r', hH, -⟩ | ⟨hk, h0⟩
    · simp at hH
    exact ⟨(K.tangle_outside x).symm, hk.eq_one, h0⟩

/-- **The column of a planar isotopy.** When no event takes place, the map of the relabelling
by which the motion carries the crossings and free circles is the map of the column given by a
renumbering map over the disc. -/
theorem exists_renumberingMap (hcol : T.IsColumn centre radius a b) (hL : T.IsSliceAt a X.link)
    (hL' : T.IsSliceAt b Y.link) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    {Rl : X.diagram.Relabelling Y.diagram}
    (hcross : ∀ x, Y.drawing.crossingPoint (Rl.crossing x) =
      K.motion.planeMap (X.drawing.crossingPoint x))
    (hcircle : ∀ z, Y.drawing.circleSet (Rl.circle z) =
      K.motion.spaceMap '' X.drawing.circleSet z) {ψ : _}
    (hψ : (MovieStep.relabel Rl).IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram ψ) :
    ∃ f : K.discBracket ⟶ K.discBracket', VirtualTangleDiagram.IsRenumberingMap f ∧
      (toKobUpToSign ℤ).map ψ = K.map f := by
  obtain ⟨σ, τ, h⟩ := K.exists_renumberings hcol hL hL' hgen
  choose hpoint hends hinner hsign hσ using h
  have hc : ∀ i x, Rl.crossing (K.cut.crossing ⟨i, x⟩) = K.cut'.crossing ⟨i, σ i x⟩ :=
    fun i x => Y.drawing.crossingPoint_injective
      ((hcross (K.cut.crossing ⟨i, x⟩)).trans
        ((congrArg _ (K.crossingPoint_cut i x)).trans
          ((hpoint i x).symm.trans (K.crossingPoint_cut' i _).symm)))
  have himg : ∀ x, K.motion.spaceMap x ∈ Y.link.image ↔ x ∈ X.link.image := fun x =>
    K.motion.spaceMap_mem_image_iff hcol.lt hL hL' (.inr hgen)
  have hcomp : ∀ i, ∃ j,
      K.motion.spaceMap '' range (X.link.curve i) = range (Y.link.curve j) := fun i =>
    Link.exists_image_range_eq _ isOpen_univ (fun x _ => himg x) (subset_univ _)
  obtain ⟨f, hf, hmap⟩ := X.drawing.exists_renumberingMap Y.drawing K.cut K.cut'
    (hT := K.isPlanar) (hT' := K.isPlanar') (i₀ := K.discHole) hcomp (fun x => (himg x).1) hσ hsign
    (fun i x j => congrFun (hends i x) j) hinner K.circleSet_cut K.circleSet_cut' hcircle hc
    (fun i hi => K.unchanged_crossing hi) hψ
  exact ⟨f, hf, hmap⟩

end Canon.LinkCobordism.ColumnCut

end
