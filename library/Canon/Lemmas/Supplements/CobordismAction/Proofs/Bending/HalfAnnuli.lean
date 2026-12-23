import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.PlaneBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.RoundCells
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.UnitBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EmptyFaces

/-!
# Half annuli and discs with strands

The disc with a strand is a bowl without strand and an annulus with the strand, and the annulus
consists of a first part with the strand and a second part without. The bowl is the unit of an
adjunction and the second part of the annulus is invertible, so attaching the discs is attaching the
first parts of the annuli.

## Main results

* `Supplements.areAttached_half_iff_disc`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion
open HigherCat (SegalGamma NUpleSimplicialSpace IsSymmetricMonoidalComplete HoArrow)
open CobordismLow.DimensionTwo.DualPart (cellIndex IsUnitSquare)
open CobordismLow.Local (unitIndex Index part)
open CobordismSingularities (AreAttached loopedFaces)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

/-- The intervals beyond the disc. -/
def crossEnds : Fin 2 →o Fin 4 := ⟨![0, 3], by decide⟩

/-- The intervals beyond the disc and one inner interval. -/
def crossCut : Fin 3 →o Fin 4 := ⟨![0, 2, 3], by decide⟩

/-- The intervals on both sides of the annulus. -/
def annulusEnds : Fin 2 →o Fin 3 := ⟨![1, 2], by decide⟩

/-- The bowl and the annulus. -/
theorem isRoundPair_column : IsRoundPair (K := cellIndex 1 2) crossEnds .id :=
  Or.inl (by decide)

/-- The two parts of the annulus. -/
theorem isRoundPair_row : IsRoundPair (K := cellIndex 2 1) crossCut annulusEnds :=
  Or.inr (by decide)

/-- The annulus is the upper part of the disc. -/
theorem isStacked_roundCell (g : Fin (len 0) × Fin (len 1)) :
    IsStacked (roundCell isRoundPair_column g) (roundCell isRoundPair_row g) :=
  (map_roundCell isRoundPair_column (α := crossEnds) (β := annulusEnds) (K := cellIndex 1 1)
    (Or.inl (by decide)) g _ _ (by decide) (by decide)).trans
      (map_roundCell isRoundPair_row (Or.inl (by decide)) g _ _ (by decide) (by decide)).symm

/-- Faces which miss the strand have no picture. -/
theorem map_roundCell_mem_range {K : Fin 2 → SimplexCategory} {m n : ℕ} {α : Fin (m + 1) →o Fin 4}
    {β : Fin (n + 1) →o Fin 3} (h : IsRoundPair (K := cellIndex m n) α β)
    (g : Fin (len 0) × Fin (len 1)) (a : K 0 ⟶ ⦋m⦌) (b : K 1 ⟶ ⦋n⦌)
    (h' : IsRoundPair (α.comp a.toOrderHom) (β.comp b.toOrderHom))
    (hm : MissesPair (α.comp a.toOrderHom) (β.comp b.toOrderHom)) :
    ((chainPlane ⦋len 2⦌ ⋙ pictureDiagram len).map (planeMap a b).op).app (op ⦋0⦌)
      (roundCell h g) ∈ Set.range
        (((Functor.whiskerLeft (chainPlane ⦋len 2⦌) (emptyPictures len)).app _).app (op ⦋0⦌)) :=
  ⟨planeCell h', (emptyPictures_planeCell h' hm g).trans
    (map_roundCell h h' g a b (fun _ => rfl) fun _ => rfl).symm⟩

/-- Only the disc and the first part of the annulus have a strand inside. -/
theorem isFilled_roundCell (g : Fin (len 0) × Fin (len 1)) :
    IsFilled (roundCell isRoundPair_column g) (roundCell isRoundPair_row g)
      (Functor.whiskerLeft (chainPlane ⦋len 2⦌) (emptyPictures len)) where
  lower := map_roundCell_mem_range isRoundPair_column g _ _ (Or.inl (by decide))
    (Or.inr (Or.inr (Or.inl (by decide))))
  first := map_roundCell_mem_range isRoundPair_column g _ _ (Or.inl (by decide))
    (Or.inl (by decide))
  last := map_roundCell_mem_range isRoundPair_column g _ _ (Or.inl (by decide))
    (Or.inr (Or.inl (by decide)))
  bottom := map_roundCell_mem_range isRoundPair_row g _ _ (Or.inr (by decide))
    (Or.inr (Or.inr (Or.inl (by decide))))
  top := map_roundCell_mem_range isRoundPair_row g _ _ (Or.inr (by decide))
    (Or.inr (Or.inr (Or.inr (by decide))))
  right := map_roundCell_mem_range isRoundPair_row g _ _ (Or.inr (by decide))
    (Or.inr (Or.inl (by decide)))

/-- The bowl: the disc over the first two levels. -/
theorem isRoundPair_bowl :
    IsRoundPair (K := cellIndex 1 1) crossEnds (⟨![0, 1], by decide⟩ : Fin 2 →o Fin 3) :=
  Or.inl (by decide)

/-- The cuts of the annulus over the level between bowl and annulus. -/
theorem isRoundPair_rim :
    IsRoundPair (K := cellIndex 2 0) crossCut (⟨fun _ => 1, by decide⟩ : Fin 1 →o Fin 3) :=
  Or.inr (by decide)

/-- The second part of the annulus. -/
theorem isRoundPair_strip :
    IsRoundPair (K := cellIndex 1 1) (⟨![2, 3], by decide⟩ : Fin 2 →o Fin 4) annulusEnds :=
  Or.inr (by decide)

/-- The first part of the annulus. -/
theorem isRoundPair_half :
    IsRoundPair (K := unitIndex) (⟨![0, 2], by decide⟩ : Fin 2 →o Fin 4) annulusEnds :=
  Or.inr (by decide)

/-- The disc. -/
theorem isRoundPair_disc :
    IsRoundPair (K := unitIndex) crossEnds (⟨![0, 2], by decide⟩ : Fin 2 →o Fin 3) :=
  Or.inl (by decide)

/-- **Half annuli and discs.**  If every theory of framed bordisms takes the bowl to the unit of an
adjunction and the second part of the annulus to something invertible, then the first parts of the
annuli with strands are attached if and only if the discs with strands are. -/
theorem areAttached_half_iff_disc {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C)
    (hu : ∀ z : (mapSpace (baseDiagram len) (CobordismLow.Local.model C)) _⦋0⦌,
      IsUnitSquare (isPlane_chainPlane hC ⦋len 2⦌).isSegalSpace_row
        (isPlane_chainPlane hC ⦋len 2⦌).isSegalSpace_column
          (pointValue z (planeCell isRoundPair_bowl)) (pointValue z (planeCell isRoundPair_rim)))
    (hi : ∀ z : (mapSpace (baseDiagram len) (CobordismLow.Local.model C)) _⦋0⦌,
      (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1
        (chainPlane ⦋len 2⦌ ⋙ CobordismLow.Local.model C)) _⦋1⦌)
          (pointValue z (planeCell isRoundPair_strip))).IsIso) :
    AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        (fun g => CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex ⦋len 2⦌))
          (roundCell isRoundPair_half g)) ↔
      AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        (fun g => CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex ⦋len 2⦌))
          (roundCell isRoundPair_disc g)) := by
  have : Mono (emptyPictures len) := mono_emptyPicture _
  choose s₁ hs₁ using fun g => exists_comp_emptyPicture (J := Cell.standard len)
    (c := boxIndex ⦋len 2⦌) (roundCell isRoundPair_half g)
  choose s₂ hs₂ using fun g => exists_comp_emptyPicture (J := Cell.standard len)
    (c := boxIndex ⦋len 2⦌) (roundCell isRoundPair_disc g)
  refine (areAttached_box_iff hC hs₁).trans (Iff.trans ?_ (areAttached_box_iff hC hs₂).symm)
  have e₁ (g : Fin (len 0) × Fin (len 1)) : firstBox (roundCell isRoundPair_row g) =
      roundCell isRoundPair_half g :=
    map_roundCell isRoundPair_row isRoundPair_half g _ _ (by decide) (by decide)
  have e₂ (g : Fin (len 0) × Fin (len 1)) : longBox (roundCell isRoundPair_column g) =
      roundCell isRoundPair_disc g :=
    map_roundCell isRoundPair_column isRoundPair_disc g _ _ (by decide) (by decide)
  have hM := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have key := isGeneratedAlong_firstBox_iff
    (η := 𝟙 (chainPlane ⦋len 2⦌ ⋙ CobordismLow.Local.model C)) (i := emptyPictures len) hM
    (isPlane_chainPlane hC _) isStacked_roundCell isFilled_roundCell
    (c := fun _ => planeCell isRoundPair_bowl) (b := fun _ => planeCell isRoundPair_rim)
    (s := fun _ => planeCell isRoundPair_strip) (fun g => ?_) (fun g => ?_) (fun g => ?_)
    (fun _ => hu) (fun _ => hi) (p₁ := fun g => boundaryAlong _ ≫ Functor.whiskerLeft _ (s₁ g))
    (p₂ := fun g => boundaryAlong _ ≫ Functor.whiskerLeft _ (s₂ g)) (fun g => ?_) fun g => ?_
  · simp only [e₁, e₂] at key
    exact key
  · exact (emptyPictures_planeCell isRoundPair_bowl (Or.inr (Or.inr (Or.inl (by decide)))) g).trans
      (map_roundCell isRoundPair_column isRoundPair_bowl g _ _ (by decide) (by decide)).symm
  · exact (emptyPictures_planeCell isRoundPair_rim (Or.inr (Or.inr (Or.inl (by decide)))) g).trans
      (map_roundCell isRoundPair_row isRoundPair_rim g _ _ (by decide) (by decide)).symm
  · exact (emptyPictures_planeCell isRoundPair_strip (Or.inr (Or.inl (by decide))) g).trans
      (map_roundCell isRoundPair_row isRoundPair_strip g _ _ (by decide) (by decide)).symm
  · exact (congrArg (fun z => unitBoundary.ι ≫ elementHom z) (e₁ g)).trans
      (boundary_elementHom (hs₁ g))
  · exact (congrArg (fun z => unitBoundary.ι ≫ elementHom z) (e₂ g)).trans
      (boundary_elementHom (hs₂ g))

end Supplements
