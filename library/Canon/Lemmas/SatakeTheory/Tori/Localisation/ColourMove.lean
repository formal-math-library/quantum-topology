import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourRestriction
import Canon.Lemmas.SatakeTheory.Tori.Scalars.LocalSystemFormula

/-!
# Spectral points restricted to a colour and seen there again

A spectral point over an operation whose output is a colour restricts to the spectral spaces of the
factorisation operad, and these are spectral spaces of Hecke actions.  The composite forgets the
change of operation.

## Main results

* `SatakeTheory.isMove_restrictToColour`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
  LanglandsTheory.ModuleLabels

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K M : SSet.{u + 1}}

/-- From triples of Hecke actions at a colour to those of the factorisation operad and back. -/
theorem isTransfer_colour (σ : K ⟶ (colourTuples X).left) :
    IsTransfer (keptTriples σ rfl rfl ≫ (seesPoints_colour σ).triples) := by
  let h := seesPoints_colour σ
  let q := σ ≫ colourTuples.toHecke X
  have hp := keptTriples_point σ rfl rfl
  have e : toHomotopy ((keptTriples σ rfl rfl ≫ h.triples) ≫ tripleArrow q (heckeSupport X).hom) ≫
      (heckeTuples X).hom = lift (startOperations q (triplePoint q (heckeSupport X).hom))
        (LanglandsTheory.SpectralFibration.tripleAlgebras q) := by
    rw [Category.assoc, toHomotopy_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) h.triples_arrow).trans ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_))
    · refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ σ ≫ colourTuples.toHecke X) hp)))
    · rw [← keptTriples_algebras σ rfl rfl, toHomotopy_comp, Category.assoc]
      rfl
  refine ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.triples_point).trans hp), ?_, ?_,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.triples_end).trans ?_)⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) e).trans (lift_fst _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) e).trans (lift_snd _ _))
  · refine (congrArg (fun f => keptTriples σ rfl rfl ≫ tripleEnd _ _ ≫ f)
      (operationIncidencePoint_curvePoints X)).trans ?_
    exact keptTriples_end σ rfl rfl

/-- Families of spectral points with maps of triples that forget the change of operation. -/
theorem IsMove.of_transfer {W : Prestack k} {q q' : K ⟶ (heckeTuples X).left}
    {w w' : K ⟶ (localSystemPoints X W).left} (h : w ≫ (localSystemPoints X W).hom = q)
    (h' : w' ≫ (localSystemPoints X W).hom = q')
    {G : LanglandsTheory.SpectralFibration.Triples q' ⟶ LanglandsTheory.SpectralFibration.Triples q}
    (hG : IsTransfer G) (e : pointValue w' h' = G ≫ pointValue w h) : IsMove w w' := by
  subst h h'
  exact ⟨G, hG, e⟩

variable (X) (W : Prestack k)

/-- The restriction of spectral points to a colour, with their operations. -/
abbrev keptAtColour : pointsAtColours X W ⟶
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W) :=
  pullback.lift (pullback.fst _ _) (restrictToColour X W) (restrictToColour_toOperation X W).symm

/-- Its tuples at the colour are the given ones. -/
theorem keptAtColour_tuple : keptAtColour X W ≫ keptPointTuple X W = tupleAtColour X W := by
  refine (isPullback_colourTuples_toOperationTuples X).hom_ext ?_ ?_
  · rw [Category.assoc, keptPointTuple_toOperationTuples, pullback.lift_snd_assoc,
      restrictToColour_hom]
  · rw [tupleAtColour_hom]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (comp_lift _ _ _).trans (congrArg₂ lift (pullback.lift_fst _ _ _) ?_)
    rw [pullback.lift_snd_assoc, restrictToColour_toAlgebras]

/-- **A spectral point restricted to a colour and seen there again is the given one without its
change of operation.** -/
theorem isMove_restrictToColour :
    IsMove (pullback.snd _ _ : pointsAtColours X W ⟶ (localSystemPoints X W).left)
      (keptAtColour X W ≫ representationPointsToLocalSystemPoints X W) := by
  let σ := tupleAtColour X W
  have hσ := keptAtColour_tuple X W
  have hw : (keptAtColour X W ≫ representationPointsToLocalSystemPoints X W) ≫
      (localSystemPoints X W).hom = σ ≫ colourTuples.toHecke X := by
    rw [Category.assoc, representationPointsToLocalSystemPoints_hom, ← Category.assoc, hσ]
  have key := pointValue_representationPoints σ rfl rfl (keptAtColour X W) hσ hw rfl
    (restrictToColour_hom X W) (pullback.lift_snd _ _ _)
  refine IsMove.of_transfer (tupleAtColour_toHecke X W).symm hw (isTransfer_colour σ)
    (key.trans ?_)
  refine Eq.trans (congrArg (keptTriples σ rfl rfl ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact adjunctMap_restrictToGraphs (T := algebrasAtColours X) (seesPoints_colour σ)
    (Over.homMk (pullback.snd _ _) (tupleAtColour_toHecke X W).symm)

end SatakeTheory

end
