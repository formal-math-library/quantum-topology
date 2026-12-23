import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphTriples
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.Triples

/-!
# Restriction of spectral points to the neighbourhoods at a colour

A spectral point over an operation whose output is a colour of the factorisation operad is a map to
a prestack on the points of the curve that count there.  These are the points in the graphs of the
tuple, so the same map is a point of the spectral spaces of the factorisation operad.

## Main definitions and results

* `SatakeTheory.seesPoints_colour`: at a colour the incidences count.
* `SatakeTheory.restrictToColour`: the restriction.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
  LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (supportPoints tupleArrow_ext exists_support_app)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K M : SSet.{u + 1}}

/-- The tuples of the factorisation operad over the algebras. -/
abbrev algebrasAtColours : Over (animatedAlgebras k) :=
  Over.mk (operationTuples.toAlgebras X)

/-- The incidences of the factorisation operad as points of the curve. -/
abbrev incidenceToCurve :
    (Over.map (algebrasAtColours X).hom).obj (operationIncidence X) ⟶ (schemeDeRham X).obj :=
  Over.homMk (operationIncidencePoint X) (operationIncidencePoint_proj X)

/-- The points of the curve of incidences are those of their chains. -/
theorem operationIncidencePoint_curvePoints :
    operationIncidencePoint X ≫ curvePoints X = LanglandsSpectral.incidencePoints X :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

variable {X}

/-- The triples of the factorisation operad at a colour, as triples of Hecke actions of constant
operation. -/
theorem exists_triples_colour (σ : K ⟶ (colourTuples X).left) :
    ∃ J : LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X) ⟶
        LanglandsTheory.SpectralFibration.Triples (σ ≫ colourTuples.toHecke X),
      J ≫ triplePoint _ _ = triplePoint _ _ ∧
      toHomotopy (J ≫ tripleArrow _ _) ≫ (heckeTuples X).hom =
        lift (startOperations (σ ≫ colourTuples.toHecke X) (triplePoint _ _))
          (LanglandsSpectral.tripleAlgebras _) ∧
      J ≫ tripleEnd _ _ ≫ supportPoints X =
        tripleEnd _ _ ≫ LanglandsSpectral.incidencePoints X := by
  obtain ⟨j, h₁, h₂, h₃⟩ := exists_colourTriples X σ
  refine ⟨j ≫ colourTriplesToHecke X σ, ?_, ?_, ?_⟩
  · rw [Category.assoc, alongTriples_point, h₁]
  · rw [Category.assoc, alongTriples_arrow, ← Category.assoc, toHomotopy_comp_ihom_map,
      Category.assoc, (isPullback_colourTuples_toHecke X).w, ← Category.assoc, h₂]
    simpa only [startOperations, Category.assoc] using
      lift_colourBaseToHecke (fst _ _ ≫ triplePoint _ _ ≫ σ)
        (LanglandsSpectral.tripleAlgebras (σ ≫ colourTuples.toOperationTuples X))
  · rw [Category.assoc, ← Category.assoc (colourTriplesToHecke X σ), alongTriples_end,
      Category.assoc]
    exact (congrArg (fun f => j ≫ tripleEnd σ _ ≫ f)
      (colourSupportToHecke_supportPoints X)).trans h₃

/-- **At a colour the incidences count.** -/
theorem seesPoints_colour (σ : K ⟶ (colourTuples X).left) :
    SeesPoints (T := algebrasAtColours X) (incidenceToCurve X) (σ ≫ colourTuples.toHecke X)
      (σ ≫ colourTuples.toOperationTuples X) where
  algebras := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (σ ≫ ·) ((colourTuples.toOperationTuples_toAlgebras X).trans
        (colourTuples.toHecke_toAlgebras X).symm)
  counts r h₀ hr m := by
    obtain ⟨J, h₁, h₂, h₃⟩ := exists_triples_colour σ
    have e : r = J ≫ tripleArrow _ _ := by
      refine tupleArrow_ext (h₀.trans ?_) (hr.trans h₂.symm)
      exact (congrArg (· ≫ σ ≫ colourTuples.toHecke X) h₁.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (J ≫ ·) (triplePoint_comp _ _)).trans (Category.assoc _ _ _).symm))
    obtain ⟨e', he₁, he₂, he₃⟩ := exists_support_app (J ≫ tripleEnd _ _) m
    refine ⟨e', he₁, he₂.trans ?_, he₃.trans ?_⟩
    · refine congrArg
        (fun f => nerveEquiv ((f ≫ LanglandsTheory.SpectralFibration.tupleChains X).app _ m)) ?_
      exact (Category.assoc _ _ _).trans ((congrArg (J ≫ ·) (tripleArrow_comp _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ target _) e.symm)))
    · refine congrArg (fun f => nerveEquiv (f.app _ m)) ((Category.assoc _ _ _).trans (h₃.trans ?_))
      exact congrArg (tripleEnd _ _ ≫ ·) (operationIncidencePoint_curvePoints X).symm

variable (X) (W : Prestack k)

/-- The spectral points over the operations whose output is a colour. -/
abbrev pointsAtColours : SSet.{u + 1} :=
  pullback (nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}))
    (localSystemPoints.toOperation X W)

/-- Their tuples. -/
def tupleAtColour : pointsAtColours X W ⟶ (colourTuples X).left :=
  (isPullback_colourTuples_toHecke X).lift (pullback.snd _ _ ≫ (localSystemPoints X W).hom)
    (lift (pullback.fst _ _) (pullback.snd _ _ ≫ localSystemPoints.toAlgebras X W)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, colourBaseToHecke_fst, lift_fst_assoc]
        exact pullback.condition.symm
      · rw [Category.assoc, Category.assoc, Category.assoc, colourBaseToHecke_snd, lift_snd]
        rfl)

/-- Among Hecke actions they are the given ones. -/
theorem tupleAtColour_toHecke : tupleAtColour X W ≫ colourTuples.toHecke X =
    pullback.snd _ _ ≫ (localSystemPoints X W).hom :=
  IsPullback.lift_fst _ _ _ _

/-- Their operations and algebras are those of the points. -/
theorem tupleAtColour_hom : tupleAtColour X W ≫ (colourTuples X).hom =
    lift (pullback.fst _ _) (pullback.snd _ _ ≫ localSystemPoints.toAlgebras X W) :=
  IsPullback.lift_snd _ _ _ _

/-- **The restriction of spectral points to the neighbourhoods at a colour.** -/
def restrictToColour : pointsAtColours X W ⟶ (representationPoints X W).left :=
  (restrictToGraphs (T := algebrasAtColours X) (seesPoints_colour (tupleAtColour X W))
    (Over.homMk (pullback.snd _ _) (tupleAtColour_toHecke X W).symm)).left

/-- The tuples stay. -/
theorem restrictToColour_hom : restrictToColour X W ≫ (representationPoints X W).hom =
    tupleAtColour X W ≫ colourTuples.toOperationTuples X :=
  Over.w (restrictToGraphs (T := algebrasAtColours X) (seesPoints_colour (tupleAtColour X W)) _)

/-- The operations stay. -/
theorem restrictToColour_toOperation :
    restrictToColour X W ≫ representationPoints.toOperation X W =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toKept _) := by
  rw [representationPoints.toOperation, ← Category.assoc, restrictToColour_hom, Category.assoc,
    reassoc_of% (isPullback_colourTuples_toOperationTuples X).w, ← Category.assoc,
    tupleAtColour_hom, colourBaseToFactorisation_fst, lift_fst_assoc]

/-- The algebras stay. -/
theorem restrictToColour_toAlgebras :
    restrictToColour X W ≫ representationPoints.toAlgebras X W =
      pullback.snd _ _ ≫ localSystemPoints.toAlgebras X W := by
  rw [representationPoints.toAlgebras, ← Category.assoc, restrictToColour_hom, Category.assoc,
    operationTuples.toAlgebras, reassoc_of% (isPullback_colourTuples_toOperationTuples X).w,
    ← Category.assoc, tupleAtColour_hom, colourBaseToFactorisation_snd, lift_snd]

end SatakeTheory

end
