import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.LabelledPoints

/-!
# Restrictions of local systems, seen at colours

A local system on the curve restricts to the formal neighbourhood of a tuple of points.  At an
operation whose output is a colour with labels in this tuple, the restriction is a spectral point.
It is the given local system, moved to the tuple of the output.

## Main results

* `SatakeTheory.spreadValue_restrictToTuple`: the restrictions, on triples.
* `SatakeTheory.isMove_labelledPoint`: they are moved from the local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
  LanglandsTheory.ModuleLabels SatakeTheory.CoarseFunctor.LabelledOperation
  LanglandsStatement.HeckeActionOperad
open SatakeTheory.CoarseFunctor (LabelledOperation)
open LanglandsTheory.RanTuples (Labels powerIncidenceSection)
open LanglandsTheory.SpectralFibration (supportPoints)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
  {K : SSet.{u + 1}} {w : K ⟶ (localSystemPoints X W).left}
  (hw : HasModuleOutput (w ≫ (localSystemPoints X W).hom))
  {y : K ⟶ (localSystemsWithTuples X W (Labels.{u} n)).points}
  (hy : y ≫ pullback.fst _ _ = (restrictToCurve hw (Over.homMk w rfl)).left)

include hy in
/-- The algebras of local systems with tuples. -/
theorem algebras_of_restrictToCurve :
    (y ≫ pullback.snd _ _) ≫ (tuplesDeRham X (Labels.{u} n)).proj =
      (w ≫ (localSystemPoints X W).hom) ≫ heckeTuples.toAlgebras X := by
  refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) pullback.condition.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (localSystems X W).proj) hy).trans
    (Over.w (restrictToCurve hw (Over.homMk w rfl))))

omit hy in
/-- The tuples of restrictions. -/
theorem restrictToTuple_points_spreadProj
    (y : K ⟶ (localSystemsWithTuples X W (Labels.{u} n)).points) :
    (y ≫ Prestack.Hom.points (restrictToTuple X W (Labels.{u} n))) ≫
      Prestack.Hom.points (spreadProj X W _) = y ≫ pullback.snd _ _ :=
  (Category.assoc _ _ _).trans (congrArg (y ≫ ·) (Over.w (mappingFibration.comap
    (tuplesDeRham X (Labels.{u} n)).proj (incidencePoint X (Labels.{u} n)) W.obj)))

include hy in
/-- The restriction of a local system to the neighbourhoods of tuples, on triples. -/
theorem spreadValue_restrictToTuple {τ : K ⟶ (tuplesDeRham X (Labels.{u} n)).points}
    (hτ : (y ≫ Prestack.Hom.points (restrictToTuple X W (Labels.{u} n))) ≫
      Prestack.Hom.points (spreadProj X W _) = τ)
    (h : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n))
      (w ≫ (localSystemPoints X W).hom) τ) :
    spreadValue _ hτ = h.triples ≫ pointValue w rfl := by
  subst hτ
  have e := comap_eq_restrictToGraphs hw h (Over.homMk w rfl)
    (Over.homMk y (restrictToTuple_points_spreadProj y).symm) hy
  refine Eq.trans ?_ (adjunctMap_restrictToGraphs h (Over.homMk w rfl))
  exact congrArg (fun f => mappingFibration.adjunctMap f ≫ pullback.fst _ _) e

include hy in
/-- **The restriction of a local system**, seen at a colour, is moved from the local system. -/
theorem isMove_labelledPoint (c : K ⟶ nerve (LabelledOperation.{u} n))
    {z : K ⟶ pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W)}
    (hz : z ≫ pullback.snd _ _ =
      labelledPoint c (y ≫ Prestack.Hom.points (restrictToTuple X W (Labels.{u} n)))) :
    IsMove w (z ≫ representationPointsToLocalSystemPoints X W) := by
  have hp := restrictToTuple_points_spreadProj y
  have h : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n))
      (w ≫ (localSystemPoints X W).hom) (y ≫ pullback.snd _ _) :=
    seesPoints_of_module hw (algebras_of_restrictToCurve hw hy)
  let σ := z ≫ keptPointTuple X W
  have hq : σ ≫ colourTuples.toHecke X =
      (z ≫ representationPointsToLocalSystemPoints X W) ≫ (localSystemPoints X W).hom := by
    rw [Category.assoc, Category.assoc, representationPointsToLocalSystemPoints_hom]
  let r := lift c (y ≫ pullback.snd _ _) ≫ tuples n X
  have hb := labelledPoint_hom_eq c _ hp rfl (q := r)
  have hr : σ ≫ colourTuples.toOperationTuples X = r := by
    rw [Category.assoc, keptPointTuple_toOperationTuples, ← Category.assoc, hz, hb]
  have e := pointValue_representationPoints σ hq hr z rfl rfl rfl hb hz
  let F := keptTriples σ hq hr ≫ labelTriples c _ rfl
  have hF : F ≫ triplePoint _ _ = triplePoint _ _ := (Category.assoc _ _ _).trans
    ((congrArg (keptTriples σ hq hr ≫ ·) (labelTriples_point c _ rfl)).trans
      (keptTriples_point σ hq hr))
  have hF' : toHomotopy (F ≫ tripleArrow _ _) ≫ (tuplesDeRham X (Labels.{u} n)).proj =
      LanglandsTheory.SpectralFibration.tripleAlgebras _ := by
    refine (congrArg (toHomotopy · ≫ _) (Category.assoc _ _ _)).trans
      ((congrArg (· ≫ _) (toHomotopy_comp _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (labelTriples_algebras c _ rfl)).trans ?_)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toHomotopy_comp _ _).symm).trans
      (keptTriples_algebras σ hq hr))
  have ha : toHomotopy ((F ≫ h.triples) ≫ tripleArrow _ _) =
      F ▷ Δ[1] ≫ toHomotopy (h.triples ≫ tripleArrow _ _) :=
    (congrArg toHomotopy (Category.assoc _ _ _)).trans (toHomotopy_comp _ _)
  refine ⟨F ≫ h.triples, ⟨?_, ?_, ?_, ?_⟩, e.trans ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) h.triples_point).trans hF)
  · refine (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) ha).trans ((Category.assoc _ _ _).trans
      ((congrArg (F ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst _ _) h.triples_arrow).trans (lift_fst _ _)))).trans ?_))
    refine (whiskerRight_fst_assoc F _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    rw [← hF]
    simp only [Category.assoc]
  · refine (congrArg (· ≫ (heckeTuples X).hom ≫ snd _ _) ha).trans ((Category.assoc _ _ _).trans
      ((congrArg (F ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) h.triples_arrow).trans (lift_snd _ _)))).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (toHomotopy_comp F _).symm).trans hF'
  · refine (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (h.triples_end.trans (congrArg
      (tripleEnd _ _ ≫ ·) powerIncidenceMap_points.symm))).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (keptTriples σ hq hr ≫ ·) (labelTriples_end c _ rfl)).trans
      (keptTriples_end σ hq hr)
  · exact (congrArg (keptTriples σ hq hr ≫ ·) ((representationValue_labelledPoint c _ hp rfl).trans
      (congrArg (labelTriples c _ rfl ≫ ·) (spreadValue_restrictToTuple hw hy hp h)))).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Category.assoc _ _ _).symm)))

end SatakeTheory

end
