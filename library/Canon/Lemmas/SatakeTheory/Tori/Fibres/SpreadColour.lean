import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.KeptValues
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SpreadPoints
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RepresentationGraphs
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.Squares

/-!
# Representations at a Hecke colour as spectral points on formal neighbourhoods

A point of the spaces of representations at a Hecke colour with one cluster, which may stand beside
a module with labels, gives a spectral point of the Hecke actions.  Both have the same restriction
to the formal neighbourhood of their tuple.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.labelledColourTuples`: the tuples of points of the curve at a colour.
* `SatakeTheory.spreadPoint_colourPoints`: the restrictions of points.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory.RanTuples AlgebraicGeometry
  SSet.ArrowRetraction LanglandsTheory.ModuleLabels

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
  {K : SSet.{u + 1}} {τ : K ⟶ (tuplesDeRham X (Labels n)).points}

/-- **The restriction of a representation at a Hecke colour** to the formal neighbourhood of its
tuple is that of its spectral point. -/
theorem restrictToGraphs_representationPoints
    (f : K ⟶ pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W)) {b : K ⟶ (representationPoints X W).left}
    (hf : f ≫ pullback.snd _ _ = b) (hb : b ≫ (representationPoints X W).hom = τ ≫ powerSection X n)
    {w : K ⟶ (localSystemPoints X W).left}
    (hw : f ≫ representationPointsToLocalSystemPoints X W = w)
    (h : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n))
      (w ≫ (localSystemPoints X W).hom) τ) :
    (restrictToGraphs h (Over.homMk w rfl)).left =
      pullback.lift b τ hb ≫ (spreadRestriction X W n).left := by
  subst hf hw
  have hq : (f ≫ keptPointTuple X W) ≫ colourTuples.toHecke X =
      (f ≫ representationPointsToLocalSystemPoints X W) ≫ (localSystemPoints X W).hom :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      (representationPointsToLocalSystemPoints_hom X W).symm).trans (Category.assoc _ _ _).symm)
  have hr : (f ≫ keptPointTuple X W) ≫ colourTuples.toOperationTuples X = τ ≫ powerSection X n :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (keptPointTuple_toOperationTuples X W)).trans
      ((Category.assoc _ _ _).symm.trans hb))
  exact congrArg CommaMorphism.left (hom_ext_adjunctMap_fst ((adjunctMap_restrictToGraphs h _).trans
    ((congrArg (h.triples ≫ ·)
      (pointValue_representationPoints _ hq hr f rfl rfl rfl hb rfl)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ representationValue _ hb)
          (triples_keptTriples hq hr h)).trans (adjunctMap_spreadRestriction _ hb).symm)))))

/-- **The dg points of a representation at a Hecke colour** on the formal neighbourhoods of its
tuples are those of its spectral point. -/
theorem spreadPoint_colourPoints [CharZero k] (z : K ⟶ colourPoints X W n)
    (g : K ⟶ pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W)) (hg : g ≫ pullback.snd _ _ = z ≫ pullback.snd _ _)
    {P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    (hP : g ≫ spectralFamily.colourPoints X W = P) (hτ : z ≫ colourPoints.toTuples X W n = τ)
    (h : SeesGraph P τ) : spreadPoint P τ h = z ≫ colourPoints.toDgPoints X W n := by
  subst hP hτ
  let f := g ≫ pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hf : f ≫ pullback.snd _ _ = z ≫ colourPoints.toPoints X W n :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) hg).trans
        (Category.assoc _ _ _))))
  have hb : (z ≫ colourPoints.toPoints X W n) ≫ (representationPoints X W).hom =
      (z ≫ colourPoints.toTuples X W n) ≫ powerSection X n :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
      (colourPoints.toTuples_powerSection X W n).symm).trans (Category.assoc _ _ _).symm)
  have hw : f ≫ representationPointsToLocalSystemPoints X W =
      (g ≫ spectralFamily.colourPoints X W) ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (pullback.lift_fst _ _ _).symm).trans
      (Category.assoc _ _ _).symm)
  refine dgPoints_hom_ext ?_ ?_
  · have h' : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n))
        (((g ≫ spectralFamily.colourPoints X W) ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom)
        (z ≫ colourPoints.toTuples X W n) := by
      rw [Category.assoc]
      exact h
    refine (dgPointFamily_points _ _ _).trans ((restrictToGraphs_left_congr
      (Category.assoc _ _ _).symm rfl h h' _ _ rfl).trans
        ((restrictToGraphs_representationPoints f hf hb hw h').trans (Eq.trans ?_
          ((Category.assoc _ _ _).trans (congrArg (z ≫ ·)
            (colourPoints.toDgPoints_point X W n))).symm)))
    refine Eq.trans ?_ (Category.assoc z (colourPoints.toPower X W n) _)
    refine congrArg (· ≫ (spreadRestriction X W n).left) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (z ≫ ·) (pullback.lift_fst _ _ _))).symm
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))).symm
  · rw [spreadPoint_algebra, Category.assoc z, colourPoints.toDgPoints_algebra]
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) hg).trans
        (Category.assoc _ _ _))))

section Labelled

variable (X) {ι : Type u} {κ : ColourOperation.{u + 1}}
  (hκ : ∀ i j, (outputSlot κ.whole').SameCluster i j) (e : Fin (outputSlot κ.whole').labels → ι)

/-- Tuples of points with labels, as tuples over an operation with a colour as output. -/
def labelledColourFunctor :
    (tupleFunctor X ι).Elements ⥤ (colourToHecke ⋙ heckeTupleFunctor X).Elements where
  obj x := ⟨(κ, x.1), ((labelledTupleFunctor X hκ e).obj x).2⟩
  map f := ⟨(𝟙 _, f.1), ((labelledTupleFunctor X hκ e).map f).2⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- **The tuples of points of the curve as tuples at a colour**, read at its labels. -/
def labelledColourTuples : (tuplesDeRham X ι).points ⟶ (colourTuples X).left :=
  pullback.lift (lift (SSet.const (nerveEquiv.symm κ)) (tuplesDeRham X ι).proj)
    (pullback.snd _ _ ≫ nerveMap (labelledColourFunctor X hκ e))
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun c => Functor.prod' _ c) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := animatedAlgebras.reducedPiZero k)
          (g := nerveMap (CategoryOfElements.π (tupleFunctor X ι)))) d) z)))

/-- Among the tuples of Hecke actions they are those read at the labels of the output. -/
theorem labelledColourTuples_toHecke :
    labelledColourTuples X hκ e ≫ colourTuples.toHecke X = labelledTuples X hκ e := by
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm))

end Labelled

section Beside

variable (n) (s : ℕ)

/-- A Hecke colour beside the module with labels, as an operation of the colours. -/
abbrev colourBesideModule : ColourOperation.{u + 1} :=
  LanglandsTheory.keptOperationAt HeckeActionOperad.algebraEmbedding
    (ComposableArrows.mk₀ (ModuleFibre.withModule.{u + 1} (wholeObj n) s)) (0 : Fin 1)

/-- Its labels are those of the colour. -/
abbrev colourLabels : Fin (outputSlot (colourBesideModule.{u} n s).whole').labels ≃ Labels.{u} n :=
  (colourBesideModule.{u} n s).labelEquiv.trans Equiv.ulift.symm

variable {s} (hκ : ∀ i j, (outputSlot (colourBesideModule.{u} n s).whole').SameCluster i j)

variable (X) in
/-- Read at its labels, the tuples of the power are those of the factorisation operad. -/
theorem labelledColourTuples_toOperationTuples :
    labelledColourTuples X hκ (colourLabels n s) ≫ colourTuples.toOperationTuples X =
      powerSection X n := by
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm))

variable {n}
  {z : LanglandsSpectral.operationPoints (pullback.fst (representationPoints.toAlgebras X W)
    (toAnimated k) ≫ representationPoints.toOperation X W) (colourBesideModule.{u} n s).kept ⟶
      colourPoints X W n} (hz : z ≫ pullback.snd _ _ = pullback.snd _ _)

include hz in
/-- The tuples of the points at the colour. -/
theorem keptPointsAt_operationTuple :
    LanglandsTheory.keptPointsAt HeckeActionOperad.algebraEmbedding (spectralFamily.colourPoints X W)
        (spectralFamily.colourPoints_toOperation X W) (colourBesideModule.{u} n s) ≫
        operationTuple X W hκ (colourLabels n s) =
      z ≫ colourPoints.toTuples X W n := by
  have := mono_labelledTuples X hκ (colourLabels n s)
  refine (cancel_mono (labelledTuples X hκ (colourLabels n s))).1 ?_
  rw [Category.assoc, operationTuple_labelledTuples, Category.assoc,
    ← labelledColourTuples_toHecke]
  let g := LanglandsTheory.toKeptPoints (ω' := pullback.fst (representationPoints.toAlgebras X W)
    (toAnimated k) ≫ representationPoints.toOperation X W) HeckeActionOperad.algebraEmbedding
    (colourBesideModule.{u} n s)
  let f := g ≫ pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hf₁ : f ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (colourBesideModule.{u} n s)) :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (SSet.comp_const _ _)))
  have hf₂ : f ≫ pullback.snd _ _ = z ≫ colourPoints.toPoints X W n :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
        ((pullback.lift_snd _ _ _).trans hz.symm)).trans (Category.assoc _ _ _))))
  have e : f ≫ keptPointTuple X W =
      z ≫ colourPoints.toTuples X W n ≫ labelledColourTuples X hκ (colourLabels n s) := by
    refine (isPullback_colourTuples_toOperationTuples X).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
        (keptPointTuple_toOperationTuples X W)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (representationPoints X W).hom) hf₂).trans ((Category.assoc _ _ _).trans
            ((congrArg (z ≫ ·) (colourPoints.toTuples_powerSection X W n).symm).trans
              (Eq.trans ?_ (Category.assoc _ _ _).symm))))))
      exact congrArg (z ≫ ·) ((congrArg (colourPoints.toTuples X W n ≫ ·)
        (labelledColourTuples_toOperationTuples X n hκ).symm).trans (Category.assoc _ _ _).symm)
    · refine ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (pullback.lift_fst _ _ _))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (colourPoints.toTuples X W n ≫ ·) (pullback.lift_fst _ _ _))))).symm)
      refine (comp_lift _ _ _).trans (Eq.trans ?_ ((congrArg (z ≫ ·) (comp_lift _ _ _)).trans
        (comp_lift _ _ _)).symm)
      refine congrArg₂ lift (hf₁.trans ((congrArg (z ≫ ·) (SSet.comp_const _ _)).trans
        (SSet.comp_const _ _)).symm) ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ representationPoints.toAlgebras X W) hf₂).trans ((Category.assoc _ _ _).trans ?_))
      exact congrArg (z ≫ ·) ((colourPoints.toPoints_toAlgebras X W n).trans
        (colourPoints.toTuples_proj X W n).symm)
  have hα : spectralFamily.colourPoints X W ≫ dgPointTuples X W =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
        (pullback.condition.trans (Category.assoc _ _ _).symm) ≫ keptPointTuple X W ≫
          colourTuples.toHecke X :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (localSystemPoints X W).hom)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (representationPointsToLocalSystemPoints_hom X W))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPointTuples X W)
    (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) hα).trans ?_)))
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ colourTuples.toHecke X) e).trans ?_))
  simp only [Category.assoc]

variable [CharZero k]

include hz in
/-- **The points at a Hecke colour beside a module** as dg points of the spread prestack. -/
theorem keptPointsAt_spreadTuples
    (hs : LanglandsTheory.SpectralFibration.SeesGraphs
      (outputSlot (colourBesideModule.{u} n s).whole')) :
    LanglandsTheory.keptPointsAt HeckeActionOperad.algebraEmbedding (spectralFamily.colourPoints X W)
        (spectralFamily.colourPoints_toOperation X W) (colourBesideModule.{u} n s) ≫
        spreadTuples X W hκ hs (colourLabels n s) =
      z ≫ colourPoints.toDgPoints X W n := by
  let c := LanglandsTheory.keptPointsAt HeckeActionOperad.algebraEmbedding
    (spectralFamily.colourPoints X W) (spectralFamily.colourPoints_toOperation X W)
    (colourBesideModule.{u} n s)
  have h := (seesGraph_operationTuple X W hκ hs (colourLabels n s)).comp c
  have h' : SeesGraph (c ≫ pullback.snd _ _) (c ≫ operationTuple X W hκ (colourLabels n s)) := by
    rw [SeesGraph, Category.assoc]
    exact h
  exact (spreadPoint_comp _ _ (seesGraph_operationTuple X W hκ hs _) c h').symm.trans
    (spreadPoint_colourPoints z (LanglandsTheory.toKeptPoints HeckeActionOperad.algebraEmbedding
      (colourBesideModule.{u} n s)) ((pullback.lift_snd _ _ _).trans hz.symm)
        (pullback.lift_snd _ _ _).symm (keptPointsAt_operationTuple hκ hz).symm h')

end Beside

end SatakeTheory

end
