import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphTuples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.LocalSystemFormula

/-!
# Points of representations as spectral points

An operation of colours is one of Hecke actions beside the module without labels, and the points of
representations over it are spectral points.  Over the identity of a Hecke colour the restriction of
such a spectral point to the formal neighbourhood of its tuple is its point of the prestack spread
over the power.

## Main definitions and results

* `SatakeTheory.representationPoints.toSpectral`: points of representations as spectral points.
* `SatakeTheory.restrictToGraphs_toSpectral`: their restriction to the formal neighbourhoods.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
  LanglandsTheory.ModuleLabels
open LanglandsTheory.RanTuples (Labels powerSection powerIncidenceMap spreadRestriction)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points of representations, over the operations beside the module without labels. -/
def besidePoints : (representationPoints X W).left ⟶
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W) :=
  pullback.lift (representationPoints.toOperation X W ≫ nerveMap besideOperation) (𝟙 _) rfl

/-- **The points of representations as spectral points.** -/
def representationPoints.toSpectral :
    (representationPoints X W).left ⟶ (localSystemPoints X W).left :=
  besidePoints X W ≫ representationPointsToLocalSystemPoints X W

/-- The operations are those beside the module without labels. -/
theorem representationPoints.toSpectral_toOperation :
    representationPoints.toSpectral X W ≫ localSystemPoints.toOperation X W =
      representationPoints.toOperation X W ≫
        nerveMap (besideOperation ⋙ KeptOperation.toWhole HeckeActionOperad.algebraEmbedding) := by
  rw [representationPoints.toSpectral, Category.assoc,
    representationPointsToLocalSystemPoints_toOperation]
  exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- The algebras stay. -/
theorem representationPoints.toSpectral_toAlgebras :
    representationPoints.toSpectral X W ≫ localSystemPoints.toAlgebras X W =
      representationPoints.toAlgebras X W := by
  rw [representationPoints.toSpectral, Category.assoc,
    representationPointsToLocalSystemPoints_toAlgebras]
  exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.id_comp _)

/-- Post-composition of a map to a mapping object post-composes its adjunct. -/
theorem adjunctMap_postcomp {S : SSet.{u}} {N V V' T : Over S} (f : T ⟶ mappingFibration N V)
    (g : V ⟶ V') : mappingFibration.adjunctMap (f ≫ mappingFibration.postcomp N g) =
      mappingFibration.adjunctMap f ≫ g.left := by
  have h : f ≫ mappingFibration.postcomp N g =
      mappingFibration.ofAdjunct (mappingFibration.adjunct f ≫ g) := by
    conv_lhs => rw [← mappingFibration.ofAdjunct_adjunct f]
    refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
      ConcreteCategory.hom_ext _ _ fun t ↦ ?_))
    exact congrArg (MappingSimplex.mk _) (Category.assoc _ _ _)
  exact (congrArg mappingFibration.adjunctMap h).trans
    (congrArg CommaMorphism.left (mappingFibration.adjunct_ofAdjunct _))

variable {X W} {n : ℕ} {K : SSet.{u + 1}}

/-- The points of the curve of incidences over the power. -/
theorem powerIncidenceMap_points :
    (powerIncidenceMap X n).left ≫ LanglandsSpectral.incidencePoints X =
      (incidencePoint X (Labels n)).left ≫ curvePoints X := by
  rw [incidencePoint_curvePoints]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (pullback.lift_snd _ _ _)))).trans
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))

variable {τ : K ⟶ (tuplesDeRham X (Labels n)).points} {σ : K ⟶ (colourTuples X).left}
  {q : K ⟶ (heckeTuples X).left}

/-- Over the identity of a Hecke colour the triples of points in the graphs of a tuple are those
over the power. -/
theorem triples_keptTriples (hq : σ ≫ colourTuples.toHecke X = q)
    (hr : σ ≫ colourTuples.toOperationTuples X = τ ≫ powerSection X n)
    (h : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n)) q τ) :
    h.triples ≫ keptTriples σ hq hr =
      mappingFibration.alongTriples (powerSection X n) (powerIncidenceMap X n) τ _ rfl := by
  let a := mappingFibration.alongTriples (powerSection X n) (powerIncidenceMap X n) τ
    (τ ≫ powerSection X n) rfl
  have ha₁ : a ≫ triplePoint _ _ = triplePoint _ _ := LanglandsSpectral.alongTriples_point _ _ _ _ _
  have ha₂ : a ≫ tripleArrow _ _ = tripleArrow _ _ ≫ _ :=
    LanglandsSpectral.alongTriples_arrow _ _ _ _ _
  have ha : toHomotopy (a ≫ tripleArrow _ _) = toHomotopy (tripleArrow _ _) ≫ powerSection X n :=
    (congrArg toHomotopy ha₂).trans (toHomotopy_comp_ihom_map _ _)
  have hc {M : SSet.{u + 1}} (b : M ⟶ (tuplesDeRham X (Labels n)).points) :
      (b ≫ powerSection X n) ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const _ :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
      (LanglandsTheory.RanTuples.powerSection_fst X n)).trans (SSet.comp_const _ _))
  have hp : (h.triples ≫ keptTriples σ hq hr) ≫ triplePoint _ _ = a ≫ triplePoint _ _ := by
    rw [Category.assoc, keptTriples_point, h.triples_point, ha₁]
  refine LanglandsSpectral.triples_hom_ext hp (LanglandsSpectral.tupleArrow_ext ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplePoint_comp _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (triplePoint_comp _ _)).trans (Category.assoc _ _ _).symm)))))
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (keptTriples_constant σ hq hr h.triples (triplePoint τ _ ≫ q ≫ (heckeTuples X).hom ≫
      fst _ _) ?_).trans (Eq.trans ?_ ((congrArg (· ≫ _) ha).trans (hc _)).symm)
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h.triples_arrow).trans
        ((lift_fst _ _).trans ?_))
      exact congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)
    · exact (congrArg (fun t => fst _ _ ≫ _ ≫ t) (hc τ)).trans
        ((congrArg (fst _ _ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) ha).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (LanglandsTheory.RanTuples.powerSection_toAlgebras X n)))).symm
    refine (congrArg (· ≫ _) ((congrArg toHomotopy (Category.assoc _ _ _)).trans
      (toHomotopy_comp _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (h.triples ▷ Δ[1] ≫ ·) (keptTriples_algebras σ hq hr)).trans ?_))
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (toHomotopy_comp _ _).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) h.triples_arrow).trans (lift_snd _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (h.triples ≫ ·)
      (keptTriples_end σ hq hr)).trans (h.triples_end.trans ?_))
    refine (congrArg (tripleEnd τ _ ≫ ·) powerIncidenceMap_points.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ LanglandsSpectral.incidencePoints X)
      (LanglandsSpectral.alongTriples_end _ _ _ _ _).symm).trans (Category.assoc _ _ _))

/-- A point of the prestack spread over the power on the triples over its tuple. -/
theorem adjunctMap_spreadRestriction (b : K ⟶ (representationPoints X W).left)
    (hb : b ≫ (representationPoints X W).hom = τ ≫ powerSection X n) :
    mappingFibration.adjunctMap ((Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _) :
        Over.mk τ ⟶ (Over.pullback (powerSection X n)).obj (representationPoints X W)) ≫
          spreadRestriction X W n) ≫ pullback.fst _ _ =
      mappingFibration.alongTriples (powerSection X n) (powerIncidenceMap X n) τ _ rfl ≫
        representationValue b hb := by
  let A : Over.mk τ ⟶ (Over.pullback (powerSection X n)).obj (representationPoints X W) :=
    Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _)
  have e₁ := (congrArg mappingFibration.adjunctMap (Category.assoc A _ _).symm).trans
    (adjunctMap_postcomp (A ≫ mappingFibration.comap (powerSection X n) (powerIncidenceMap X n) _)
      (LanglandsTheory.RanTuples.powerTargetMap X W n))
  have e₂ := mappingFibration.adjunctMap_comap (N := operationIncidence X)
    (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj) (powerSection X n)
    (powerIncidenceMap X n) A
  have e₃ : (LanglandsTheory.RanTuples.powerTargetMap X W n).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  refine (congrArg (· ≫ pullback.fst _ _) e₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e₃).trans
      ((congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst _ _) e₂).trans ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
    (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).trans ?_))
  have e₄ : mappingFibration.overOld (N := operationIncidence X)
      (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj) (powerSection X n) A =
        Over.homMk b hb := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  exact congrArg (fun t => _ ≫ mappingFibration.adjunctMap t ≫ pullback.fst _ _) e₄

/-- **Over the identity of a Hecke colour the restriction of a point of representations to the
formal neighbourhood of its tuple** is its point of the prestack spread over the power. -/
theorem restrictToGraphs_toSpectral (b : K ⟶ (representationPoints X W).left)
    (hb : b ≫ (representationPoints X W).hom = τ ≫ powerSection X n)
    (hq : (b ≫ representationPoints.toSpectral X W) ≫ (localSystemPoints X W).hom = q)
    (h : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n)) q τ) :
    restrictToGraphs h (Over.homMk (b ≫ representationPoints.toSpectral X W) hq) =
      (Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _) :
        Over.mk τ ⟶ (Over.pullback (powerSection X n)).obj (representationPoints X W)) ≫
          spreadRestriction X W n := by
  let f := b ≫ besidePoints X W
  let A : Over.mk τ ⟶ (Over.pullback (powerSection X n)).obj (representationPoints X W) :=
    Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _)
  have hf : f ≫ pullback.snd _ _ = b :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Category.comp_id _))
  have hw : f ≫ representationPointsToLocalSystemPoints X W =
      b ≫ representationPoints.toSpectral X W := Category.assoc _ _ _
  have hq' : (f ≫ keptPointTuple X W) ≫ colourTuples.toHecke X = q := by
    rw [Category.assoc, ← representationPointsToLocalSystemPoints_hom, ← Category.assoc, hw, hq]
  have hr : (f ≫ keptPointTuple X W) ≫ colourTuples.toOperationTuples X = τ ≫ powerSection X n := by
    rw [Category.assoc, keptPointTuple_toOperationTuples, ← Category.assoc, hf, hb]
  refine hom_ext_adjunctMap_fst ((adjunctMap_restrictToGraphs h _).trans
    ((congrArg (h.triples ≫ ·) (pointValue_representationPoints _ hq' hr f rfl hq hw hb hf)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ representationValue b hb)
        (triples_keptTriples hq' hr h)).trans (adjunctMap_spreadRestriction b hb).symm))))

end SatakeTheory

end
