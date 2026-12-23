import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ColourTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.LabelledPoints
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadColour

/-!
# Finite subsets of points at operations with labels

A point of a prestack spread over a power of the curve gives points of representations at the
operations with labels in this power.  When their spectral points extend to the formal neighbourhood
of the whole tuple, they give the point back there.  At the diagonals over a set of labels all
labels occur, and the points have the finite subset of the whole tuple.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.LabelledOperation.spreadPoint_points`: the points on the formal
  neighbourhood of the whole tuple.
* `SatakeTheory.CoarseFunctor.LabelledOperation.overPoints`: the points at the diagonals over a set of
  labels, with their finite subsets in `LabelledOperation.overPoints_toRan`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry SSet.ArrowRetraction
open LanglandsTheory.RanTuples (Labels powerIncidenceSection powerIncidenceMap)
open LanglandsSpectral (Triples tripleAlgebras incidencePoints spreadRange)
open FurtherNotions (LabelSet)

noncomputable section

namespace SatakeTheory.CoarseFunctor.LabelledOperation

variable {k : Type u} [Field k] {n : ℕ} {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}} (c : K ⟶ nerve (LabelledOperation.{u} n))
  (y : K ⟶ (Prestack.dgPoints (spreadPrestack X W (Labels n)) : SSet.{u + 1}))

/-- The tuples of the dg points of the spread prestack. -/
abbrev tupleOf : K ⟶ (tuplesDeRham X (Labels n)).points :=
  (y ≫ Prestack.dgPoints.point _) ≫ Prestack.Hom.points (spreadProj X W (Labels n))

/-- Over operations with labels the triples of points in the graphs of a tuple are those over the
power. -/
theorem triples_powerTriples {τ : K ⟶ (tuplesDeRham X (Labels n)).points}
    {σ : K ⟶ (colourTuples X).left} {q : K ⟶ (heckeTuples X).left}
    {r : K ⟶ (operationTuples X).left}
    (hq : σ ≫ colourTuples.toHecke X = q) (hr : σ ≫ colourTuples.toOperationTuples X = r)
    (h : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n)) q τ)
    {P : Triples r ⟶ PowerTriples τ} (h₁ : P ≫ triplePoint τ _ = triplePoint r _)
    (h₂ : toHomotopy (P ≫ tripleArrow τ _) ≫ (tuplesDeRham X (Labels n)).proj = tripleAlgebras r)
    (h₃ : P ≫ tripleEnd τ _ ≫ powerIncidenceSection X n ≫ incidencePoints X =
      tripleEnd r _ ≫ incidencePoints X) :
    (h.triples ≫ keptTriples σ hq hr) ≫ P = 𝟙 _ := by
  let a := h.triples ≫ keptTriples σ hq hr
  refine powerTriples_hom_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, h₁, keptTriples_point, h.triples_point, Category.id_comp]
  · have e : toHomotopy (a ≫ tripleArrow r _) ≫
        (operationTuples X).hom ≫ snd _ _ =
          toHomotopy (tripleArrow τ _) ≫ (tuplesDeRham X (Labels n)).proj := by
      refine (congrArg (· ≫ _) ((congrArg toHomotopy (Category.assoc _ _ _)).trans
        (toHomotopy_comp _ _))).trans ((Category.assoc _ _ _).trans
          ((congrArg (h.triples ▷ Δ[1] ≫ ·) (keptTriples_algebras σ hq hr)).trans ?_))
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (toHomotopy_comp _ _).symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) h.triples_arrow).trans (lift_snd _ _))
    rw [Category.id_comp, ← e]
    refine (congrArg (· ≫ _) ((congrArg toHomotopy (Category.assoc a P _)).trans
      (toHomotopy_comp a _))).trans ((Category.assoc _ _ _).trans ((congrArg (a ▷ Δ[1] ≫ ·)
        h₂).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (toHomotopy_comp a _).symm))))
  · rw [Category.id_comp, Category.assoc, Category.assoc, h₃, keptTriples_end, h.triples_end]
    exact congrArg (tripleEnd τ _ ≫ ·) powerIncidenceMap_points.symm

/-- The tuples of the points at an operation with labels. -/
theorem lift_points_hom : (lift c y ≫ points n X W ≫ pullback.fst _ _) ≫
    (representationPoints X W).hom = lift c (tupleOf y) ≫ tuples n X :=
  (congrArg (· ≫ _) (lift_points c y)).trans (labelledPoint_hom _ _)

/-- The restriction of the spectral points of these points to the graphs of the tuples. -/
theorem restrictToGraphs_points {q : K ⟶ (heckeTuples X).left}
    (hq : ((lift c y ≫ points n X W ≫ pullback.fst _ _) ≫ representationPoints.toSpectral X W) ≫
      (localSystemPoints X W).hom = q)
    (h : SeesPoints (T := (tuplesDeRham X (Labels n)).obj) (incidencePoint X (Labels n)) q
      (tupleOf y)) :
    (restrictToGraphs h (Over.homMk _ hq)).left =
      y ≫ Prestack.dgPoints.point (spreadPrestack X W (Labels n)) := by
  let g : Over.mk (tupleOf y) ⟶ mappingFibration (incidenceDeRham X (Labels n))
      ((Over.pullback (tuplesDeRham X (Labels n)).obj.hom).obj W.obj) :=
    Over.homMk (y ≫ Prestack.dgPoints.point (spreadPrestack X W (Labels n))) rfl
  let b := lift c y ≫ points n X W ≫ pullback.fst _ _
  have hb : b ≫ (representationPoints X W).hom = lift c (tupleOf y) ≫ tuples n X :=
    lift_points_hom c y
  let f := b ≫ besidePoints X W
  have hf : f ≫ pullback.snd _ _ = b :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Category.comp_id _))
  have hw : f ≫ representationPointsToLocalSystemPoints X W =
      b ≫ representationPoints.toSpectral X W := Category.assoc _ _ _
  have hq' : (f ≫ keptPointTuple X W) ≫ colourTuples.toHecke X = q := by
    rw [Category.assoc, ← representationPointsToLocalSystemPoints_hom, ← Category.assoc, hw, hq]
  have hr : (f ≫ keptPointTuple X W) ≫ colourTuples.toOperationTuples X =
      lift c (tupleOf y) ≫ tuples n X := by
    rw [Category.assoc, keptPointTuple_toOperationTuples, ← Category.assoc, hf, hb]
  obtain ⟨P, h₁, h₂, h₃⟩ := exists_powerTriples c (tupleOf y) rfl
  exact congrArg CommaMorphism.left (hom_ext_adjunctMap_fst (b := g)
    ((adjunctMap_restrictToGraphs h _).trans ((congrArg (h.triples ≫ ·)
      (pointValue_representationPoints _ hq' hr f rfl hq hw hb hf)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (_ ≫ ·)
          (representationValue_points c y rfl rfl hb h₁ h₂ h₃)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spreadValue _ rfl)
              (triples_powerTriples hq' hr h h₁ h₂ h₃)).trans (Category.id_comp _))))))))

/-- The dg algebras of the spectral points. -/
theorem spectralPoint_points_algebra :
    (lift c y ≫ points n X W ≫ spectralPoint X W) ≫ pullback.snd _ _ =
      y ≫ Prestack.dgPoints.algebra _ := by
  rw [Category.assoc, Category.assoc, spectralPoint_algebras, points_algebra, lift_snd_assoc]

/-- **On the formal neighbourhood of the whole tuple** these points are the given ones. -/
theorem spreadPoint_points (h : SeesGraph (lift c y ≫ points n X W ≫ spectralPoint X W)
    (tupleOf y)) : spreadPoint _ _ h = y := by
  have hw : (lift c y ≫ points n X W ≫ spectralPoint X W) ≫ pullback.fst _ _ =
      (lift c y ≫ points n X W ≫ pullback.fst _ _) ≫ representationPoints.toSpectral X W := by
    have e : spectralPoint X W ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ representationPoints.toSpectral X W := pullback.lift_fst _ _ _
    simp only [Category.assoc, e]
  have hq : ((lift c y ≫ points n X W ≫ pullback.fst _ _) ≫ representationPoints.toSpectral X W) ≫
      (localSystemPoints X W).hom = (lift c y ≫ points n X W ≫ spectralPoint X W) ≫
        dgPointTuples X W := by
    rw [← hw, Category.assoc]
  refine dgPoints_hom_ext ?_ ?_
  · refine (dgPointFamily_points _ _ _).trans ((restrictToGraphs_left_congr rfl rfl h h _
      (Over.homMk _ hq) hw).trans ?_)
    exact restrictToGraphs_points c y hq h
  · exact (spreadPoint_algebra _ _ _).trans (spectralPoint_points_algebra c y)

section Vertices

variable (ℓ : LabelledOperation.{u} n)

/-- Its operation beside the module without labels. -/
abbrev beside : ColourOperation.{u + 1} := besideOperation.obj ℓ.operation

/-- The labels beside the module. -/
def besideLabel (i : Fin (outputSlot ℓ.beside.whole').labels) : Labels.{u} n :=
  ⟨ℓ.label (ℓ.beside.labelEquiv i)⟩

/-- Beside the module the labels form one cluster. -/
theorem sameCluster_beside (i j : Fin (outputSlot ℓ.beside.whole').labels) :
    (outputSlot ℓ.beside.whole').SameCluster i j :=
  sameCluster_besideModule ℓ.cluster i j

variable (X) in
/-- Read at these labels, the tuples of the power are those at the operation. -/
theorem labelledColourTuples_tuples :
    labelledColourTuples X ℓ.sameCluster_beside ℓ.besideLabel ≫ colourTuples.toOperationTuples X =
      lift (SSet.const (nerveEquiv.symm ℓ)) (𝟙 _) ≫ tuples n X := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (tuples_hom n X))).symm)))
    refine Eq.trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) (lift_map _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((lift_fst_assoc _ _ _).trans (Eq.trans ?_ (lift_fst _ _).symm)))
      rfl
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((lift_snd _ _).trans ((lift_snd _ _).trans (Category.id_comp _)).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (tuples_chains n X))).symm)))
    rfl

variable {ℓ c}

/-- **Over one operation** the tuples of the spectral points are those of the points, read at the
labels. -/
theorem spectralPoint_points_tuples (hc : c = SSet.const (nerveEquiv.symm ℓ)) :
    (lift c y ≫ points n X W ≫ spectralPoint X W) ≫ dgPointTuples X W =
      tupleOf y ≫ labelledTuples X ℓ.sameCluster_beside ℓ.besideLabel := by
  let b := lift c y ≫ points n X W ≫ pullback.fst _ _
  let f := b ≫ besidePoints X W
  have hb : b ≫ (representationPoints X W).hom = lift c (tupleOf y) ≫ tuples n X :=
    lift_points_hom c y
  have ht : lift c (tupleOf y) = tupleOf y ≫ lift (SSet.const (nerveEquiv.symm ℓ)) (𝟙 _) :=
    Eq.symm ((comp_lift _ _ _).trans (congrArg₂ lift ((SSet.comp_const _ _).trans hc.symm)
      (Category.comp_id _)))
  have hh : b ≫ (representationPoints X W).hom ≫ (operationTuples X).hom =
      lift (c ≫ nerveMap (forget n)) (tupleOf y ≫ (tuplesDeRham X (Labels n)).proj) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuples_hom n X)).trans ?_)))
    exact lift_map _ _ _ _
  have hf₂ : f ≫ pullback.snd _ _ = b :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Category.comp_id _))
  have hf₁ : f ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm ℓ.beside) := by
    refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap besideOperation)
      (show b ≫ representationPoints.toOperation X W = c ≫ nerveMap (forget n) from ?_)).trans ?_)
    · exact (congrArg (b ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst _ _) hh).trans (lift_fst _ _)))
    · rw [hc]
      exact (congrArg (· ≫ _) (SSet.const_comp _ _)).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have e : f ≫ keptPointTuple X W =
      tupleOf y ≫ labelledColourTuples X ℓ.sameCluster_beside ℓ.besideLabel := by
    refine (isPullback_colourTuples_toOperationTuples X).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
        (keptPointTuple_toOperationTuples X W)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (representationPoints X W).hom) hf₂).trans (hb.trans ?_))))
      exact (congrArg (· ≫ tuples n X) ht).trans ((Category.assoc _ _ _).trans
        ((congrArg (tupleOf y ≫ ·) (labelledColourTuples_tuples X ℓ).symm).trans
          (Category.assoc _ _ _).symm))
    · refine ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (pullback.lift_fst _ _ _))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (tupleOf y ≫ ·) (pullback.lift_fst _ _ _))).symm)
      refine (comp_lift _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
      refine congrArg₂ lift (hf₁.trans (SSet.comp_const _ _).symm) ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ representationPoints.toAlgebras X W) hf₂).trans ?_)
      exact (congrArg (b ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) hh).trans (lift_snd _ _)))
  have hs : spectralPoint X W ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ representationPoints.toSpectral X W := pullback.lift_fst _ _ _
  have ht' : (lift c y ≫ points n X W ≫ spectralPoint X W) ≫ dgPointTuples X W =
      (f ≫ keptPointTuple X W) ≫ colourTuples.toHecke X := by
    rw [Category.assoc f, ← representationPointsToLocalSystemPoints_hom]
    simp only [Category.assoc, reassoc_of% hs, f, b]
    rfl
  rw [ht', e, Category.assoc, labelledColourTuples_toHecke]

end Vertices

variable (X W) (I : LabelSet.{u})

/-- The diagonals between sets of labels over a given one, as operations with labels. -/
def ofOver : InfinityCat.Operation ((Over.forget I ⋙ LabelSet.toColour) ⋙
    FactorisationOperad.toFinPtd) ⥤ LabelledOperation.{u} I.last where
  obj ρ := ⟨(InfinityCat.Operation.along _ _).obj ρ, ρ.tgt.hom.1, fun _ _ => trivial⟩
  map {ρ ρ'} f := ⟨(InfinityCat.Operation.along _ _).map f, fun i =>
    congrArg (fun h : ρ'.tgt.left ⟶ I => h.1 i) (Over.w f.post)⟩

/-- The points of the spread prestack at these operations. -/
def overPoints : nerve (InfinityCat.Operation ((Over.forget I ⋙ LabelSet.toColour) ⋙
      FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints (spreadPrestack X W (Labels I.last)) : SSet.{u + 1}) ⟶
      imagePoints (Over.forget I ⋙ LabelSet.toColour) (colourOperations X W) :=
  pullback.lift (fst _ _) (nerveMap (ofOver I) ▷ _ ≫ points I.last X W)
    (Eq.symm ((Category.assoc _ _ _).trans ((congrArg (nerveMap (ofOver I) ▷ _ ≫ ·)
      (points_toOperation I.last X W)).trans
        (whiskerRight_fst_assoc (nerveMap (ofOver I)) _ (nerveMap (forget I.last))))))

variable {I}

/-- All labels occur. -/
theorem surjective_besideLabel (ρ : InfinityCat.Operation ((Over.forget I ⋙ LabelSet.toColour) ⋙
    FactorisationOperad.toFinPtd)) :
    Function.Surjective ((ofOver I).obj ρ).besideLabel := fun i => by
  obtain ⟨j, hj⟩ := ρ.tgt.hom.2 i.down
  refine ⟨((ofOver I).obj ρ).beside.labelEquiv.symm j, ULift.ext _ _ ?_⟩
  exact (congrArg ρ.tgt.hom.1 (((ofOver I).obj ρ).beside.labelEquiv.apply_symm_apply j)).trans hj

section

variable {X W} (c : K ⟶ nerve (InfinityCat.Operation ((Over.forget I ⋙ LabelSet.toColour) ⋙
    FactorisationOperad.toFinPtd)))
  (y : K ⟶ (Prestack.dgPoints (spreadPrestack X W (Labels I.last)) : SSet.{u + 1}))

/-- The spectral points of the points at these operations. -/
abbrev overSpectral : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  lift (c ≫ nerveMap (ofOver I)) y ≫ points I.last X W ≫ spectralPoint X W

/-- Over a vertex their tuples are those of the given points, read at the labels. -/
theorem exists_overSpectral_tuples (v : Δ[0] ⟶ K) : ∃ ρ, v ≫ c = SSet.const (nerveEquiv.symm ρ) ∧
    v ≫ overSpectral c y ≫ dgPointTuples X W =
      (v ≫ tupleOf y) ≫ labelledTuples X ((ofOver I).obj ρ).sameCluster_beside
        ((ofOver I).obj ρ).besideLabel := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, v ≫ c = SSet.const (nerveEquiv.symm ρ) :=
    ⟨nerveEquiv (SSet.yonedaEquiv (v ≫ c)), (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      ((SSet.yonedaEquiv_symm_zero _).trans
        (congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm))⟩
  refine ⟨ρ, hρ, ?_⟩
  have hc : (v ≫ c) ≫ nerveMap (ofOver I) = SSet.const (nerveEquiv.symm ((ofOver I).obj ρ)) :=
    (congrArg (· ≫ nerveMap (ofOver I)) hρ).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have h := spectralPoint_points_tuples (v ≫ y) hc
  rw [Category.assoc v c, ← comp_lift] at h
  simpa only [Category.assoc] using h

/-- **The graphs of the whole tuples count.** -/
theorem seesGraph_overSpectral : SeesGraph (overSpectral c y) (tupleOf y) := by
  refine seesPoints_of_labels ?_ fun v => Or.inr ?_
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (overSpectral c y ≫ ·)
      ((Category.assoc _ _ _).trans pullback.condition)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ toAnimated k) (spectralPoint_points_algebra _ y))))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Prestack.Hom.points_proj (spreadProj X W _))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
      (Prestack.isPullback_dgPoints _).w).trans (Category.assoc _ _ _).symm)
  · obtain ⟨ρ, -, hρ⟩ := exists_overSpectral_tuples c y (SSet.yonedaEquiv.symm v)
    refine ⟨_, ((ofOver I).obj ρ).sameCluster_beside, _, seesGraphs_besideModule rfl,
      surjective_besideLabel ρ, SSet.yonedaEquiv.symm.injective ?_⟩
    exact (SSet.yonedaEquiv_symm_comp v _).symm.trans ((hρ.trans (Category.assoc _ _ _)).trans
      (SSet.yonedaEquiv_symm_comp v (tupleOf y ≫ _)))

variable {c y} {d : K ⟶ imagePoints LabelSet.toColour.{u} (colourOperations X W)}
  (h₁ : d ≫ pullback.fst _ _ = c ≫ nerveMap (InfinityCat.Operation.along (Over.forget I)
    (LabelSet.toColour ⋙ FactorisationOperad.toFinPtd)))
  (h₂ : d ≫ pullback.snd _ _ = lift (c ≫ nerveMap (ofOver I)) y ≫ points I.last X W)

include h₁ h₂

/-- The sets of entries are those of the whole tuples. -/
theorem comp_markedSubset_points :
    d ≫ markedSubset (ColourMarks.imageSpectral_operations X W) LabelSet.colourMarks.outputMarks
        LabelSet.keepsAllLabels =
      tupleOf y ≫ Prestack.Hom.points (tupleMarked X (PEmpty.elim : PEmpty.{u + 1} → _)) := by
  have hq : d ≫ ColourMarks.imageSpectral LabelSet.toColour X W ≫ dgPointTuples X W =
      overSpectral c y ≫ dgPointTuples X W :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))))
  refine (Prestack.isDiscreteLeftFibration_functorDeRham _).hom_ext ?_ fun v => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (markedSubset_proj _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ heckeTuples.toAlgebras X) hq).trans ?_)))
    exact (seesGraph_overSpectral c y).algebras.symm.trans ((Category.assoc _ _ _).trans
      (congrArg (tupleOf y ≫ ·) (Prestack.Hom.points_proj _))).symm
  · let w := SSet.yonedaEquiv.symm v
    obtain ⟨ρ, hc, hρ⟩ := exists_overSpectral_tuples c y w
    let ρ' := (InfinityCat.Operation.along (Over.forget I)
      (LabelSet.toColour ⋙ FactorisationOperad.toFinPtd)).obj ρ
    have hc' : (w ≫ d) ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm ρ') := by
      refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) h₁).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _) hc).trans ?_)))
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    have h' : ((w ≫ d) ≫ pullback.fst _ _) ≫ nerveMap (ColourMarks.besideAlong LabelSet.toColour) =
        ((w ≫ d) ≫ ColourMarks.imageSpectral LabelSet.toColour X W ≫ dgPointTuples X W) ≫
          (heckeTuples X).hom ≫ fst _ _ :=
      (Category.assoc _ _ _).trans ((congrArg ((w ≫ d) ≫ ·)
        (ColourMarks.imageSpectral_operations X W)).trans (Category.assoc _ _ _).symm)
    have h := (comp_markedSubset (ColourMarks.imageSpectral_operations X W)
      LabelSet.colourMarks.outputMarks LabelSet.keepsAllLabels (w ≫ d) h').trans
        (markedSubset_labelledTuples h' _ _ (c₀ := ρ') ((ofOver I).obj ρ).sameCluster_beside
          ((ofOver I).obj ρ).besideLabel (surjective_besideLabel ρ) hc'
            ((Category.assoc _ _ _).trans ((congrArg (w ≫ ·) hq).trans hρ)))
    refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp v _).symm.trans
      (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp v _)))
    refine ((Category.assoc _ _ _).symm.trans h).trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (fun u => (w ≫ tupleOf y) ≫ Prestack.Hom.points (tupleMarked X u))
      (funext fun i => i.elim)

/-- The finite subsets of the points at these operations. -/
theorem comp_toRan : d ≫ LabelSet.toRan X W =
    y ≫ Prestack.dgPointsMap (spreadRange X W (Labels I.last)) := by
  have h₀ := seesGraph_overSpectral c y
  have h := LabelSet.colourMarks.seesCluster.seesSubset (ColourMarks.imageSpectral_operations X W)
    LabelSet.colourMarks.outputMarks LabelSet.keepsAllLabels
  have hr : spreadRange X W (Labels.{u} I.last) =
      spreadMarked X W (PEmpty.elim : PEmpty.{u + 1} → _) ≫ markedSpread.toSpread X W _ :=
    (markedSpread.lift_toSpread _ _ _).symm
  rw [hr, Prestack.dgPointsMap_comp, ← Category.assoc, LabelSet.toRan, ← Category.assoc]
  refine congrArg (· ≫ Prestack.dgPointsMap (markedSpread.toSpread X W _)) ?_
  refine (markedPoint_comp _ _ h d (h.restrict d)).symm.trans ((markedPoint_congr _
    (h₀.tupleMarked _) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (Category.assoc _ _ _))) (comp_markedSubset_points h₁ h₂)).trans ?_)
  exact (markedPoint_tupleMarked h₀ _).trans (congrArg (· ≫ _) (spreadPoint_points _ y h₀))

end

variable (I)

/-- **The finite subset of these points** is that of the given one. -/
theorem overPoints_toRan : overPoints X W I ≫ imagePointsMap LabelSet.toColour
    (colourOperations X W) (Over.forget I) ≫ LabelSet.toRan X W =
      snd _ _ ≫ Prestack.dgPointsMap (spreadRange X W (Labels I.last)) := by
  refine (Category.assoc _ _ _).symm.trans (comp_toRan (c := fst _ _) ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap _) (pullback.lift_fst _ _ _))))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd _ _ _).trans (congrArg (· ≫ points I.last X W) ?_)))
    exact CartesianMonoidalCategory.hom_ext _ _ ((whiskerRight_fst _ _).trans (lift_fst _ _).symm)
      ((whiskerRight_snd _ _).trans (lift_snd _ _).symm)

end SatakeTheory.CoarseFunctor.LabelledOperation

end
