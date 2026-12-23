import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourSpread
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedGraphs

/-!
# Points of representations over Hecke colours with marked labels

Let a category have a functor to the factorisation operad whose values are one Hecke colour with one
cluster of labels, and marks among these labels that the operations keep.  A point of
representations over an operation of these colours is a map to a prestack from the formal
neighbourhood of a tuple of points, so it restricts to the formal neighbourhood of the tuple of its
marks.  When the operations keep all labels it is also a map from the formal neighbourhood of the
set of entries, which contains the marks.

## Main definitions and results

* `SatakeTheory.ColourMarks`: one Hecke colour with marked labels.
* `SatakeTheory.ColourMarks.toTuples`: the points over the tuples of marks.
* `SatakeTheory.ColourMarks.toRan`: the points over the finite subsets with marks.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry
  LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- One Hecke colour with one cluster of labels, and marked labels that the operations keep. -/
structure ColourMarks {D : Type (u + 1)} [Category.{0} D] (g : D ⥤ FactorisationOperad.{u + 1})
    (ι : Type u) where
  hasOnePosition : HasOnePosition (g ⋙ FactorisationOperad.toFinPtd)
  isHecke (d : D) (a : Fin (g.obj d).index.card) : ((g.obj d).colour a).isHecke = true
  cluster (d : D) (a : Fin (g.obj d).index.card) (i j : ((g.obj d).colour a).Label) :
    ((g.obj d).colour a).cluster i j
  /-- The marked labels. -/
  mark (d : D) (a : Fin (g.obj d).index.card) : ι → ((g.obj d).colour a).Label
  label_mark {d d' : D} (f : d ⟶ d') {a : Fin (g.obj d).index.card}
    {b : Fin (g.obj d').index.card} (h : FactorisationOperad.Hom.index (g.map f) a = some b)
    (i : ι) : FactorisationOperad.Hom.label (g.map f) a b h (mark d a i) = mark d' b i

namespace ColourMarks

variable {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ FactorisationOperad.{u + 1}} {ι : Type u}

variable (g) in
/-- The operations of the colours beside the module without labels. -/
abbrev besideAlong : InfinityCat.Operation (g ⋙ FactorisationOperad.toFinPtd) ⥤
    HeckeOperation.{u} :=
  InfinityCat.Operation.along g FactorisationOperad.toFinPtd ⋙ besideModule

variable (m : ColourMarks g ι)

include m in
/-- The graphs of tuples over the operations count. -/
theorem seesCluster : SeesCluster (besideAlong g) where
  seesGraphs _ := seesGraphs_besideModule (m.isHecke _ _)
  sameCluster _ := sameCluster_besideModule (m.cluster _ _)

/-- An operation of the colours beside the module without labels. -/
abbrev besideAt (q : InfinityCat.Operation (g ⋙ FactorisationOperad.toFinPtd)) :
    ColourOperation.{u + 1} :=
  besideOperation.obj ((InfinityCat.Operation.along g FactorisationOperad.toFinPtd).obj q)

/-- The marked labels of the outputs of operations. -/
def outputMarks : OutputMarks (besideAlong g) ι where
  mark q i := (besideAt q).labelEquiv.symm (m.mark q.tgt q.root i)
  outputSlotLabel_mark {q q'} f i := by
    refine ((Equiv.symm_apply_eq _).2 ?_).symm
    refine ((ColourOperation.labelEquiv_outputSlotLabel (besideOperation.map
      ((InfinityCat.Operation.along g FactorisationOperad.toFinPtd).map f)) _).trans ?_).symm
    refine (congrArg (FactorisationOperation.labelMap _)
      ((besideAt q').labelEquiv.apply_symm_apply _)).trans ?_
    exact m.label_mark f.post f.map_root i

omit m in
/-- Operations keep all labels of their outputs if they keep those of the colours. -/
theorem keepsLabels (hg : ∀ {d d' : D} (f : d ⟶ d') {a b}
    (h : FactorisationOperad.Hom.index (g.map f) a = some b),
      Function.Surjective (FactorisationOperad.Hom.label (g.map f) a b h)) :
    KeepsAllLabels (besideAlong g) where
  nonempty q := ⟨(besideAt q).labelEquiv.symm 0⟩
  surjective {q q'} f i := by
    obtain ⟨j, hj⟩ := hg f.post f.map_root ((besideAt q).labelEquiv i)
    refine ⟨(besideAt q').labelEquiv.symm j, (besideAt q).labelEquiv.injective ?_⟩
    refine (ColourOperation.labelEquiv_outputSlotLabel (besideOperation.map
      ((InfinityCat.Operation.along g FactorisationOperad.toFinPtd).map f)) _).trans ?_
    exact (congrArg (FactorisationOperation.labelMap _)
      ((besideAt q').labelEquiv.apply_symm_apply _)).trans hj

section Points

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

variable (g) in
/-- The points of representations over images, as spectral points. -/
abbrev imageSpectral : imagePoints g (colourOperations X W) ⟶
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.snd _ _ ≫ spectralPoint X W

omit m in
/-- Their operations. -/
theorem imageSpectral_operations : pullback.fst (nerveMap (InfinityCat.Operation.along g
      FactorisationOperad.toFinPtd)) (colourOperations X W) ≫ nerveMap (besideAlong g) =
    (imageSpectral g X W ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap besideModule)
    pullback.condition).trans ((Category.assoc _ _ _).trans
      ((congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_operations X W).symm).trans ?_)))
  simp only [Category.assoc]
  rfl

/-- **The points over the tuples of marks** of the points of representations over operations of
Hecke colours. -/
def toTuples :
    imagePoints g (colourOperations X W) ⟶ Prestack.dgPoints (spreadPrestack X W ι) :=
  spreadPoint (imageSpectral g X W) (markedTuple (imageSpectral_operations X W) m.outputMarks)
    (m.seesCluster.seesGraph (imageSpectral_operations X W) m.outputMarks)

/-- They keep the dg algebras. -/
theorem toTuples_algebra : m.toTuples X W ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ colourAlgebras X W :=
  (spreadPoint_algebra _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_algebras X W)))

variable (hT : KeepsAllLabels (besideAlong g))

/-- **The points over finite subsets with marks** of the points of representations over operations
of Hecke colours that keep all labels. -/
def toRan : imagePoints g (colourOperations X W) ⟶ Prestack.dgPoints (markedSpread X W ι) :=
  markedPoint (imageSpectral g X W)
    (markedSubset (imageSpectral_operations X W) m.outputMarks hT)
    (m.seesCluster.seesSubset (imageSpectral_operations X W) m.outputMarks hT)

/-- They keep the dg algebras. -/
theorem toRan_algebra : m.toRan X W hT ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ colourAlgebras X W :=
  (markedPoint_algebra _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_algebras X W)))

section Value

variable {X W} (d : D) (r : Fin (g.obj d).index.card) {κ : Type u}
  (e : ((g.obj d).colour r).Label ≃ κ)

variable (g) in
omit m in
/-- The identity of an object. -/
abbrev identityOf : InfinityCat.Operation (g ⋙ FactorisationOperad.toFinPtd) :=
  InfinityCat.Operation.identity (π := g ⋙ FactorisationOperad.toFinPtd) d r

omit m in
/-- The labels of its output. -/
abbrev identityLabels : Fin (outputSlot ((besideAlong g).obj (identityOf g d r))).labels ≃ κ :=
  (besideAt (identityOf g d r)).labelEquiv.trans e

omit m in
/-- The operation over an identity, with its tuple. -/
theorem identityPoints_condition :
    (identityPoints (colourOperations X W) d r ≫ pullback.fst _ _) ≫ nerveMap (besideAlong g) =
      (identityPoints (colourOperations X W) d r ≫ imageSpectral g X W ≫ dgPointTuples X W) ≫
        (heckeTuples X).hom ≫ fst _ _ :=
  (Category.assoc _ _ _).trans ((congrArg (identityPoints (colourOperations X W) d r ≫ ·)
    (imageSpectral_operations X W)).trans (Category.assoc _ _ _).symm)

omit m in
/-- The points over an identity. -/
theorem identityPoints_imageSpectral :
    identityPoints (g := g) (colourOperations X W) d r ≫ imageSpectral g X W =
      pullback.snd _ _ ≫ spectralPoint X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spectralPoint X W) (pullback.lift_snd _ _ _))

/-- They are tuples of points of the curve. -/
theorem identityPoints_labelledTuples :
    identityPoints (colourOperations X W) d r ≫ imageSpectral g X W ≫ dgPointTuples X W =
      colourTuple X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r) e ≫
        labelledTuples X (m.seesCluster.sameCluster (identityOf g d r)) (identityLabels d r e) := by
  rw [← Category.assoc, identityPoints_imageSpectral, Category.assoc]
  refine (colourTuple_labelledTuples X W (κ := InfinityCat.Operation.identity (g.obj d) r)
    (m.cluster d r) e).symm.trans (congrArg (_ ≫ ·) (ModuleMarks.labelledTuples_congr ?_ ?_))
  · exact congrArg (fun f => besideModule.obj (⟨g.obj d, g.obj d, f, r⟩ :
      FactorisationOperation.{u + 1})) (g.map_id d).symm
  · exact fun _ _ h => congrArg e (Fin.ext h)

/-- The marks over an identity. -/
theorem identityLabels_outputMarks :
    identityLabels d r e ∘ m.outputMarks.mark (identityOf g d r) = e ∘ m.mark d r :=
  funext fun _ => congrArg e ((besideAt (identityOf g d r)).labelEquiv.apply_symm_apply _)

/-- The graphs of the tuples of a colour count at its points. -/
theorem seesGraph_identityPoints :
    SeesGraph (identityPoints (g := g) (colourOperations X W) d r ≫ imageSpectral g X W)
      (colourTuple X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r) e) := by
  have h := seesGraph_colourTuple X W (κ := InfinityCat.Operation.identity (g.obj d) r)
    (m.cluster d r) (m.isHecke d r) e (𝟙 _)
  rwa [Category.id_comp, Category.id_comp, ← identityPoints_imageSpectral] at h

/-- The points of the spread prestack over an identity. -/
theorem spreadPoint_identityPoints :
    spreadPoint (identityPoints (g := g) (colourOperations X W) d r ≫ imageSpectral g X W)
        (colourTuple X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r) e)
        (m.seesGraph_identityPoints d r e) =
      colourSpread X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r)
        (m.isHecke d r) e :=
  (spreadPoint_congr _ _ ((identityPoints_imageSpectral d r).trans
    (congrArg (· ≫ spectralPoint X W) (Category.id_comp _).symm)) (Category.id_comp _).symm).trans
      ((comp_colourSpread X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r)
        (m.isHecke d r) e (𝟙 _)).trans (Category.id_comp _))

/-- **Over an identity** the points over tuples of marks are those of the colour. -/
theorem identityPoints_toTuples : identityPoints (colourOperations X W) d r ≫ m.toTuples X W =
    colourSpread X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r)
        (m.isHecke d r) e ≫ Prestack.dgPointsMap (spreadDiagonal X W (e ∘ m.mark d r)) := by
  have hz : identityPoints (colourOperations X W) d r ≫
      markedTuple (imageSpectral_operations X W) m.outputMarks =
        colourTuple X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r) e ≫
          Prestack.Hom.points (tuplesDiagonal X (e ∘ m.mark d r)) := by
    refine (comp_markedTuple _ _ _ (identityPoints_condition d r)).trans ?_
    have h := markedTuple_labelledTuples (c₀ := identityOf g d r)
      (identityPoints_condition (X := X) (W := W) d r) m.outputMarks
      (m.seesCluster.sameCluster (identityOf g d r)) (identityLabels d r e)
      (pullback.lift_fst _ _ _) (m.identityPoints_labelledTuples d r e)
    rwa [identityLabels_outputMarks] at h
  have h : SeesGraph (identityPoints (g := g) (colourOperations X W) d r ≫ imageSpectral g X W)
      (identityPoints (colourOperations X W) d r ≫
        markedTuple (imageSpectral_operations X W) m.outputMarks) := by
    rw [hz]
    exact (m.seesGraph_identityPoints d r e).diagonal _
  have hd := m.seesGraph_identityPoints (X := X) (W := W) d r e
  exact (spreadPoint_comp _ _ _ _ h).symm.trans ((spreadPoint_congr h (hd.diagonal _) rfl hz).trans
    ((spreadPoint_diagonal hd (e ∘ m.mark d r)).trans
      (congrArg (· ≫ _) (m.spreadPoint_identityPoints d r e))))

/-- **Over an identity** the points over finite subsets are those of the colour. -/
theorem identityPoints_toRan (hT : KeepsAllLabels (besideAlong g)) [Finite κ] [Nonempty κ] :
    identityPoints (colourOperations X W) d r ≫ m.toRan X W hT =
      colourSpread X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r)
        (m.isHecke d r) e ≫ Prestack.dgPointsMap (spreadMarked X W (e ∘ m.mark d r)) := by
  have hz : identityPoints (colourOperations X W) d r ≫
      markedSubset (imageSpectral_operations X W) m.outputMarks hT =
        colourTuple X W (κ := InfinityCat.Operation.identity (g.obj d) r) (m.cluster d r) e ≫
          Prestack.Hom.points (tupleMarked X (e ∘ m.mark d r)) := by
    refine (comp_markedSubset _ _ hT _ (identityPoints_condition d r)).trans ?_
    have h := markedSubset_labelledTuples (c₀ := identityOf g d r)
      (identityPoints_condition (X := X) (W := W) d r) m.outputMarks hT
      (m.seesCluster.sameCluster (identityOf g d r)) (identityLabels d r e)
      (identityLabels d r e).surjective (pullback.lift_fst _ _ _)
      (m.identityPoints_labelledTuples d r e)
    rwa [identityLabels_outputMarks] at h
  have h : SeesSubset (identityPoints (g := g) (colourOperations X W) d r ≫ imageSpectral g X W)
      (identityPoints (colourOperations X W) d r ≫
        markedSubset (imageSpectral_operations X W) m.outputMarks hT) := by
    rw [hz]
    exact (m.seesGraph_identityPoints d r e).tupleMarked _
  have hd := m.seesGraph_identityPoints (X := X) (W := W) d r e
  exact (markedPoint_comp _ _ _ _ h).symm.trans ((markedPoint_congr h (hd.tupleMarked _) rfl
    hz).trans ((markedPoint_tupleMarked hd (e ∘ m.mark d r)).trans
      (congrArg (· ≫ _) (m.spreadPoint_identityPoints d r e))))

end Value

end Points

end ColourMarks

end SatakeTheory

end
