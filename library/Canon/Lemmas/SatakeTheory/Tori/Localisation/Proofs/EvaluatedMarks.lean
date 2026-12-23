import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourReadings
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluatedSpread
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadVertices

/-!
# Evaluation of marked points

An operator whose module is alone has, with new labels, one colour for these labels.  So marked
labels of modules are marked labels of Hecke colours.  Spectral points over operations of modules
are evaluated at these colours, and their maps from the formal neighbourhoods of the tuples of marks
and of the sets of entries are the restrictions of the local systems, strictly.

## Main definitions and results

* `SatakeTheory.ModuleMarks.colourMarks`: the marks of the colour for the new labels.
* `SatakeTheory.evaluatedImage`: evaluation of points over operations.
* `SatakeTheory.evaluatedImage_toTuples`, `SatakeTheory.evaluatedImage_toRan`: evaluated points are
  restrictions of local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace SatakeTheory

namespace ModuleMarks

variable {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ LabelledOperator.{u + 1}} {ι : Type u}
  (m : ModuleMarks (g ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke) ι)

include m in
/-- The only colour is the further one. -/
theorem eq_firstLast (d : D) (a : Fin ((g.obj d).operator.points.index.card + 1)) :
    a = firstLast _ 0 := by
  have h : (g.obj d).operator.points.index.card = 0 := m.card_points d
  exact Fin.ext (show a.val = (g.obj d).operator.points.index.card by omega)

include m in
/-- It is of Hecke kind with the new labels in one cluster. -/
theorem colour_eq (d : D) (a : Fin ((g.obj d).operator.points.index.card + 1)) :
    (LabelledOperator.coloursLast.obj (g.obj d)).colour a =
      FactorisationColour.whole (g.obj d).card true :=
  (congrArg (LabelledOperator.coloursLast.obj (g.obj d)).colour (m.eq_firstLast d a)).trans
    (withLast_firstLast 0)

/-- **The marks of the colour for the new labels.** -/
def colourMarks : ColourMarks (g ⋙ LabelledOperator.coloursLast) ι where
  hasOnePosition :=
    { card d := congrArg (· + 1) (m.card_points d)
      isSome f s := (congrArg Option.isSome
        (LabelledOperator.index_coloursLast_eq (g.map f) s)).trans (m.hasOnePosition.isSome f s) }
  isHecke d a := congrArg FactorisationColour.isHecke (m.colour_eq d a)
  cluster d a i j := (WithBase.cluster_castLabel (m.colour_eq d a) i j).1 trivial
  mark d a i := WithBase.castLabel (m.colour_eq d a).symm (m.mark d i)
  label_mark {d d'} f a b h i := by
    obtain rfl := m.eq_firstLast d a
    obtain rfl := m.eq_firstLast d' b
    refine Fin.ext ((LabelledOperator.label_coloursLast (g.map f) (a := 0) (b := 0) rfl h
      (m.mark d i) _ rfl).trans ?_)
    exact congrArg Fin.val (m.label_mark f i)

include m in
/-- The operations keep all labels of the modules. -/
theorem keepsLabels_relabel : KeepsAllLabels (Operation.along
    (g ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke) HeckeActionOperad.toFinPtd) :=
  m.keepsLabels (fun _ => Nat.succ_pos _) fun f => LabelledOperator.Hom.surjective (g.map f)

include m in
/-- They keep all labels of the colours. -/
theorem keepsLabels_colours :
    KeepsAllLabels (ColourMarks.besideAlong (g ⋙ LabelledOperator.coloursLast)) :=
  ColourMarks.keepsLabels fun {d d'} f a b h j => by
    obtain rfl := m.eq_firstLast d a
    obtain rfl := m.eq_firstLast d' b
    obtain ⟨i, hi⟩ := LabelledOperator.Hom.surjective (g.map f)
      (WithBase.castLabel (m.colour_eq d' _) j)
    exact ⟨WithBase.castLabel (m.colour_eq d _).symm i,
      Fin.ext ((LabelledOperator.label_coloursLast (g.map f) (a := 0) (b := 0) rfl h i _ rfl).trans
        (congrArg Fin.val hi))⟩

end ModuleMarks

section Span

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

variable {D : Type (u + 1)} [Category.{0} D] (g : D ⥤ LabelledOperator.{u + 1})

/-- The points over operations of modules, evaluated at the colours for their labels. -/
abbrev evaluatedImage :
    imagePoints (g ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke)
        (LanglandsTheory.SpectralFibration.dgOperations X W) ⟶
      imagePoints (g ⋙ LabelledOperator.coloursLast) (colourOperations X W) :=
  imagePointsSpan g LabelledOperator.lastPositions (evaluatedDGPoints x₀ W)
    (evaluatedDGPoints_toOperation x₀ W)

/-- Their points. -/
theorem evaluatedImage_imageSpectral : (evaluatedImage x₀ W g ≫
      ColourMarks.imageSpectral _ X W) ≫ pullback.fst _ _ =
    imagePointsKept g LabelledOperator.lastPositions ≫ seenPoints x₀ W := by
  have e : evaluatedImage x₀ W g ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  rw [ColourMarks.imageSpectral, ← Category.assoc, e, Category.assoc, Category.assoc,
    evaluatedDGPoints_spectralPoint]

/-- The dg algebras stay. -/
theorem evaluatedImage_algebras : pullback.snd _ _ ≫ pullback.snd _ _ =
    (evaluatedImage x₀ W g ≫ ColourMarks.imageSpectral _ X W) ≫ pullback.snd _ _ := by
  have e : evaluatedImage x₀ W g ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  have e' : spectralPoint X W ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  rw [ColourMarks.imageSpectral, ← Category.assoc, e, Category.assoc, e', Category.assoc,
    evaluatedDGPoints_snd, ← Category.assoc]
  exact congrArg (· ≫ pullback.snd _ _) (pullback.lift_snd _ _ _).symm

/-- **As spectral points they are moved** from the points over operations of modules. -/
theorem isMove_evaluatedImage : IsMove (pullback.snd _ _ ≫ pullback.fst _ _)
    ((evaluatedImage x₀ W g ≫ ColourMarks.imageSpectral _ X W) ≫ pullback.fst _ _) := by
  have h := (isMove_seenPoints x₀ W).comp (imagePointsKept g LabelledOperator.lastPositions)
  rw [← evaluatedImage_imageSpectral, ← Category.assoc] at h
  have e : imagePointsKept (ω₂ := dgPointsToOperation X W) g LabelledOperator.lastPositions ≫
    pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  rwa [e] at h

/-- The operations of the given points. -/
theorem imageKept_operations :
    (pullback.fst _ _ ≫ nerveMap (imageKept g LabelledOperator.lastPositions)) ≫
        nerveMap EvaluatedOperation.part =
      (pullback.snd (nerveMap (Operation.along (g ⋙ LabelledOperator.relabel ⋙
        PlainOperator.toHecke) HeckeActionOperad.toFinPtd))
          (LanglandsTheory.SpectralFibration.dgOperations X W) ≫ dgPointTuples X W) ≫
            (heckeTuples X).hom ≫ fst _ _ :=
  (Category.assoc _ _ _).trans (ModuleMarks.imagePoints_operations X W)

/-- **Their tuples are those that are read at the colours.** -/
theorem evaluatedImage_tuples :
    evaluatedImage x₀ W g ≫ ColourMarks.imageSpectral _ X W ≫ dgPointTuples X W =
      EvaluatedOperation.reading.tuples x₀ (imageKept_operations W g) := by
  have key {K : SSet.{u + 1}} {c c' : K ⟶ nerve EvaluatedOperation.{u}}
      {q q' : K ⟶ (heckeTuples X).left} (hc : c = c') (hq : q = q')
      (h : c ≫ nerveMap EvaluatedOperation.part = q ≫ (heckeTuples X).hom ≫ fst _ _)
      (h' : c' ≫ nerveMap EvaluatedOperation.part = q' ≫ (heckeTuples X).hom ≫ fst _ _) :
      EvaluatedOperation.reading.tuples x₀ h = EvaluatedOperation.reading.tuples x₀ h' := by
    subst hc hq
    rfl
  have e₁ : imagePointsKept (ω₂ := dgPointsToOperation X W) g LabelledOperator.lastPositions ≫
    pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have e₂ : imagePointsKept (ω₂ := dgPointsToOperation X W) g LabelledOperator.lastPositions ≫
    pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (localSystemPoints X W).hom) (evaluatedImage_imageSpectral x₀ W g)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (seenPoints_hom x₀ W)).trans ?_))))
  refine (EvaluatedOperation.reading.comp_tuples x₀ _ _ ?_).trans (key e₁ ?_ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
    simp only [Category.assoc]
    rfl
  · exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ dgPointTuples X W) e₂))

/-- The operations of the tuples read at the colours. -/
theorem keepImage_operations :
    (pullback.fst _ _ ≫ nerveMap (keepImage g LabelledOperator.lastPositions)) ≫
        nerveMap (ColourMarks.besideAlong (g ⋙ LabelledOperator.coloursLast)) =
      EvaluatedOperation.reading.tuples x₀ (imageKept_operations W g) ≫
        (heckeTuples X).hom ≫ fst _ _ :=
  (EvaluatedOperation.reading.tuples_operations x₀ (imageKept_operations W g)).symm

variable {g} {ι : Type u}
  (m : ModuleMarks (g ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke) ι)

/-- The tuples read at the colours have the given values at vertices. -/
theorem exists_readValue (v) : ∃ R x x',
    HasValue (ColourMarks.besideAlong (g ⋙ LabelledOperator.coloursLast))
        (pullback.fst _ _ ≫ nerveMap (keepImage g LabelledOperator.lastPositions))
        (EvaluatedOperation.reading.tuples x₀ (imageKept_operations W g)) v R x ∧
      HasValue (Operation.along (g ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke)
        HeckeActionOperad.toFinPtd) (pullback.fst _ _) (pullback.snd _ _ ≫ dgPointTuples X W) v R
          x' ∧ Set.range x.1 = Set.range x'.1 ∧ ∀ i i', i.val = i'.val → x.1 i = x'.1 i' := by
  obtain ⟨R, x, hx, hx'⟩ := EvaluatedOperation.reading.exists_tuples_app x₀
    (imageKept_operations W g) v
  exact ⟨R, _, x, hx', hx, (finCongr (EvaluatedOperation.labels_eq _)).surjective.range_comp x.1,
    fun i i' h => congrArg x.1 (Fin.ext h)⟩

/-- The operations of the evaluated points. -/
theorem evaluatedImage_operations : (evaluatedImage x₀ W g ≫ pullback.fst _ _) ≫
      nerveMap (ColourMarks.besideAlong (g ⋙ LabelledOperator.coloursLast)) =
    (evaluatedImage x₀ W g ≫ ColourMarks.imageSpectral _ X W ≫ dgPointTuples X W) ≫
      (heckeTuples X).hom ≫ fst _ _ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ColourMarks.imageSpectral_operations X W)).trans
    (Category.assoc _ _ _).symm)

/-- **The marks of the evaluated points are those of the given ones.** -/
theorem evaluatedImage_markedTuple : evaluatedImage x₀ W g ≫
      markedTuple (ColourMarks.imageSpectral_operations X W) m.colourMarks.outputMarks =
    markedTuple (ModuleMarks.imagePoints_operations X W) m.outputMarks := by
  refine (comp_markedTuple _ _ _ (evaluatedImage_operations x₀ W)).trans
    ((markedTuple_congr (pullback.lift_fst _ _ _) (evaluatedImage_tuples x₀ W g) _
      (keepImage_operations x₀ W g)).trans (markedTuple_ext _ _ ?_ fun v => ?_))
  · exact EvaluatedOperation.reading.tuples_toAlgebras x₀ _
  · obtain ⟨R, x, x', hx, hx', -, e⟩ := exists_readValue x₀ W (g := g) v
    exact ⟨R, x, x', hx, hx', fun i => e _ _ rfl⟩

/-- **So are their sets of entries.** -/
theorem evaluatedImage_markedSubset : evaluatedImage x₀ W g ≫
      markedSubset (ColourMarks.imageSpectral_operations X W) m.colourMarks.outputMarks
        m.keepsLabels_colours =
    markedSubset (ModuleMarks.imagePoints_operations X W) m.outputMarks m.keepsLabels_relabel := by
  refine (comp_markedSubset _ _ _ _ (evaluatedImage_operations x₀ W)).trans
    ((markedSubset_congr (pullback.lift_fst _ _ _) (evaluatedImage_tuples x₀ W g) _
      (keepImage_operations x₀ W g)).trans (markedSubset_ext _ _ ?_ fun v => ?_))
  · exact EvaluatedOperation.reading.tuples_toAlgebras x₀ _
  · obtain ⟨R, x, x', hx, hx', hr, e⟩ := exists_readValue x₀ W (g := g) v
    exact ⟨R, x, x', hx, hx', hr, fun i => e _ _ rfl⟩

/-- **The evaluated points over the tuples of marks** are the restrictions of the local systems. -/
theorem evaluatedImage_toTuples : evaluatedImage x₀ W g ≫ m.colourMarks.toTuples X W =
    m.toTuples X W ≫ Prestack.dgPointsMap (restrictToTuple X W ι) := by
  have e := evaluatedImage_markedTuple x₀ W m
  have h := (m.colourMarks.seesCluster.seesGraph (ColourMarks.imageSpectral_operations X W)
    m.colourMarks.outputMarks).restrict (evaluatedImage x₀ W g)
  have h' := h
  rw [e] at h'
  have hm : SeesGraph (X := X) (W := W) (pullback.snd _ _)
      (markedTuple (ModuleMarks.imagePoints_operations X W) m.outputMarks) :=
    seesPoints_of_module (m.hasModuleOutput X W) (markedTuple_proj _ _)
  refine (spreadPoint_comp _ _ _ _ h).symm.trans ((spreadPoint_congr h h' rfl e).trans
    ((spreadPoint_of_isMove (isMove_evaluatedImage x₀ W g) (evaluatedImage_algebras x₀ W g) hm
      h').symm.trans ?_))
  exact spreadPoint_of_module _ _ hm (m.hasModuleOutput X W)
    ((markedTuple_proj _ _).trans (ModuleMarks.imagePoints_algebras X W))

/-- **The evaluated points over finite subsets with marks** are the restrictions of the local
systems. -/
theorem evaluatedImage_toRan :
    evaluatedImage x₀ W g ≫ m.colourMarks.toRan X W m.keepsLabels_colours =
      m.toRan X W m.keepsLabels_relabel ≫ Prestack.dgPointsMap (markedEvaluation X W ι) := by
  have e := evaluatedImage_markedSubset x₀ W m
  have h := (m.colourMarks.seesCluster.seesSubset (ColourMarks.imageSpectral_operations X W)
    m.colourMarks.outputMarks m.keepsLabels_colours).restrict (evaluatedImage x₀ W g)
  have h' := h
  rw [e] at h'
  have hz := (markedSubset_proj (ModuleMarks.imagePoints_operations X W) m.outputMarks
    m.keepsLabels_relabel)
  have hm : SeesSubset (X := X) (W := W) (pullback.snd _ _)
      (markedSubset (ModuleMarks.imagePoints_operations X W) m.outputMarks m.keepsLabels_relabel) :=
    seesPoints_of_module (m.hasModuleOutput X W) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj (markedRan.subset X ι))).trans hz))
  refine (markedPoint_comp _ _ _ _ h).symm.trans ((markedPoint_congr h h' rfl e).trans
    ((markedPoint_of_isMove (isMove_evaluatedImage x₀ W g) (evaluatedImage_algebras x₀ W g) hm
      h').symm.trans ?_))
  exact markedPoint_of_module _ _ hm (m.hasModuleOutput X W)
    (hz.trans (ModuleMarks.imagePoints_algebras X W))

end Span

end SatakeTheory

end
