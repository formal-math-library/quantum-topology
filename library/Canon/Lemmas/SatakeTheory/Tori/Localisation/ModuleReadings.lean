import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleTuplesDescent
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Reading
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# Spectral points over modules with marked labels

Let a category have a functor to the operators of Hecke actions whose values are modules alone, with
marks among their labels that the operations keep.  A spectral point over an operation of these
modules is a local system with a tuple of points, so it has a local system with the tuple of its
marks, and with the set of entries of the tuple and the marks when the operations keep all labels.

## Main definitions and results

* `SatakeTheory.ModuleMarks`: modules alone with marked labels.
* `SatakeTheory.ModuleMarks.toTuples`: the local systems with the tuples of marks.
* `SatakeTheory.ModuleMarks.toRan`: the local systems with finite subsets and marks.
* `SatakeTheory.ModuleMarks.identityPoints_toTuples`, `SatakeTheory.ModuleMarks.identityPoints_toRan`:
  their values over identities.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry CartesianMonoidalCategory
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels
  LanglandsTheory.SpectralFibration

noncomputable section

namespace SatakeTheory

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W Z Z' : Prestack k}
  {K M : SSet.{u + 1}} (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
  (hP : HasModuleOutput (P ≫ dgPointTuples X W)) (z : K ⟶ Z.points)
  (hz : z ≫ Z.proj = (P ≫ pullback.snd _ _) ≫ toAnimated k)

/-- The local systems of spectral points with module output, with points of another prestack. -/
def moduleWith : K ⟶ Prestack.dgPoints (Prestack.prod (localSystems X W) Z) :=
  dgPointFamily (pullback.lift (moduleSystem P hP) z ((moduleSystem_proj P hP).trans hz.symm))
    (P ≫ pullback.snd _ _) ((pullback.lift_snd_assoc _ _ _ _).trans hz)

/-- Their points are the local systems and the given points. -/
theorem moduleWith_points : moduleWith P hP z hz ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
    pullback.lift (moduleSystem P hP) z ((moduleSystem_proj P hP).trans hz.symm) :=
  dgPointFamily_points _ _ _

/-- Their dg algebras are those of the spectral points. -/
theorem moduleWith_algebra :
    moduleWith P hP z hz ≫ Prestack.dgPoints.algebra _ = P ≫ pullback.snd _ _ :=
  dgPointFamily_algebra _ _ _

/-- They depend on the spectral points and the further points alone. -/
theorem moduleWith_congr {P P' : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    (hP : HasModuleOutput (P ≫ dgPointTuples X W)) (hP' : HasModuleOutput (P' ≫ dgPointTuples X W))
    {z z' : K ⟶ Z.points} (hz : z ≫ Z.proj = (P ≫ pullback.snd _ _) ≫ toAnimated k)
    (hz' : z' ≫ Z.proj = (P' ≫ pullback.snd _ _) ≫ toAnimated k) (h : P = P') (h' : z = z') :
    moduleWith P hP z hz = moduleWith P' hP' z' hz' := by
  subst h h'
  rfl

/-- They are natural in the further points. -/
theorem moduleWith_map (f : Z ⟶ Z') (hz' : (z ≫ Prestack.Hom.points f) ≫ Z'.proj =
    (P ≫ pullback.snd _ _) ≫ toAnimated k) :
    moduleWith P hP z hz ≫ Prestack.dgPointsMap (Prestack.prod.map (𝟙 _) f) =
      moduleWith P hP (z ≫ Prestack.Hom.points f) hz' := by
  have e : pullback.lift (moduleSystem P hP) z ((moduleSystem_proj P hP).trans hz.symm) ≫
      Prestack.Hom.points (Prestack.prod.map (𝟙 (localSystems X W)) f) =
        pullback.lift (moduleSystem P hP) (z ≫ Prestack.Hom.points f)
          ((moduleSystem_proj P hP).trans hz'.symm) := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (pullback.lift_fst _ _ _)).trans ?_
      exact (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm
  refine dgPoints_hom_ext ?_ ?_
  · refine (congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) (dgPointFamily_map _ _ _ _
      ((congrArg (· ≫ _) e).trans ((pullback.lift_snd_assoc _ _ _ _).trans hz')))).trans ?_
    exact (dgPointFamily_points _ _ _).trans (e.trans (moduleWith_points P hP _ hz').symm)
  · rw [Category.assoc, Prestack.dgPointsMap_algebra, moduleWith_algebra, moduleWith_algebra]

/-- They are natural in the family. -/
theorem comp_moduleWith (c : M ⟶ K) (h : HasModuleOutput ((c ≫ P) ≫ dgPointTuples X W))
    (hz' : (c ≫ z) ≫ Z.proj = ((c ≫ P) ≫ pullback.snd _ _) ≫ toAnimated k) :
    c ≫ moduleWith P hP z hz = moduleWith (c ≫ P) h (c ≫ z) hz' := by
  refine dgPoints_hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (moduleWith_points P hP z hz)).trans
      (Eq.trans ?_ (moduleWith_points _ _ _ _).symm))
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((moduleSystem_comp P hP c h).symm.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _).symm)
  · rw [Category.assoc, moduleWith_algebra, moduleWith_algebra, Category.assoc]

end Points

/-- Modules alone with marked labels that the operations keep. -/
structure ModuleMarks {D : Type (u + 1)} [Category.{0} D] (g : D ⥤ HeckeActionOperad.{u + 1})
    (ι : Type u) where
  card_points (d : D) : (g.obj d).points.index.card = 0
  card_scalars (d : D) : (g.obj d).scalars.card = 0
  /-- The marked labels. -/
  mark (d : D) : ι → Fin (g.obj d).size
  label_mark {d d' : D} (f : d ⟶ d') (i : ι) :
    HeckeActionOperad.Hom.label (g.map f) (mark d i) = mark d' i

namespace ModuleMarks

variable {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ HeckeActionOperad.{u + 1}} {ι : Type u}
  (m : ModuleMarks g ι)

include m

/-- Every position is the module. -/
theorem slot_eq (d : D) (r : Fin (g.obj d).positions) : (g.obj d).slot r = .module := by
  induction r using Fin.addCases with
  | left a => exact Fin.elim0 (Fin.cast (m.card_points d) a)
  | right i =>
    induction i using Fin.lastCases with
    | last => exact (slot_natAdd _).trans Fin.lastCases_last
    | cast j => exact Fin.elim0 (Fin.cast (m.card_scalars d) j)

/-- There is one position, and operations keep it. -/
theorem hasOnePosition : HasOnePosition (g ⋙ toFinPtd) where
  card d := congrArg₂ (fun a b => a + (b + 1)) (m.card_points d) (m.card_scalars d)
  isSome {d d'} f s := by
    have h := (slot_positionsMap (g.map f) s).trans (congrArg (slotMap (g.map f)) (m.slot_eq d s))
    exact Option.isSome_map.symm.trans (congrArg Option.isSome h)

/-- The output of an operation between them is the module. -/
theorem outputSlot_eq (q : InfinityCat.Operation (g ⋙ toFinPtd)) :
    outputSlot ((InfinityCat.Operation.along g toFinPtd).obj q) = .module :=
  m.slot_eq _ _

omit m in
/-- A label of the module as one of a position that is the module. -/
theorem slotLabel_cast {X Y : HeckeActionOperad.{u + 1}} (f : X ⟶ Y) {s : Slot X} {t : Slot Y}
    (hs : s = .module) (ht : t = .module) (h : slotMap f s = some t) (i : Fin X.size) :
    slotLabel f s t h (Fin.cast (congrArg Slot.labels hs).symm i) =
      Fin.cast (congrArg Slot.labels ht).symm (HeckeActionOperad.Hom.label f i) := by
  subst hs ht
  rfl

/-- The marked labels of the outputs of operations. -/
def outputMarks : OutputMarks (InfinityCat.Operation.along g toFinPtd) ι where
  mark q i := Fin.cast (congrArg Slot.labels (m.outputSlot_eq q)).symm (m.mark q.tgt i)
  outputSlotLabel_mark {q q'} f i := (slotLabel_cast _ (m.outputSlot_eq q') (m.outputSlot_eq q)
    _ _).trans (congrArg (Fin.cast _) (m.label_mark f.post i))

/-- Operations keep all labels of their outputs if they keep those of the modules. -/
theorem keepsLabels (h₀ : ∀ d, 0 < (g.obj d).size)
    (hg : ∀ {d d' : D} (f : d ⟶ d'), Function.Surjective (HeckeActionOperad.Hom.label (g.map f))) :
    KeepsAllLabels (InfinityCat.Operation.along g toFinPtd) where
  nonempty q := ⟨Fin.cast (congrArg Slot.labels (m.outputSlot_eq q)).symm ⟨0, h₀ q.tgt⟩⟩
  surjective {q q'} f := by
    have key : ∀ {X Y : HeckeActionOperad.{u + 1}} (f : X ⟶ Y) {s : Slot X} {t : Slot Y}
        (_ : s = .module) (_ : t = .module) (h : slotMap f s = some t),
        Function.Surjective (HeckeActionOperad.Hom.label f) →
          Function.Surjective (slotLabel f s t h) := by
      rintro _ _ _ _ _ rfl rfl _ h
      exact h
    exact key _ (m.outputSlot_eq q') (m.outputSlot_eq q) _ (hg f.post)

section Points

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

omit m in
/-- The operations of the spectral points over images. -/
theorem imagePoints_operations :
    pullback.fst (nerveMap (InfinityCat.Operation.along g toFinPtd)) (dgOperations X W) ≫
        nerveMap (InfinityCat.Operation.along g toFinPtd) =
      (pullback.snd _ _ ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  refine pullback.condition.trans ?_
  simp only [Category.assoc]
  rfl

omit m in
/-- Their algebras. -/
theorem imagePoints_algebras :
    (pullback.snd (nerveMap (InfinityCat.Operation.along g toFinPtd)) (dgOperations X W) ≫
      dgPointTuples X W) ≫ heckeTuples.toAlgebras X =
        (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k := by
  refine Eq.trans ?_ ((congrArg (pullback.snd _ _ ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)
  simp only [Category.assoc]
  rfl

/-- Their outputs are the module. -/
theorem hasModuleOutput : HasModuleOutput (pullback.snd (nerveMap (InfinityCat.Operation.along g
    toFinPtd)) (dgOperations X W) ≫ dgPointTuples X W) := fun v => by
  rw [operation_eq (imagePoints_operations X W).symm v]
  exact m.outputSlot_eq _

/-- **The local systems with the tuples of marks** of the spectral points over operations of
modules. -/
def toTuples :
    imagePoints g (dgOperations X W) ⟶ Prestack.dgPoints (localSystemsWithTuples X W ι) :=
  moduleWith (Z := tuplesDeRham X ι) (pullback.snd _ _) (m.hasModuleOutput X W)
    (markedTuple (imagePoints_operations X W) m.outputMarks)
    ((markedTuple_proj _ _).trans (imagePoints_algebras X W))

/-- They keep the dg algebras. -/
theorem toTuples_algebra : m.toTuples X W ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ dgAlgebrasOf X W :=
  moduleWith_algebra _ _ _ _

variable (hT : KeepsAllLabels (InfinityCat.Operation.along g toFinPtd))

/-- **The local systems with finite subsets and marks** of the spectral points over operations of
modules that keep all labels. -/
def toRan : imagePoints g (dgOperations X W) ⟶
    Prestack.dgPoints (Prestack.prod (localSystems X W) (markedRan X ι)) :=
  moduleWith (pullback.snd _ _) (m.hasModuleOutput X W)
    (markedSubset (imagePoints_operations X W) m.outputMarks hT)
    ((markedSubset_proj _ _ _).trans (imagePoints_algebras X W))

/-- They keep the dg algebras. -/
theorem toRan_algebra : m.toRan X W hT ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ dgAlgebrasOf X W :=
  moduleWith_algebra _ _ _ _

/-- **Their marks are the marks of the tuples.** -/
theorem toRan_withMarks :
    m.toRan X W hT ≫ Prestack.dgPointsMap (withMarks X W ι) = m.toTuples X W := by
  refine (moduleWith_map _ _ _ _ (markedRan.tuple X ι) ?_).trans ?_
  · rw [markedSubset_tuple]
    exact (markedTuple_proj _ _).trans (imagePoints_algebras X W)
  · refine dgPoints_hom_ext ?_ ?_
    · refine (moduleWith_points _ _ _ _).trans (Eq.trans ?_ (moduleWith_points _ _ _ _).symm)
      exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
        ((pullback.lift_snd _ _ _).trans ((markedSubset_tuple _ _ _).trans
          (pullback.lift_snd _ _ _).symm))
    · exact (moduleWith_algebra _ _ _ _).trans (moduleWith_algebra _ _ _ _).symm

section Value

variable {X W} (d : D) {r : Fin (toFinPtd.obj (g.obj d)).card} {κ : Type u}
  (hr : outputSlot (InfinityCat.Operation.identity (g.obj d) r) = .module)
  (e : Fin (outputSlot (InfinityCat.Operation.identity (g.obj d) r)).labels ≃ κ)

/-- The marked labels over an identity. -/
def markAt (r : Fin (toFinPtd.obj (g.obj d)).card) (i : ι) :
    Fin (outputSlot (InfinityCat.Operation.identity (g.obj d) r)).labels :=
  Fin.cast (congrArg Slot.labels (m.slot_eq d r)).symm (m.mark d i)

omit m in
/-- The tuples over an operation depend on the operation alone. -/
theorem labelledTuples_congr {ρ ρ' : HeckeOperation.{u}} (h : ρ = ρ')
    {hρ : ∀ i j, (outputSlot ρ).SameCluster i j} {hρ' : ∀ i j, (outputSlot ρ').SameCluster i j}
    {e : Fin (outputSlot ρ).labels → κ} {e' : Fin (outputSlot ρ').labels → κ}
    (he : ∀ i i', i.val = i'.val → e i = e' i') :
    labelledTuples X hρ e = labelledTuples X hρ' e' := by
  subst h
  obtain rfl : e = e' := funext fun i => he i i rfl
  rfl

omit m in
/-- The operation of the points over an identity is the image of the identity. -/
theorem identityPoints_fst : identityPoints (dgOperations X W) d r ≫ pullback.fst _ _ =
    SSet.const (nerveEquiv.symm (InfinityCat.Operation.identity (π := g ⋙ toFinPtd) d r)) :=
  pullback.lift_fst _ _ _

omit m in
/-- The points over an identity are tuples of points of the curve. -/
theorem identityPoints_labelledTuples {hρ : ∀ i j, (outputSlot ((InfinityCat.Operation.along g
      toFinPtd).obj (InfinityCat.Operation.identity (π := g ⋙ toFinPtd) d r))).SameCluster i j} :
    identityPoints (dgOperations X W) d r ≫ pullback.snd _ _ ≫ dgPointTuples X W =
      operationTuple X W (sameCluster_of_module hr) e ≫ labelledTuples X hρ e := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans
    ((operationTuple_labelledTuples X W (sameCluster_of_module hr) e).symm.trans
      (congrArg (_ ≫ ·) (labelledTuples_congr ?_ fun i i' h => congrArg e (Fin.ext h))))
  exact congrArg (fun f => (⟨g.obj d, g.obj d, f, r⟩ : HeckeOperation.{u})) (g.map_id d).symm

/-- Over an identity, local systems with further points are those of the tuples. -/
theorem identityPoints_moduleWith {Z : Prestack k} (z : imagePoints g (dgOperations X W) ⟶ Z.points)
    (hz : z ≫ Z.proj = (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k)
    (f : tuplesDeRham X κ ⟶ Z) (h : identityPoints (dgOperations X W) d r ≫ z =
      operationTuple X W (sameCluster_of_module hr) e ≫ Prestack.Hom.points f) :
    identityPoints (dgOperations X W) d r ≫ moduleWith (pullback.snd _ _) (m.hasModuleOutput X W) z
        hz = moduleTuples X W hr e ≫ Prestack.dgPointsMap (Prestack.prod.map (𝟙 _) f) := by
  have hs : identityPoints (g := g) (dgOperations X W) d r ≫ pullback.snd _ _ =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  have hP : HasModuleOutput ((identityPoints (g := g) (dgOperations X W) d r ≫ pullback.snd _ _) ≫
      dgPointTuples X W) := by
    rw [Category.assoc]
    exact (m.hasModuleOutput X W).comp _
  have hz' : (identityPoints (dgOperations X W) d r ≫ z) ≫ Z.proj =
      ((identityPoints (dgOperations X W) d r ≫ pullback.snd _ _) ≫ pullback.snd _ _) ≫
        toAnimated k := by
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hz).trans rfl)
  have hf : (operationTuple X W (sameCluster_of_module hr) e ≫ Prestack.Hom.points f) ≫ Z.proj =
      (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [Category.assoc, Prestack.Hom.points_proj, operationTuple_proj]
  refine (comp_moduleWith _ _ _ _ _ hP hz').trans (Eq.trans ?_
    (moduleWith_map _ _ _ (operationTuple_proj X W _ e) f hf).symm)
  exact moduleWith_congr _ _ _ _ hs h

omit m in
/-- The operation over an identity, with its tuple. -/
theorem identityPoints_condition : (identityPoints (dgOperations X W) d r ≫ pullback.fst _ _) ≫
      nerveMap (InfinityCat.Operation.along g toFinPtd) =
    (identityPoints (dgOperations X W) d r ≫ pullback.snd _ _ ≫ dgPointTuples X W) ≫
      (heckeTuples X).hom ≫ fst _ _ := by
  rw [Category.assoc, imagePoints_operations, ← Category.assoc]

/-- **Over an identity**, the local systems are those with the chosen marks of the tuples. -/
theorem identityPoints_toTuples : identityPoints (dgOperations X W) d r ≫ m.toTuples X W =
    moduleTuples X W hr e ≫ Prestack.dgPointsMap (tupleChange X W (e ∘ m.markAt d r)) := by
  have h : tupleChange X W (e ∘ m.markAt d r) =
      Prestack.prod.map (𝟙 _) (tuplesDiagonal X (e ∘ m.markAt d r)) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (Eq.trans (Category.comp_id _).symm
        (pullback.lift_fst _ _ _).symm))
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)))
  rw [h]
  refine m.identityPoints_moduleWith d hr e _ _ _ ((comp_markedTuple _ _ _
    (identityPoints_condition d)).trans ?_)
  exact markedTuple_labelledTuples (identityPoints_condition d) m.outputMarks
    (sameCluster_of_module (m.outputSlot_eq (.identity (π := g ⋙ toFinPtd) d r))) e
      (identityPoints_fst d) (identityPoints_labelledTuples d hr e)

/-- **Over an identity**, the finite subsets are the sets of entries of the tuples. -/
theorem identityPoints_toRan (hT : KeepsAllLabels (InfinityCat.Operation.along g toFinPtd))
    [Finite κ] [Nonempty κ] : identityPoints (dgOperations X W) d r ≫ m.toRan X W hT =
      moduleTuples X W hr e ≫ Prestack.dgPointsMap (withTuplesMarked X W (e ∘ m.markAt d r)) := by
  have h : withTuplesMarked X W (e ∘ m.markAt d r) =
      Prestack.prod.map (𝟙 _) (tupleMarked X (e ∘ m.markAt d r)) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (Eq.trans (Category.comp_id _).symm
        (pullback.lift_fst _ _ _).symm))
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)))
  rw [h]
  refine m.identityPoints_moduleWith d hr e _ _ _ ((comp_markedSubset _ _ hT _
    (identityPoints_condition d)).trans ?_)
  exact markedSubset_labelledTuples (identityPoints_condition d) m.outputMarks hT
    (sameCluster_of_module (m.outputSlot_eq (.identity (π := g ⋙ toFinPtd) d r))) e e.surjective
      (identityPoints_fst d) (identityPoints_labelledTuples d hr e)

end Value

end Points

end ModuleMarks

end SatakeTheory

end
