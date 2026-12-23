import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.IncidenceSpectrum
import Canon.Lemmas.SatakeTheory.OneLabel.Incidence

/-!
# Tuples whose labels have one point as soon as they meet

Over such a tuple each class of labels has one point, which is an incidence, and a tight incidence
is the point at its class.

## Main definitions and results

* `SatakeTheory.HasSeparatePoints X`: the tuples.
* `SatakeTheory.classPoint`: the points at classes.
* `SatakeTheory.tightToClass_classPoint`: tight incidences are points at classes.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The tuples whose labels have one point as soon as they meet. -/
def HasSeparatePoints : ObjectProperty (operationTupleFunctor X).Elements := fun e =>
  ∀ i j : TupleLabel X e, LabelsMeet X e i j → e.2.down.1 i = e.2.down.1 j

/-- The point of a tuple at a label of a class. -/
def pointOfClass (e : (operationTupleFunctor X).Elements) (c : LabelClass X e) :
    (algSpec (CommRingCat.of k)).obj (op e.1.2) ⟶ X :=
  e.2.down.1 c.1.out

namespace HasSeparatePoints

variable {e e' : (operationTupleFunctor X).Elements} (he : HasSeparatePoints X e)
include he

/-- Restrictions of such tuples are such tuples. -/
theorem of_hom (f : e ⟶ e') : HasSeparatePoints X e' := fun i j h => by
  rw [point_tupleLabelMap f i, point_tupleLabelMap f j, he _ _ (h.map f)]

/-- The labels of a class have one point. -/
theorem point_eq {i j : TupleLabel X e} (h : labelSetoid X e i j) :
    e.2.down.1 i = e.2.down.1 j := by
  induction h with
  | rel i j h => exact he i j h
  | refl i => rfl
  | symm i j _ h => exact h.symm
  | trans i j l _ _ h h' => exact h.trans h'

/-- The point at a class is that at each of its labels. -/
theorem pointOfClass_mk (i : TupleLabel X e)
    (hi : (FactorisationOperation.colour e.1.1).isHecke = true) :
    pointOfClass e ⟨Quotient.mk _ i, hi⟩ = e.2.down.1 i :=
  he.point_eq (Quotient.mk_out (s := labelSetoid X e) i)

/-- The points at classes restrict. -/
theorem pointOfClass_map (f : e ⟶ e') (c : LabelClass X e') :
    (algSpec (CommRingCat.of k)).map f.1.2.op ≫ pointOfClass e (c.map f) = pointOfClass e' c := by
  obtain ⟨c, hc⟩ := c
  induction c using Quotient.inductionOn with | h i =>
  rw [(he.of_hom f).pointOfClass_mk, point_tupleLabelMap f i]
  exact congrArg (_ ≫ ·) (he.pointOfClass_mk (tupleLabelMap f i) _)

end HasSeparatePoints

variable (X) in
/-- The classes of labels of tuples whose labels have one point as soon as they meet. -/
def separateClasses : ObjectProperty (PresheafElements (labelClasses X)) := fun c =>
  HasSeparatePoints X c.base

/-- The point at a class is incident. -/
theorem operationIncidenceProperty_class (e : (operationTupleFunctor X).Elements)
    (c : LabelClass X e) :
    operationIncidenceProperty X ⟨e.1, ⟨(e.2.down, pointOfClass e c)⟩⟩ :=
  ⟨c.2, fun _ => ⟨c.1.out, by simp [pointOfClass]⟩⟩

variable (X) in
/-- The point at a class, as a functor. -/
def classIncidenceFunctor :
    (separateClasses X).FullSubcategory ⥤ (operationIncidenceProperty X).FullSubcategory where
  obj c := ⟨_, operationIncidenceProperty_class c.1.base c.1.elt.down⟩
  map {c c'} f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ f.hom.1.1
    (congrArg ULift.up (Prod.ext (congrArg ULift.down f.hom.1.2)
      ((congrArg (fun t => (algSpec (CommRingCat.of k)).map f.hom.1.1.2.op ≫
        pointOfClass c.1.base t) (congrArg ULift.down f.hom.2).symm).trans
          (c.2.pointOfClass_map f.hom.1 c'.1.elt.down)))))

variable (X) in
/-- The classes of labels over tuples whose labels have one point as soon as they meet. -/
def separateClassesOver : (classesOver X).left.Subcomplex :=
  fullSubcomplex _ {c | separateClasses X (nerveEquiv ((pullback.snd (tupleNerve X)
    (nerveMap (PresheafElements.proj (labelClasses X)))).app _ c))}

variable (X) in
/-- The chains of such classes. -/
def separateChains :
    (separateClassesOver X : SSet.{u + 1}) ⟶ nerve (separateClasses X).FullSubcategory :=
  toNerveFull.{u, u + 1} (separateClasses X) ((separateClassesOver X).ι ≫ pullback.snd _ _)
    fun c => (vertex_mem_fullSubcomplex_iff c.1).1 c.2

/-- The chains of classes lie over the chains of tuples. -/
theorem separateChains_proj :
    separateChains X ≫ nerveMap ((separateClasses X).ι ⋙ PresheafElements.proj (labelClasses X)) =
      ((separateClassesOver X).ι ≫ (classesOver X).hom) ≫ tupleNerve X :=
  have h : separateChains X ≫ nerveMap (separateClasses X).ι =
      (separateClassesOver X).ι ≫ pullback.snd _ _ := toNerveFull_ι.{u, u + 1} _ _ _
  ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (PresheafElements.proj
    (labelClasses X))) h).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm))))

variable (X) in
/-- The point at a class, over the tuples. -/
def classIncidence :
    Over.mk ((separateClassesOver X).ι ≫ (classesOver X).hom) ⟶ operationIncidence X :=
  Over.homMk (pullback.lift (((separateClassesOver X).ι ≫ (classesOver X).hom) ≫
      (operationTuples X).hom) (separateChains X ≫ nerveMap (classIncidenceFunctor X)) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.condition
          (f := reducedChains (k := k))
            (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))))).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) separateChains_proj.symm).trans
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm))))
    (by
      refine pullback.hom_ext (f := reducedChains (k := k))
        (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))) ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
        exact pullback.lift_fst _ _ _
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        exact (Category.assoc _ _ _).trans separateChains_proj)


/-- Maps into the incidences over the same tuples with the same points at vertices are equal. -/
theorem incidence_ext_of_points {M : SSet.{u + 1}} {f g : M ⟶ (operationIncidence X).left}
    (h : f ≫ (operationIncidence X).hom = g ≫ (operationIncidence X).hom)
    (h₀ : ∀ m : M _⦋0⦌, (LanglandsSpectral.pairPointFunctor X).obj (incidentPair (f.app _ m)) =
      (LanglandsSpectral.pairPointFunctor X).obj (incidentPair (g.app _ m))) : f = g := by
  have key : ∀ a : M ⟶ (operationIncidence X).left,
      (a ≫ LanglandsSpectral.incidencePoints X) ≫ nerveMap (CategoryOfElements.π _) =
        (a ≫ (operationIncidence X).hom) ≫ ((operationTuples X).hom ≫ reducedChains) ≫
          nerveMap (CategoryTheory.Prod.snd _ _) := fun a => by
    simp only [Category.assoc]
    refine congrArg (a ≫ ·) ?_
    rw [← reassoc_of% LanglandsSpectral.incidencePairs_π X]
    rfl
  have first : ∀ (a : M ⟶ (operationIncidence X).left) {d : SimplexCategoryᵒᵖ} (z : M.obj d),
      ((a ≫ LanglandsSpectral.incidencePoints X).app d z : ComposableArrows _ _).obj 0 =
        nerveEquiv ((a ≫ LanglandsSpectral.incidencePoints X).app _ (vertexOf z 0)) := by
    intro a d z
    rw [← vertexOf_app]
    rfl
  refine LanglandsSpectral.incidence_hom_ext h (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun z => LanglandsSpectral.elements_chain_ext ?_ ?_))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((key f).trans ((congrArg (· ≫ _) h).trans (key g).symm)) d) z
  · exact (first f z).trans ((h₀ _).trans (first g z).symm)


/-- The point of a tight pair over a reduced algebra is that at its class, when labels have one
point as soon as they meet. -/
theorem pointOfClass_tightClass [IsSeparated X.hom] {e : (operationPairFunctor X).Elements}
    (he : IsTight X e)
    (hs : HasSeparatePoints X ((NatTrans.mapElements (operationPairTuple X)).obj e))
    [_root_.IsReduced e.1.2] :
    pointOfClass ((NatTrans.mapElements (operationPairTuple X)).obj e) (tightClass he) =
      e.2.down.2 := by
  obtain ⟨i, hi⟩ := he.2.1
  rw [tightClass_eq he hi]
  refine (hs.pointOfClass_mk i he.1.1).trans (Eq.symm ?_)
  refine OneLabel.eq_of_liesInGraphs (ι := {j // (agreement X e j).Nonempty})
    (x := fun j => e.2.down.1.1 j.1) (i := ⟨i, hi⟩) (fun j => ?_) fun t => ?_
  · exact hs.point_eq (labelSetoid_of_touchSetoid (he.2.2 _ _ j.2 hi))
  · obtain ⟨j, hj⟩ := he.1.2 t
    exact ⟨⟨j, t, by rwa [Category.id_comp] at hj⟩, hj⟩

/-- Over a nonempty base the point at a class of labels is tight. -/
theorem isTight_class (e : (operationTupleFunctor X).Elements) (c : LabelClass X e)
    [h : Nonempty (testScheme e.1.2).left] :
    IsTight X ⟨e.1, ⟨(e.2.down, pointOfClass e c)⟩⟩ := by
  have key : ∀ j, (agreement X ⟨e.1, ⟨(e.2.down, pointOfClass e c)⟩⟩ j).Nonempty →
      touchSetoid (agreement X ⟨e.1, ⟨(e.2.down, pointOfClass e c)⟩⟩) c.1.out j :=
    fun j ⟨t, ht⟩ => .rel _ _ ⟨t, rfl, ht⟩
  exact ⟨operationIncidenceProperty_class e c, ⟨c.1.out, h.elim fun t => ⟨t, rfl⟩⟩,
    fun j l hj hl => .trans _ _ _ (.symm _ _ (key j hj)) (key l hl)⟩

/-- The class of the point at a class of labels is that class. -/
theorem tightClass_pointOfClass (e : (operationTupleFunctor X).Elements) (c : LabelClass X e)
    [h : Nonempty (testScheme e.1.2).left]
    (ht : IsTight X ⟨e.1, ⟨(e.2.down, pointOfClass e c)⟩⟩) : tightClass ht = c :=
  (tightClass_eq ht (i := c.1.out) (h.elim fun t => ⟨t, rfl⟩)).trans
    (Subtype.ext (Quotient.out_eq c.1))


/-- The class of labels of a vertex of the classes. -/
abbrev classElement (c : (classesOver X).left _⦋0⦌) : PresheafElements (labelClasses X) :=
  nerveEquiv ((pullback.snd (tupleNerve X)
    (nerveMap (PresheafElements.proj (labelClasses X)))).app _ c)

/-- The pair of the point at a class of labels. -/
theorem incidentPair_class (c : (separateClassesOver X : SSet.{u + 1}) _⦋0⦌) :
    incidentPair ((classIncidence X).left.app _ c) = ⟨(classElement c.1).base.1,
      ⟨((classElement c.1).base.2.down, pointOfClass _ (classElement c.1).elt.down)⟩⟩ :=
  congrArg (fun m : (separateClassesOver X : SSet.{u + 1}) ⟶
    nerve (operationIncidenceProperty X).FullSubcategory => (nerveEquiv (m.app _ c)).1)
      (pullback.lift_snd _ _ _)

/-- The class of labels of a tight incidence. -/
theorem classElement_tight [IsSeparated X.hom] (z : (tightIncidences X : SSet.{u + 1}) _⦋0⦌) :
    classElement ((classOfTight X).app _ z) = (tightClasses X).obj
      (nerveEquiv ((tightChains X).app _ z)) :=
  congrArg (fun m : (tightIncidences X : SSet.{u + 1}) ⟶
    nerve (PresheafElements (labelClasses X)) => nerveEquiv (m.app _ z)) (pullback.lift_snd _ _ _)

/-- The point at a class of labels, with its algebra. -/
abbrev classElementPoint (c : PresheafElements (labelClasses X)) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  ⟨c.base.1.2, pointOfClass c.base c.elt.down⟩

/-- The point of a tight pair over a reduced algebra is that at its class, with its algebra. -/
theorem classElementPoint_tight [IsSeparated X.hom] (e : (IsTight X).FullSubcategory)
    (hs : HasSeparatePoints X ((NatTrans.mapElements (operationPairTuple X)).obj e.1))
    (hr : _root_.IsReduced e.1.1.2) :
    classElementPoint ((tightClasses X).obj e) = (LanglandsSpectral.pairPointFunctor X).obj e.1 :=
  congrArg (Sigma.mk e.1.1.2) (pointOfClass_tightClass e.2 hs)

/-- The ring under an incidence is zero exactly when the base is empty. -/
theorem nontrivial_incidentRing_iff (z : (operationIncidence X).left _⦋0⦌) :
    Nontrivial (incidentRing z) ↔ Nonempty (pairBase X (incidentPair z)) :=
  PrimeSpectrum.nonempty_iff_nontrivial.symm.trans
    (isHomeomorph_pairRing z).homeomorph.nonempty_congr.symm


/-- The tuple of a class of labels. -/
theorem classElement_base (c : (classesOver X).left _⦋0⦌) :
    OneLabel.tupleAt X ((classesOver X).hom.app _ c) = (classElement c).base :=
  congrArg (fun m : (classesOver X).left ⟶ nerve (operationTupleFunctor X).Elements =>
    nerveEquiv (m.app _ c)) pullback.condition

/-- The class of a tight pair that is the point at a class of labels. -/
theorem tightClasses_class [IsSeparated X.hom] {c : PresheafElements (labelClasses X)}
    [h : Nonempty (testScheme c.base.1.2).left] {p : (operationPairFunctor X).Elements}
    (hc : p = ⟨c.base.1, ⟨(c.base.2.down, pointOfClass c.base c.elt.down)⟩⟩) (hp : IsTight X p) :
    (tightClasses X).obj ⟨p, hp⟩ = c := by
  subst hc
  exact congrArg (fun K : LabelClass X c.base =>
    PresheafElements.mk (P := labelClasses X) c.base ⟨K⟩)
      (tightClass_pointOfClass c.base c.elt.down hp)

/-- The tuple of an incidence is that of its pair. -/
theorem tupleAt_incidence (z : (operationIncidence X).left _⦋0⦌) :
    OneLabel.tupleAt X ((operationIncidence X).hom.app _ z) =
      (NatTrans.mapElements (operationPairTuple X)).obj (incidentPair z) :=
  congrArg (fun m : (operationIncidence X).left ⟶ nerve (operationTupleFunctor X).Elements =>
    nerveEquiv (m.app _ z)) (incidentChains_tuple X).symm

section Maps

variable {T : SSet.{u + 1}} {t : T ⟶ (operationTuples X).left}
  (ht : ∀ d : T _⦋0⦌, HasSeparatePoints X (OneLabel.tupleAt X (t.app _ d)))

/-- The classes over such tuples are among those of separate ones. -/
def toSeparateClasses : pullback t (classesOver X).hom ⟶ (separateClassesOver X : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (pullback.snd _ _) (range_le_fullSubcomplex _ fun y => by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := t) (g := (classesOver X).hom)) (op ⦋0⦌)) y
    have h := ht ((pullback.fst t (classesOver X).hom).app _ y)
    exact (congrArg (HasSeparatePoints X) ((congrArg (OneLabel.tupleAt X) e).trans
      (classElement_base _))).mp h)


/-- The points at the classes over such tuples. -/
def classPoint : pullback t (classesOver X).hom ⟶ (operationIncidence X).left :=
  toSeparateClasses ht ≫ (classIncidence X).left

/-- They lie over the tuples. -/
theorem classPoint_hom :
    classPoint ht ≫ (operationIncidence X).hom = pullback.fst t (classesOver X).hom ≫ t :=
  (Category.assoc _ _ _).trans ((congrArg (toSeparateClasses ht ≫ ·)
    (Over.w (classIncidence X))).trans ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans
      pullback.condition.symm))

/-- The point at a class, with its algebra. -/
theorem incidentPair_classPoint (y : pullback t (classesOver X).hom _⦋0⦌) :
    (LanglandsSpectral.pairPointFunctor X).obj (incidentPair ((classPoint ht).app _ y)) =
      classElementPoint (classElement ((pullback.snd t (classesOver X).hom).app _ y)) :=
  congrArg (LanglandsSpectral.pairPointFunctor X).obj (incidentPair_class _)

variable [IsSeparated X.hom]

variable (t) in
/-- The classes of the tight incidences over a map to the tuples. -/
def tightToClass : pullback t ((tightIncidences X).ι ≫ (operationIncidence X).hom) ⟶
    pullback t (classesOver X).hom :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ classOfTight X)
    (by rw [Category.assoc, classOfTight_hom, pullback.condition])

/-- A tight incidence is the point at its class. -/
theorem tightToClass_classPoint :
    tightToClass t ≫ classPoint ht = pullback.snd _ _ ≫ (tightIncidences X).ι := by
  have h₁ : tightToClass t ≫ pullback.fst t (classesOver X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have h₂ : tightToClass t ≫ pullback.snd t (classesOver X).hom =
    pullback.snd _ _ ≫ classOfTight X := pullback.lift_snd _ _ _
  refine incidence_ext_of_points ?_ fun y => ?_
  · rw [Category.assoc, Category.assoc, classPoint_hom, reassoc_of% h₁, pullback.condition]
  · let z := (pullback.snd t ((tightIncidences X).ι ≫ (operationIncidence X).hom)).app _ y
    refine (incidentPair_classPoint ht _).trans ?_
    refine (congrArg (fun c => classElementPoint (classElement c))
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) y)).trans ?_
    refine (congrArg classElementPoint (classElement_tight z)).trans ?_
    have e : OneLabel.tupleAt X (t.app _ ((pullback.fst t _).app _ y)) =
        (NatTrans.mapElements (operationPairTuple X)).obj (incidentPair z.1) :=
      (congrArg (fun m : pullback t ((tightIncidences X).ι ≫ (operationIncidence X).hom) ⟶ _ =>
        OneLabel.tupleAt X (m.app _ y)) pullback.condition).trans (tupleAt_incidence z.1)
    refine classElementPoint_tight _ ?_ ?_
    · exact (congrArg (HasSeparatePoints X) e).mp (ht _)
    · exact (congrArg (fun c : (operationTupleFunctor X).Elements => _root_.IsReduced c.1.2) e).mp
        (OneLabel.isReduced_tupleAt _)


end Maps

end SatakeTheory
