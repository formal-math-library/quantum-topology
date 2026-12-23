import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.SatakeTheory.Existence.Haar.RestrictedElements
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Labels

/-!
# Labels of operations

The labels of a tuple of points are those of the output of its operation.  So a family of points of
the spectral space takes a value in `W` at each label of its operations.

## Main definitions and results

* `SatakeTheory.labelPresheaf`: the presheaf of labels.
* `SatakeTheory.isPullback_labelsOver`: labels of tuples are labels of their operations.
* `SatakeTheory.labelValue`: the value of a family of points at a label of its operations.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

/-- The labels of the operations with Hecke output, as a presheaf; the others have none. -/
def labelPresheaf : FactorisationOperation.{u + 1}ᵒᵖ ⥤ Type (u + 1) where
  obj ρ := ULift.{u + 1} {_i : FactorisationOperation.Label ρ.unop //
    (FactorisationOperation.colour ρ.unop).isHecke = true}
  map f := ↾fun i => ⟨⟨FactorisationOperation.labelMap f.unop i.down.1,
    isHecke_of_hom f.unop i.down.2⟩⟩
  map_id ρ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨i, hi⟩⟩ => congrArg ULift.up (Subtype.ext ?_)
    exact FactorisationOperation.labelMap_id i
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨i, hi⟩⟩ => congrArg ULift.up (Subtype.ext ?_)
    exact FactorisationOperation.labelMap_comp (f := g.unop) (g := f.unop) i

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The operation of a tuple. -/
abbrev tupleOperation : (operationTupleFunctor X).Elements ⥤ FactorisationOperation.{u + 1} :=
  CategoryOfElements.π _ ⋙ CategoryTheory.Prod.fst _ _

/-- The operation of a tuple is that over which it lies. -/
theorem operationTuples_hom_fst :
    (operationTuples X).hom ≫ fst _ _ = tupleNerve X ≫ nerveChange (tupleOperation X) :=
  congrArg (· ≫ nerveChange (CategoryTheory.Prod.fst _ _)) (pullback.condition
    (f := reducedChains (k := k)) (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))))

/-- **The labels of tuples** are labels of their operations. -/
theorem isPullback_labelsOver :
    IsPullback (pullback.snd _ _ ≫
        nerveChange (restrictElements (tupleOperation X) labelPresheaf))
      (labelsOver X).hom (nerveMap (PresheafElements.proj labelPresheaf))
      ((operationTuples X).hom ≫ fst _ _) := by
  rw [operationTuples_hom_fst]
  exact (IsPullback.of_hasPullback (tupleNerve X) (nerveMap (PresheafElements.proj
    (tupleLabels X)))).flip.paste_horiz
      (isPullback_restrictElements (tupleOperation X) labelPresheaf)

/-- Every class is that of a label. -/
theorem surjective_labelClassFunctor : Function.Surjective (labelClassFunctor X).obj := by
  rintro ⟨b, ⟨⟨q, hq⟩⟩⟩
  induction q using Quotient.inductionOn with | h i => exact ⟨⟨b, ⟨⟨i, hq⟩⟩⟩, rfl⟩

variable {X} in
/-- Where the labels are separate they are known from their classes. -/
theorem eq_of_labelClassFunctor_eq {e e' : PresheafElements (tupleLabels X)}
    (he : (FactorisationOperation.colour e.base.1.1).cluster = ⊥)
    (h : (labelClassFunctor X).obj e = (labelClassFunctor X).obj e') : e = e' := by
  obtain ⟨b, ⟨⟨i, hi⟩⟩⟩ := e
  obtain ⟨b', ⟨⟨i', hi'⟩⟩⟩ := e'
  obtain rfl : b = b' := congrArg PresheafElements.base h
  have h' : labelSetoid X b i i' :=
    Quotient.exact (congrArg (fun c => c.down.1) (eq_of_heq (PresheafElements.mk.inj h).2))
  refine congrArg (fun i => PresheafElements.mk (P := tupleLabels X) b ⟨i⟩) (Subtype.ext ?_)
  clear h
  induction h' with
  | rel i j h =>
    by_contra hij
    exact h (b.2.down.2 i j (by rw [he]; exact hij))
  | refl i => rfl
  | symm i j _ ih => exact (ih he).symm
  | trans i j l _ _ ih ih' => exact (ih he).trans (ih' he)

variable {X} in
/-- Labels of tuples with separate labels are known from their classes. -/
theorem eq_of_labelClass_eq {z z' : (labelsOver X).left _⦋0⦌}
    (hz : (FactorisationOperation.colour (nerveEquiv ((pullback.snd (tupleNerve X)
      (nerveMap (PresheafElements.proj (tupleLabels X)))).app _ z)).base.1.1).cluster = ⊥)
    (h : (labelClass X).left.app _ z = (labelClass X).left.app _ z') : z = z' := by
  have h₁ : (labelClass X).left ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : (labelClass X).left ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (labelClassFunctor X) := pullback.lift_snd _ _ _
  have key := (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) z).symm.trans
    ((congrArg _ h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) z'))
  refine app_ext_of_isPullback (IsPullback.of_hasPullback (tupleNerve X)
    (nerveMap (PresheafElements.proj (tupleLabels X)))) ?_
      (nerveEquiv.injective (eq_of_labelClassFunctor_eq hz (congrArg
        (fun c : ComposableArrows (PresheafElements (labelClasses X)) 0 => c.obj 0) key)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) z).symm.trans
    ((congrArg _ h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) z'))

/-- Every class of labels of a tuple is that of a label. -/
theorem exists_app_labelClass_eq (z : (classesOver X).left _⦋0⦌) :
    ∃ z' : (labelsOver X).left _⦋0⦌, (labelClass X).left.app _ z' = z := by
  obtain ⟨e, he⟩ := surjective_labelClassFunctor X (nerveEquiv ((pullback.snd (tupleNerve X)
    (nerveMap (PresheafElements.proj (labelClasses X)))).app _ z))
  have h₁ : (labelClass X).left ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : (labelClass X).left ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (labelClassFunctor X) := pullback.lift_snd _ _ _
  obtain ⟨z', h, h'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (tupleNerve X)
    (nerveMap (PresheafElements.proj (tupleLabels X)))) ((classesOver X).hom.app _ z)
    (nerveEquiv.symm e) ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := tupleNerve X) (g := nerveMap (PresheafElements.proj (labelClasses X)))) _) z).trans
        ((congrArg ((nerveMap (PresheafElements.proj (labelClasses X))).app _)
          ((nerveEquiv.symm_apply_apply _).symm.trans (congrArg nerveEquiv.symm he.symm)))))
  refine ⟨z', app_ext_of_isPullback (IsPullback.of_hasPullback (tupleNerve X)
    (nerveMap (PresheafElements.proj (labelClasses X)))) ?_ ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) z').trans h
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) z').trans ?_
    refine (congrArg ((nerveMap (labelClassFunctor X)).app _) h').trans ?_
    exact (congrArg nerveEquiv.symm he).trans (nerveEquiv.symm_apply_apply _)

section Class

variable {X} {K L : SSet.{u + 1}} (t : K ⟶ (operationTuples X).left)
  (y : K ⟶ nerve (PresheafElements labelPresheaf))
  (w : t ≫ (operationTuples X).hom ≫ fst _ _ = y ≫ nerveMap (PresheafElements.proj _))

/-- The class of a label of the operations of a family of tuples. -/
def classAt : K ⟶ (classesOver X).left :=
  (isPullback_labelsOver X).lift y t w.symm ≫ (labelClass X).left

/-- It is a class of labels of the tuples. -/
theorem classAt_hom : classAt t y w ≫ (classesOver X).hom = t :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (labelClass X))).trans
    ((isPullback_labelsOver X).lift_snd _ _ _))

/-- The class in a subfamily. -/
theorem comp_classAt (f : L ⟶ K) {t' : L ⟶ (operationTuples X).left}
    {y' : L ⟶ nerve (PresheafElements labelPresheaf)} (ht : f ≫ t = t') (hy : f ≫ y = y')
    (w' : t' ≫ (operationTuples X).hom ≫ fst _ _ = y' ≫ nerveMap (PresheafElements.proj _)) :
    f ≫ classAt t y w = classAt t' y' w' := by
  subst ht hy
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (labelClass X).left)
    ((isPullback_labelsOver X).hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      ((isPullback_labelsOver X).lift_fst _ _ _)).trans
        ((isPullback_labelsOver X).lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      ((isPullback_labelsOver X).lift_snd _ _ _)).trans
        ((isPullback_labelsOver X).lift_snd _ _ _).symm)

end Class

section Constant

variable {X} {K : SSet.{u + 1}} {t : K ⟶ (operationTuples X).left}
  {ρ : FactorisationOperation.{u + 1}}
  (ht : t ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ))

/-- A label of an operation, at all points of a space. -/
abbrev constLabel (K : SSet.{u + 1}) (j : labelPresheaf.obj (op ρ)) :
    K ⟶ nerve (PresheafElements labelPresheaf.{u}) :=
  SSet.const (nerveEquiv.symm ⟨ρ, j⟩)

variable (K) in
/-- It lies over the operation. -/
theorem constLabel_proj (j : labelPresheaf.obj (op ρ)) :
    constLabel K j ≫ nerveMap (PresheafElements.proj _) = SSet.const (nerveEquiv.symm ρ) :=
  SSet.const_comp (nerveEquiv.symm (PresheafElements.mk ρ j))
    (nerveMap (PresheafElements.proj labelPresheaf))

include ht in
theorem constLabel_condition (j : labelPresheaf.obj (op ρ)) :
    t ≫ (operationTuples X).hom ≫ fst _ _ =
      constLabel K j ≫ nerveMap (PresheafElements.proj _) :=
  ht.trans (constLabel_proj K j).symm

/-- **The classes of labels over one operation** with separate labels are its labels. -/
theorem existsUnique_classAt (hρ : (FactorisationOperation.colour ρ).cluster = ⊥) (x : K _⦋0⦌)
    (z : (classesOver X).left _⦋0⦌) (hz : (classesOver X).hom.app _ z = t.app _ x) :
    ∃! j, (classAt t (constLabel K j) (constLabel_condition ht j)).app _ x = z := by
  obtain ⟨z, rfl⟩ := exists_app_labelClass_eq X z
  have hz' : (labelsOver X).hom.app _ z = t.app _ x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (labelClass X)) _) z).symm.trans hz
  let l := fun j => (isPullback_labelsOver X).lift (constLabel K j) t
    (constLabel_condition ht j).symm
  obtain ⟨v, hv⟩ := nerveEquiv.symm.surjective ((pullback.snd _ _ ≫
    nerveChange (restrictElements (tupleOperation X) labelPresheaf)).app _ z)
  have hb : v.base = ρ := nerveEquiv.symm.injective
    ((congrArg ((nerveMap (PresheafElements.proj labelPresheaf)).app _) hv).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_labelsOver X).w _) z).trans
        ((congrArg (((operationTuples X).hom ≫ fst _ _).app _) hz').trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app ht _) x).trans (const_app_zero _ _)))))
  obtain ⟨_, j⟩ := v
  obtain rfl := hb
  have hl₁ : ∀ j, _ = _ := fun j => ConcreteCategory.congr_hom (NatTrans.congr_app
    ((isPullback_labelsOver X).lift_fst (constLabel K j) t
      (constLabel_condition ht j).symm) (op ⦋0⦌)) x
  have hl₂ : ∀ j, _ = _ := fun j => ConcreteCategory.congr_hom (NatTrans.congr_app
    ((isPullback_labelsOver X).lift_snd (constLabel K j) t
      (constLabel_condition ht j).symm) (op ⦋0⦌)) x
  refine ⟨j, congrArg ((labelClass X).left.app _) (app_ext_of_isPullback (isPullback_labelsOver X)
    (a := (l j).app _ x) (b := z) ?_ ?_), fun j' hj' => ?_⟩
  · exact (hl₁ j).trans ((const_app_zero _ _).trans hv)
  · exact (hl₂ j).trans hz'.symm
  · have h₁ : (pullback.snd _ _ ≫ nerveChange (restrictElements (tupleOperation X)
        labelPresheaf)).app _ ((l j').app _ x) = nerveEquiv.symm ⟨_, j'⟩ :=
      (hl₁ j').trans (const_app_zero _ _)
    have h₂ := eq_of_labelClass_eq (z := (l j').app _ x) (z' := z) ((congrArg
      (fun c : ComposableArrows (PresheafElements labelPresheaf) 0 =>
        (FactorisationOperation.colour (c.obj 0).base).cluster = ⊥) h₁).mpr hρ) hj'
    exact eq_of_heq (PresheafElements.mk.inj (nerveEquiv.symm.injective
      (h₁.symm.trans ((congrArg _ h₂).trans hv.symm)))).2

end Constant

section Value

variable {X} {W : Prestack k} {K L : SSet.{u + 1}} (g : K ⟶ (spectralSpace X W).left)
  (y : K ⟶ nerve (PresheafElements labelPresheaf))
  (w : g ≫ spectralSpace.toOperation X W = y ≫ nerveMap (PresheafElements.proj _))

/-- **The value at a label** of the operations of a family of points of the spectral space. -/
def labelValue : K ⟶ W.points :=
  pullback.lift g (classAt (g ≫ (spectralSpace X W).hom) y ((Category.assoc _ _ _).trans w))
    (classAt_hom _ _ _).symm ≫ spectralSpace.value X W

/-- The value is that at the class of the label. -/
theorem labelValue_eq {t : K ⟶ (operationTuples X).left} (hg : g ≫ (spectralSpace X W).hom = t)
    (w' : t ≫ (operationTuples X).hom ≫ fst _ _ = y ≫ nerveMap (PresheafElements.proj _)) :
    labelValue g y w = pullback.lift g (classAt t y w') (hg.trans (classAt_hom _ _ _).symm) ≫
      spectralSpace.value X W := by
  subst hg
  rfl

/-- The value lies over the algebra. -/
theorem labelValue_proj : labelValue g y w ≫ W.proj = g ≫ spectralSpace.toAlgebras X W := by
  rw [labelValue, Category.assoc, spectralSpace.value_proj, pullback.lift_fst_assoc]

/-- The value in a subfamily. -/
theorem comp_labelValue (f : L ⟶ K) {g' : L ⟶ (spectralSpace X W).left}
    {y' : L ⟶ nerve (PresheafElements labelPresheaf)} (hg : f ≫ g = g') (hy : f ≫ y = y')
    (w' : g' ≫ spectralSpace.toOperation X W = y' ≫ nerveMap (PresheafElements.proj _)) :
    f ≫ labelValue g y w = labelValue g' y' w' := by
  subst hg hy
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spectralSpace.value X W)
    (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((comp_classAt _ _ _ f (Category.assoc _ _ _).symm rfl _).trans
        (pullback.lift_snd _ _ _).symm))

end Value

end SatakeTheory
