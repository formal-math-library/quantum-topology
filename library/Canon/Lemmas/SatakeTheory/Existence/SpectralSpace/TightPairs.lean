import Canon.Lemmas.InfinityCat.PresheafElements
import Canon.Lemmas.LanglandsSpectral.SL.CurveCuttingFunctions
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Classes
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.TouchClasses

/-!
# Pairs whose point touches one class of labels

A point in the graphs of a tuple agrees with each of the points of the tuple on a closed part of
the base.  The pair is tight when the base is not empty and the labels with which it agrees
somewhere are linked by common places of agreement.  These labels then lie in one class of labels
of the tuple, which only depends on the pair up to restriction.

## Main definitions

* `SatakeTheory.agreement X e i`: where the point of the pair `e` agrees with the label `i`.
* `SatakeTheory.IsTight X`: the tight pairs.
* `SatakeTheory.tightClasses X`: the class of labels of a tight pair.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite LanglandsStatement ClassicalLanglands InfinityCat

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The base of a pair. -/
abbrev pairBase (e : (operationPairFunctor X).Elements) : Scheme.{u} :=
  (testScheme e.1.2).left

/-- The map of bases of a map of pairs. -/
abbrev pairBaseMap {e e' : (operationPairFunctor X).Elements} (f : e ⟶ e') :
    pairBase X e' ⟶ pairBase X e :=
  ((algSpec (CommRingCat.of k)).map f.1.2.op).left

/-- The places at which the point of a pair agrees with the point of the tuple at a label. -/
def agreement (e : (operationPairFunctor X).Elements)
    (i : (FactorisationOperation.colour e.1.1).Label) : Set (pairBase X e) :=
  {t | (pairBase X e).fromSpecResidueField t ≫ e.2.down.2.left =
    (pairBase X e).fromSpecResidueField t ≫ (e.2.down.1.1 i).left}

variable {X}

/-- The point of an incident pair agrees somewhere with some label. -/
theorem exists_mem_agreement {e : (operationPairFunctor X).Elements}
    (he : operationIncidenceProperty X e) (t : pairBase X e) : ∃ i, t ∈ agreement X e i := by
  obtain ⟨i, hi⟩ := he.2 t
  rw [Category.id_comp] at hi
  exact ⟨i, hi⟩

/-- The places of agreement are closed. -/
theorem isClosed_agreement [IsSeparated X.hom] (e : (operationPairFunctor X).Elements)
    (i : (FactorisationOperation.colour e.1.1).Label) : IsClosed (agreement X e i) :=
  LanglandsSpectral.isClosed_setOf_fromSpecResidueField_eq X.hom
    ((Over.w e.2.down.2).trans (Over.w (e.2.down.1.1 i)).symm)

/-- The places of agreement restrict. -/
theorem mem_agreement_iff [IsSeparated X.hom] {e e' : (operationPairFunctor X).Elements}
    (f : e ⟶ e') (i : (FactorisationOperation.colour e'.1.1).Label) (t : pairBase X e') :
    t ∈ agreement X e' i ↔
      pairBaseMap X f t ∈ agreement X e (FactorisationOperation.labelMap f.1.1 i) := by
  have h₁ : e'.2.down.2 = (algSpec (CommRingCat.of k)).map f.1.2.op ≫ e.2.down.2 :=
    congrArg (fun x => x.down.2) f.2.symm
  have h₂ : e'.2.down.1.1 i = (algSpec (CommRingCat.of k)).map f.1.2.op ≫
      e.2.down.1.1 (FactorisationOperation.labelMap f.1.1 i) :=
    congrFun (congrArg (fun x => x.down.1.1) f.2.symm) i
  refine Iff.trans ?_ (LanglandsSpectral.fromSpecResidueField_comp_eq_iff X.hom
    ((Over.w e.2.down.2).trans (Over.w (e.2.down.1.1 _)).symm) (pairBaseMap X f) t)
  simp only [agreement, Set.mem_ofPred_eq, h₁, h₂, Over.comp_left]

/-- Labels linked by places of agreement of a restricted pair come from such labels. -/
theorem touchSetoid_map [IsSeparated X.hom] {e e' : (operationPairFunctor X).Elements}
    (f : e ⟶ e') {i j : (FactorisationOperation.colour e'.1.1).Label}
    (h : touchSetoid (agreement X e') i j) :
    touchSetoid (agreement X e) (FactorisationOperation.labelMap f.1.1 i)
      (FactorisationOperation.labelMap f.1.1 j) := by
  induction h with
  | rel i j h =>
    obtain ⟨t, hi, hj⟩ := h
    exact .rel _ _ ⟨pairBaseMap X f t, (mem_agreement_iff f i t).1 hi,
      (mem_agreement_iff f j t).1 hj⟩
  | refl i => exact .refl _
  | symm i j _ h => exact .symm _ _ h
  | trans i j l _ _ h h' => exact .trans _ _ _ h h'

/-- Labels linked by places of agreement lie in one class. -/
theorem labelSetoid_of_touchSetoid {e : (operationPairFunctor X).Elements}
    {i j : (FactorisationOperation.colour e.1.1).Label} (h : touchSetoid (agreement X e) i j) :
    labelSetoid X ((NatTrans.mapElements (operationPairTuple X)).obj e) i j := by
  induction h with
  | rel i j h =>
    obtain ⟨t, hi, hj⟩ := h
    refine .rel _ _ fun h' => h' t PUnit.unit ?_
    rw [Category.id_comp]
    exact hj.symm.trans hi
  | refl i => exact .refl _
  | symm i j _ h => exact .symm _ _ h
  | trans i j l _ _ h h' => exact .trans _ _ _ h h'

variable (X) in
/-- The *tight* pairs: the point lies in the graphs of the tuple, and the labels with which it
agrees somewhere, of which there are some, are linked by common places of agreement. -/
def IsTight : ObjectProperty (operationPairFunctor X).Elements := fun e =>
  operationIncidenceProperty X e ∧ (∃ i, (agreement X e i).Nonempty) ∧
    ∀ i j, (agreement X e i).Nonempty → (agreement X e j).Nonempty →
      touchSetoid (agreement X e) i j

/-- The class of labels of a tight pair. -/
def tightClass {e : (operationPairFunctor X).Elements} (he : IsTight X e) :
    LabelClass X ((NatTrans.mapElements (operationPairTuple X)).obj e) :=
  ⟨Quotient.mk _ he.2.1.choose, he.1.1⟩

/-- The class of a tight pair is that of any label with which it agrees somewhere. -/
theorem tightClass_eq {e : (operationPairFunctor X).Elements} (he : IsTight X e)
    {i : (FactorisationOperation.colour e.1.1).Label} (hi : (agreement X e i).Nonempty) :
    tightClass he = ⟨Quotient.mk _ i, he.1.1⟩ :=
  Subtype.ext (Quotient.sound (labelSetoid_of_touchSetoid
    (he.2.2 _ _ he.2.1.choose_spec hi)))

/-- The class of a restricted tight pair comes from that of the pair. -/
theorem map_tightClass [IsSeparated X.hom] {e e' : (operationPairFunctor X).Elements}
    (he : IsTight X e) (he' : IsTight X e') (f : e ⟶ e') :
    (tightClass he').map ((NatTrans.mapElements (operationPairTuple X)).map f) = tightClass he := by
  obtain ⟨i, t, ht⟩ := he'.2.1
  rw [tightClass_eq he' ⟨t, ht⟩, tightClass_eq he ⟨_, (mem_agreement_iff f i t).1 ht⟩]
  rfl

variable (X) in
/-- The class of labels of a tight pair, as a functor. -/
def tightClasses [IsSeparated X.hom] :
    (IsTight X).FullSubcategory ⥤ PresheafElements (labelClasses X) where
  obj e := ⟨(NatTrans.mapElements (operationPairTuple X)).obj e.1, ⟨tightClass e.2⟩⟩
  map {e e'} f := ⟨(NatTrans.mapElements (operationPairTuple X)).map f.hom,
    congrArg ULift.up (map_tightClass e.2 e'.2 f.hom)⟩

end SatakeTheory
