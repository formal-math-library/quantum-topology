import Canon.Lemmas.MainEquivalence.Families.Proofs.FittingMaps
import Canon.Lemmas.MainEquivalence.Families.Proofs.TupleClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LetterKernels

/-!
# Classes of colours that act on the module

A colour that acts on the module is read at the chains of the operation.  Two colours that go to one
colour are read together: the class of their tensor product is the product of the two classes.

## Main definitions

* `SatakeTheory.MainEquivalence.ColourReadings.acting`: a colour, read at the chains.

## Main results

* `SatakeTheory.MainEquivalence.exists_selectLetters`: the selections of two colours.
* `SatakeTheory.MainEquivalence.toSkeleton_letters`: two colours that go to one colour.
* `SatakeTheory.MainEquivalence.isClassOf_acting`: a colour that is kept has the inverse image of its
  class.
-/

universe u w

open CategoryTheory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open InfinityCat.Operators (IsUniversalArrow)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (mapOperation colourAction)
open SatakeTheory.Tori (pullbackClass_deRhamMap_comp pullbackClass_eq_of_natTrans)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {ρ : Operation π} {Y : RootTuple ρ}
  {i : Fin (π.obj Y.tuple.whole).card} {v : ρ ⟶ Operation.identity Y.tuple.whole i}

/-- The positions of a tuple other than a given one are forgotten. -/
def selectAt (j : Fin Y.tuple.part.card) (hj : Y.tuple.position j = i) (h : Y.pre = v.pre)
    (h' : v.post = Y.post) : Y ⟶ single v where
  map := PartTuple.homMk (𝟙 _) fun x hx => by
    refine (congrArg (Option.bind · _) (congrFun (positionMap_id π _) x)).trans
      (PartTuple.select_ofSet.2 ?_)
    rintro rfl
    exact absurd ((Y.tuple.select_eq_some.2 hj).symm.trans hx) (Option.some_ne_none j)
  pre_map := (Category.comp_id _).trans h
  map_post := (Category.id_comp _).trans h'

/-- The other positions are those that are forgotten. -/
theorem part_selectAt {j : Fin Y.tuple.part.card} (hj : Y.tuple.position j = i) (h : Y.pre = v.pre)
    (h' : v.post = Y.post) (l : Fin Y.tuple.part.card) :
    (part ρ).map (selectAt j hj h h') l = none ↔ Y.tuple.position l ≠ i :=
  Iff.trans (iff_of_eq (congrArg (· = none) (congrArg (Option.bind · _)
    (congrFun (positionMap_id π _) _)))) PartTuple.select_ofSet

end RootTuple

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}

section Acting

variable (R : ColourReadings hlift hfac P) {A : PlainOperator.{u + 1}}
  {Z : HeckeActionOperad.{u + 1}} (p : A.operator ⟶ Z) {i : Fin A.points.index.card}
  (hi : (p.act i).isSome) {K : 𝒳} (hK : P.obj K = A.points)

/-- **A colour that acts on the module**, read at the chains of the operation. -/
abbrev ColourReadings.acting : ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation p).toOperationObj)).HomotopyCategory :=
  (R.read (mapOperation p).toOperationObj).obj
    ⟨RootTuple.single (toActingColour p hi), ⟨A, K, hK⟩, rfl⟩

theorem ColourReadings.acting_index :
    (imagedIndex hlift hfac _).obj (R.acting p hi hK) = FinPtd.of 1 :=
  (Functor.congr_obj (R.read_index _) _).trans (part_single_eq (toActingColour p hi))

end Acting

section Letters

variable {R : ColourReadings hlift hfac P} (hR : R.KeepsSelections)
  {C : FactorisationOperad.{u + 1}} {n : ℕ} {s : C ⟶ (heckeObject n).points}
  (hs : ∀ i, s.index i = some (0 : Fin 1)) {i j : Fin C.index.card} (hij : i ≠ j)
  (hC : ∀ x, x = i ∨ x = j) (hi : ((joinedAction s).hom.act i).isSome)
  (hj : ((joinedAction s).hom.act j).isSome)

include hs hij hC in
/-- **Two colours that go to one colour** are selected one by one. -/
theorem exists_selectLetters :
    ∃ (a : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶
        RootTuple.single (toActingColour (joinedAction s).hom hi))
      (b : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶
        RootTuple.single (toActingColour (joinedAction s).hom hj)),
      (RootTuple.operator _).map a = 𝟙 _ ∧ (RootTuple.operator _).map b = 𝟙 _ ∧
      (∀ x, (RootTuple.part _).map a x = none ↔ (RootTuple.part _).map b x ≠ none) ∧
      ∀ x, (RootTuple.part _).map ((RootTuple.along (toJoined s)).map
        (RootTuple.operation (joinedColours s))) x ≠ none := by
  let ρ := (joinedAction s).toOperationObj
  let Y : RootTuple ρ := (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s))
  have key {l : Fin C.index.card} (hl : ((joinedAction s).hom.act l).isSome) :
      ∃ a : Y ⟶ RootTuple.single (toActingColour (joinedAction s).hom hl),
        (RootTuple.operator ρ).map a = 𝟙 _ ∧ ∀ x, (RootTuple.part ρ).map a x = none ↔
          Y.tuple.position x ≠ Fin.castAdd _ l := by
    have h₁ : positionsMap (PlainOperator.toHecke.map (PlainOperator.besideModule.map s))
        (Fin.castAdd _ l) = some (Fin.castAdd _ (0 : Fin 1)) :=
      (positionsMap_eq_castAdd _ _ _).2 ⟨l, rfl, hs l⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (mt (PartTuple.select_ofSet
      (F := HeckeActionOperad.toFinPtd.{u + 1}) (s := {i | InfinityCat.positionMap _
        (joinedColours s).hom i = some (joinedColours s).root})).1 (not_not.2 h₁))
    have hx' := Y.tuple.select_eq_some.1 hx
    exact ⟨RootTuple.selectAt x hx' (Category.comp_id _) rfl, rfl,
      RootTuple.part_selectAt hx' (Category.comp_id _) rfl⟩
  obtain ⟨a, ha, ha'⟩ := key hi
  obtain ⟨b, hb, hb'⟩ := key hj
  have hY (x : Fin Y.tuple.part.card) : InfinityCat.positionMap HeckeActionOperad.toFinPtd.{u + 1}
      (joinedColours s).hom (Y.tuple.position x) = some (joinedColours s).root :=
    PartTuple.position_mem_ofSet x
  refine ⟨a, b, ha, hb, fun x => ?_, fun x e =>
    PartTuple.select_ofSet.1 ((congrArg (Option.bind · _) (hY x)).symm.trans e) rfl⟩
  obtain ⟨y, hy, -⟩ := (positionsMap_eq_castAdd _ _ _).1 (hY x)
  have hy' {l : Fin C.index.card} : Y.tuple.position x = Fin.castAdd _ l ↔ y = l :=
    ⟨fun h => Fin.castAdd_injective _ _ (hy.trans h), fun h => h ▸ hy.symm⟩
  have hy₁ : y ≠ i ↔ y = j := ⟨(hC y).resolve_left, fun h h' => hij (h'.symm.trans h)⟩
  exact (ha' x).trans ((not_congr hy').trans (hy₁.trans
    ((not_congr (hb' x)).trans (not_not.trans hy')).symm))

variable {hi hj} [CharZero k] {T : 𝒳} (hT : P.obj T = C) {U : ClassicalPrestack k}
  {Φ : (imagedPrestack q hlift hfac (joinedAction s).toOperationObj).toBasedCategory ⥤ᵇ
    U.toBasedCategory} {f g : SheafClasses U.deRham}
  (hf : IsClassOf Φ (R.acting (A := ⟨C, 0⟩) (joinedAction s).hom (i := i) hi hT) f)
  (hg : IsClassOf Φ (R.acting (A := ⟨C, 0⟩) (joinedAction s).hom (i := j) hj hT) g)

include hR hs hij hC hf hg in
/-- **The tensor product of two colours that go to one colour** has the product of their classes. -/
theorem toSkeleton_letters
    {M : sheafColours (imagedPrestack q hlift hfac (joinedAction s).toOperationObj).deRham}
    {m : R.letters hT s ⟶ ((valueColours _).obj M).1} (hm : IsUniversalArrow (valuePositions _) m)
    (hm' : (valuePositions _).IsHomLift ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
      (RootTuple.operation (joinedColours s)))) m) :
    toSkeleton M = pullbackClass (deRhamMap Φ) (f * g) := by
  obtain ⟨a, b, ha, hb, hab, hφ⟩ := exists_selectLetters hs hij hC hi hj
  have h {l : Fin C.index.card} {hl : ((joinedAction s).hom.act l).isSome}
      {c : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶
        RootTuple.single (toActingColour (joinedAction s).hom hl)}
      (hc : (RootTuple.operator _).map c = 𝟙 _) := hR (x := ColourReadings.alone hT) c rfl rfl
        (hc ▸ IsHomLift.id rfl)
  exact hf.toSkeleton_eq hg (h ha) (h hb) hm hm' hφ hab

end Letters

variable {R : ColourReadings hlift hfac P} (hR : R.IsRead) {A A' : PlainOperator.{u + 1}}
  {Z Z' : HeckeActionOperad.{u + 1}} {p : A.operator ⟶ Z} {p' : A'.operator ⟶ Z'}
  (o : mapOperation p ⟶ mapOperation p') {g : A ⟶ A'} (ho : o.pre = PlainOperator.toHecke.map g)
  {i : Fin A.points.index.card} {j : Fin A'.points.index.card} (hj : IsKeptColour g j)
  (hij : (PlainOperator.colours.map g).index i = some j) (hi : (p.act i).isSome)
  (hj' : (p'.act j).isSome) {K K' : 𝒳} (hK : P.obj K = A.points) (hK' : P.obj K' = A'.points)
  {a : K ⟶ K'} (ha : P.IsStronglyCocartesian (PlainOperator.colours.map g) a)

include hR ho hj hij ha in
/-- **A colour that is kept** acts on a part of the chains. -/
theorem ColourReadings.IsRead.nonempty_acting_iso : Nonempty (R.acting p hi hK ≅
      (pullImaged (ModuleOperation.toOperation.map o)).obj (R.acting p' hj' hK')) := by
  let u := ModuleOperation.toOperation.map o
  let w : (mapOperation p).toOperationObj ⟶
    Operation.identity (π := HeckeActionOperad.toFinPtd.{u + 1}) A'.operator (Fin.castAdd _ j) :=
      u ≫ toActingColour p' hj'
  let b : (⟨A, K, hK⟩ : BaseChange PlainOperator.colours P) ⟶ ⟨A', K', hK'⟩ :=
    ⟨g, a, ha.toIsHomLift⟩
  have hi' : ∀ l, positionsMap (PlainOperator.toHecke.map g) l = some (Fin.castAdd _ j) →
      l = Fin.castAdd _ i := fun l hl => by
    obtain ⟨x, rfl, hx⟩ := (positionsMap_eq_castAdd _ _ _).1 hl
    obtain ⟨y, hy, -⟩ := hj
    exact congrArg _ (((hy x).1 hx).trans ((hy i).1 hij).symm)
  let f : RootTuple.single (toActingColour p hi) ⟶ RootTuple.single w :=
    RootTuple.singleHom (PlainOperator.toHecke.map g) hi'
      ((Category.id_comp _).trans (ho.symm.trans (Category.comp_id _).symm))
      ((congrArg (· ≫ (p' ≫ o.post)) ho.symm).trans o.fac)
  have := hR.isIso_read rfl b ha hj (toActingColour p hi) w f (IsHomLift.map _ b)
  exact ⟨@asIso _ _ _ _ _ this ≪≫ eqToIso (Functor.congr_obj (R.moveBase_read u)
    ⟨RootTuple.single (toActingColour p' hj'), ⟨A', K', hK'⟩, rfl⟩)⟩

section Classes

variable [CharZero k] {U : ModuleOperation.{u + 1} → ClassicalPrestack k}
  (Φ : ∀ ρ : ModuleOperation.{u + 1}, (imagedPrestack q hlift hfac
    (ModuleOperation.toOperation.obj ρ)).toBasedCategory ⥤ᵇ (U ρ).toBasedCategory)
  (t : ∀ {ρ σ : ModuleOperation.{u + 1}} (_ : ρ ⟶ σ),
    (U ρ).toBasedCategory ⥤ᵇ (U σ).toBasedCategory)
  (α : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), Nonempty ((Φ ρ).comp (t o) ⟶
    (imagedAlong (ModuleOperation.toOperation.map o)).comp (Φ σ)))

include α hR ho hj hij ha in
/-- Classes of colours that act. -/
theorem isClassOf_acting {f : SheafClasses (U (mapOperation p')).deRham}
    (h : IsClassOf (Φ _) (R.acting p' hj' hK') f) :
    IsClassOf (Φ _) (R.acting p hi hK) (pullbackClass (deRhamMap (t o)) f) := by
  obtain ⟨i⟩ := hR.nonempty_acting_iso o ho hj hij hi hj' hK hK' ha
  obtain ⟨β⟩ := α o
  exact (h.pull β).of_iso i

end Classes

end SatakeTheory.MainEquivalence

end
