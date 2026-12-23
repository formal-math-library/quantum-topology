import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.OneOperation

/-!
# The tuples over one operation

The tuples over an operation are an open part of the power `(X^I)_dR` of the curve for its labels
`I`, and for a Hecke output their incidences are those of the power.

## Main definitions and results

* `SatakeTheory.operationPower`: the tuples over one operation, `operationPower.toTuples` and
  `operationPower.toPower` their maps.
* `SatakeTheory.operationPower.isPullback_toTuples`: they are the tuples over the operation.
* `SatakeTheory.operationPower.isPullback_incidenceToPower`, `isPullback_incidenceToIncidence`: the
  incidences.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory.RanTuples

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (ρ : FactorisationOperation.{u + 1})

variable (k) in
/-- An algebra with one operation. -/
@[reducible] def withOperation : CommAlgCat.{u} k ⥤ OperationWithAlgebra k :=
  Functor.prod' ((Functor.const _).obj ρ) (𝟭 _)

/-- Its chains. -/
theorem atOperation_reducedChains :
    atOperation k ρ ≫ reducedChains (k := k) =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (withOperation k ρ) := by
  ext d z
  rfl

/-- The tuples over one operation. -/
def operationPower : Over (animatedAlgebras k) :=
  nerveElements (animatedAlgebras.reducedPiZero k) (withOperation k ρ ⋙ operationTupleFunctor X)

namespace operationPower

/-- The tuples over one operation as tuples over the operations. -/
def tupleElements : (withOperation k ρ ⋙ operationTupleFunctor X).Elements ⥤
    (operationTupleFunctor X).Elements where
  obj e := ⟨(ρ, e.1), e.2⟩
  map f := ⟨(𝟙 _, f.1), f.2⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

theorem tupleElements_π :
    tupleElements X ρ ⋙ CategoryOfElements.π (operationTupleFunctor X) =
      CategoryOfElements.π _ ⋙ withOperation k ρ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

theorem withOperation_obj_injective : Function.Injective (withOperation k ρ).obj :=
  fun _ _ h => congrArg Prod.snd h

instance : (withOperation k ρ).Faithful where
  map_injective h := congrArg Prod.snd h

theorem isPullback_tupleElements :
    IsPullback (nerveMap (tupleElements X ρ)) (nerveMap (CategoryOfElements.π _))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))
      (nerveMap (withOperation k ρ)) := by
  refine isPullback_nerveMap (tupleElements_π X ρ) (withOperation_obj_injective ρ) ?_ ?_ ?_
  · rintro ⟨R, x⟩ ⟨R', x'⟩ h
    obtain rfl : R = R' := congrArg (fun e : (operationTupleFunctor X).Elements => e.1.2) h
    exact congrArg (Sigma.mk R) (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨⟨ρ', R⟩, x⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ' = ρ ∧ R = R' := Prod.ext_iff.1 h
    exact ⟨⟨R, x⟩, rfl⟩
  · intro a b g f h
    have h' : f.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact ⟨⟨g, (congrArg (fun q => (operationTupleFunctor X).map q _) h').symm.trans f.2⟩, rfl⟩

/-- The tuples over one operation among those over all operations. -/
def toTuples : (operationPower X ρ).left ⟶ (operationTuples X).left :=
  chainsLift (atOperation_reducedChains ρ) (tupleElements_π X ρ)

/-- They are the tuples over the operation. -/
theorem isPullback_toTuples :
    IsPullback (toTuples X ρ) (operationPower X ρ).hom (operationTuples X).hom (atOperation k ρ) :=
  isPullback_chainsLift _ _ (isPullback_tupleElements X ρ)

/-- The labels of an operation. -/
@[reducible] def Labels : Type u :=
  LanglandsTheory.RanTuples.Labels (FactorisationOperation.colour ρ).size

/-- The tuples over one operation as tuples of the power. -/
def powerTransformation :
    withOperation k ρ ⋙ operationTupleFunctor X ⟶ tupleFunctor X (Labels ρ) where
  app _ := ↾fun x => ⟨fun i => x.down.1 i.down⟩

/-- The tuples over one operation in the power of the curve. -/
def toPower : (operationPower X ρ).left ⟶ (tuplesDeRham X (Labels ρ)).points :=
  (elementsOverMap _ (powerTransformation X ρ)).left

/-- The incidences of the tuples over one operation, as pairs of a tuple and an incidence of the
power. -/
@[reducible] def incidencePairs : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  elementPairs (incidenceTuple X (Labels ρ)) (powerTransformation X ρ)

/-- The incidences over the tuples over one operation. -/
def incidence : Over (operationPower X ρ).left :=
  Over.mk (elementsOverMap (animatedAlgebras.reducedPiZero k)
    (elementPairs.snd (incidenceTuple X (Labels ρ)) (powerTransformation X ρ))).left

/-- They are incidences of the power. -/
def incidenceToPower : (incidence X ρ).left ⟶ (incidenceDeRham X (Labels ρ)).left :=
  (elementsOverMap (animatedAlgebras.reducedPiZero k)
    (elementPairs.fst (incidenceTuple X (Labels ρ)) (powerTransformation X ρ))).left

/-- **The incidences are those of the power.** -/
theorem isPullback_incidenceToPower :
    IsPullback (incidenceToPower X ρ) (incidence X ρ).hom (incidenceDeRham X (Labels ρ)).hom
      (toPower X ρ) := by
  refine .of_iso_pullback ⟨?_⟩ (@asIso _ _ _ _ _ (isIso_elementPairsComparison
    (animatedAlgebras.reducedPiZero k) (incidenceTuple X (Labels ρ)) (powerTransformation X ρ)))
      (elementPairsComparison_fst _ _ _) (elementPairsComparison_snd _ _ _)
  have h := congrArg CommaMorphism.left
    (congrArg (elementsOverMap (animatedAlgebras.reducedPiZero k))
      (elementPairs.condition (incidenceTuple X (Labels ρ)) (powerTransformation X ρ)))
  rwa [elementsOverMap_comp, elementsOverMap_comp] at h

variable {ρ} (hρ : (FactorisationOperation.colour ρ).isHecke = true)

variable (ρ) in
/-- The incidences over one operation among the tuples with a further point. -/
def pairElements : (incidencePairs X ρ).Elements ⥤ (operationPairFunctor X).Elements where
  obj e := ⟨(ρ, e.1), ⟨(e.2.1.2.down, e.2.1.1.down.1.2)⟩⟩
  map f := ⟨(𝟙 _, f.1), by
    have h := congrArg Subtype.val f.2
    exact congrArg ULift.up (Prod.ext (congrArg (fun z => z.2.down) h)
      (congrArg (fun z => z.1.down.1.2) h))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- The incidences over one operation with Hecke output among those over all operations. -/
def incidenceElements :
    (incidencePairs X ρ).Elements ⥤ (operationIncidenceProperty X).FullSubcategory :=
  (operationIncidenceProperty X).lift (pairElements X ρ) fun e => ⟨hρ, fun t => by
    obtain ⟨i, hi⟩ := e.2.1.1.down.2 t
    refine ⟨i.down, hi.trans ?_⟩
    have h := congrFun (congrArg ULift.down e.2.2) i
    exact congrArg (fun x : testScheme e.1 ⟶ X =>
      (testScheme e.1).left.fromSpecResidueField t ≫ 𝟙 _ ≫ x.left) h⟩

theorem incidenceElements_π :
    incidenceElements X hρ ⋙ (operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X) =
      CategoryOfElements.π (incidencePairs X ρ) ⋙ withOperation k ρ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

theorem isPullback_incidenceElements :
    IsPullback (nerveMap (incidenceElements X hρ))
      (nerveMap (CategoryOfElements.π (incidencePairs X ρ)))
      (nerveMap ((operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X))) (nerveMap (withOperation k ρ)) := by
  refine isPullback_nerveMap (incidenceElements_π X hρ) (withOperation_obj_injective ρ) ?_ ?_ ?_
  · rintro ⟨R, x⟩ ⟨R', x'⟩ h
    obtain rfl : R = R' := congrArg (fun e => e.1.1.2) h
    have h' := eq_of_heq (Sigma.mk.inj
      (congrArg (fun e : (operationIncidenceProperty X).FullSubcategory => e.obj) h)).2
    have h₂ : x.1.2 = x'.1.2 := congrArg (fun z : (operationPairFunctor X).obj (ρ, R) =>
      (ULift.up z.down.1 : (operationTupleFunctor X).obj (ρ, R))) h'
    have h₁ : x.1.1.down.1.2 = x'.1.1.down.1.2 := congrArg (fun z => z.down.2) h'
    refine congrArg (Sigma.mk R) (Subtype.ext (Prod.ext (congrArg ULift.up (Subtype.ext
      (Prod.ext ?_ h₁))) h₂))
    exact congrArg ULift.down (x.2.trans ((congrArg _ h₂).trans x'.2.symm))
  · rintro ⟨⟨⟨ρ', R⟩, x⟩, hx⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ' = ρ ∧ R = R' := Prod.ext_iff.1 h
    exact ⟨⟨R, ⟨(⟨⟨(fun i => x.down.1.1 i.down, x.down.2),
      fun t => let ⟨i, hi⟩ := hx.2 t; ⟨⟨i⟩, hi⟩⟩⟩, ⟨x.down.1⟩), rfl⟩⟩, rfl⟩
  · intro a b g f h
    have h' : f.hom.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    have e := (congrArg (fun q => (operationPairFunctor X).map q _) h').symm.trans f.hom.2
    have e₂ : ((withOperation k ρ ⋙ operationTupleFunctor X).map g) a.2.1.2 = b.2.1.2 :=
      congrArg (fun z : (operationPairFunctor X).obj (ρ, b.1) =>
        (ULift.up z.down.1 : (operationTupleFunctor X).obj (ρ, b.1))) e
    refine ⟨⟨g, Subtype.ext (Prod.ext (congrArg ULift.up (Subtype.ext (Prod.ext ?_
      (congrArg (fun z => z.down.2) e)))) e₂)⟩, rfl⟩
    exact congrArg ULift.down ((((incidenceTuple X (Labels ρ)).naturality_apply g a.2.1.1).trans
      (congrArg _ a.2.2)).trans ((((powerTransformation X ρ).naturality_apply g a.2.1.2).symm.trans
        (congrArg _ e₂)).trans b.2.2.symm))

/-- The incidences over one operation with Hecke output among those over all operations. -/
def incidenceToIncidence : (incidence X ρ).left ⟶ (operationIncidence X).left :=
  chainsLift (atOperation_reducedChains ρ) (incidenceElements_π X hρ)

theorem incidenceToIncidence_comm :
    incidenceToIncidence X hρ ≫ (operationIncidence X).hom =
      (incidence X ρ).hom ≫ toTuples X ρ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
    exact (congrArg (· ≫ _) (Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k)
      (elementPairs.snd (incidenceTuple X (Labels ρ)) (powerTransformation X ρ))))).symm.trans
        (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
    rfl

/-- **The incidences over an operation with Hecke output.** -/
theorem isPullback_incidenceToIncidence :
    IsPullback (incidenceToIncidence X hρ) (incidence X ρ).hom (operationIncidence X).hom
      (toTuples X ρ) := by
  refine IsPullback.of_bot ?_ (incidenceToIncidence_comm X hρ) (isPullback_toTuples X ρ)
  have e₁ : (incidence X ρ).hom ≫ (operationPower X ρ).hom =
      pullback.fst (animatedAlgebras.reducedPiZero k)
        (nerveMap (CategoryOfElements.π (incidencePairs X ρ))) :=
    pullback.lift_fst _ _ _
  have e₂ : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  rw [e₁, e₂]
  exact isPullback_chainsLift _ _ (isPullback_incidenceElements X hρ)

end operationPower

end SatakeTheory

end
