import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Labels

/-!
# The labels over one colour with one cluster

Over the parts of the tuple with one colour, of Hecke kind with `n + 1` labels in one cluster, a
label stays, so over spaces of tuples over these parts each `i` gives a label.

## Main definitions

* `SatakeTheory.wholeLabel p t h i`: the label `i`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)

/-- The label `i` of a tuple over a part of the one-colour tuple. -/
def wholeLabelFunctor (i : Fin (n + 1)) :
    (wholePartOperation k n ⋙ operationTupleFunctor X).Elements ⥤
      PresheafElements (tupleLabels X) where
  obj e := ⟨(elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)).obj e,
    ⟨⟨i, rfl⟩⟩⟩
  map f := ⟨(elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)).map f, rfl⟩
  map_id e := PresheafElements.hom_ext ((elementsPrecomp (wholePartOperation k n)
    (operationTupleFunctor X)).map_id e)
  map_comp f g := PresheafElements.hom_ext ((elementsPrecomp (wholePartOperation k n)
    (operationTupleFunctor X)).map_comp f g)

/-- The point at the label `i` is the marked one. -/
theorem wholeLabelFunctor_incidence (i : Fin (n + 1)) :
    wholeLabelFunctor X n i ⋙ labelIncidenceFunctor X = markedIncidenceFunctor X n i :=
  rfl

variable {X n} {K : SSet.{u + 1}}
  (p : K ⟶ nerve (SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n)))
  (t : K ⟶ (operationTuples X).left)
  (h : p ≫ nerveMap (SubOperation.toOperation (wholeVertex n)) =
    t ≫ (operationTuples X).hom ≫ fst _ _)

variable (k n) in
/-- The operations and algebras of the chains of parts. -/
private theorem wholePartChains_operation :
    wholePartChains (k := k) n ≫ nerveMap (wholePartOperation k n) =
      nerveMap (SubOperation.toOperation (wholeVertex n)) ▷ animatedAlgebras k ≫ reducedChains := by
  rw [reducedChains, ← whisker_exchange_assoc, wholePartChains, Category.assoc]
  exact congrArg (_ ◁ animatedAlgebras.reducedPiZero k ≫ ·)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

include h in
/-- A tuple over a part of the one-colour tuple has the operation and the algebra of the part. -/
theorem wholeTuple_condition : lift p (t ≫ operationTuples.toAlgebras X) ≫ wholePartChains n ≫
    nerveMap (wholePartOperation k n) =
      (t ≫ tupleNerve X) ≫ nerveMap (CategoryOfElements.π (operationTupleFunctor X)) := by
  have e : tupleNerve X ≫ nerveMap (CategoryOfElements.π (operationTupleFunctor X)) =
      (operationTuples X).hom ≫ reducedChains := pullback.condition.symm
  have e' : lift (t ≫ (operationTuples X).hom ≫ fst _ _) (t ≫ operationTuples.toAlgebras X) =
      t ≫ (operationTuples X).hom := by
    rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [wholePartChains_operation, lift_whiskerRight_assoc, h, e', Category.assoc, Category.assoc, e]

/-- A tuple over a part of the one-colour tuple. -/
def wholeTuple : K ⟶
    (nerveElements (wholePartChains n) (wholePartOperation k n ⋙ operationTupleFunctor X)).left :=
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  pullback.lift (lift p (t ≫ operationTuples.toAlgebras X)) (t ≫ tupleNerve X)
    (wholeTuple_condition p t h) ≫ inv (nerveElementsPrecomp (wholePartChains n)
      (wholePartOperation k n) (operationTupleFunctor X))

/-- The chain of the tuple is that of the given one. -/
theorem wholeTuple_snd : wholeTuple p t h ≫ pullback.snd _ _ ≫
      nerveMap (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)) =
    t ≫ tupleNerve X := by
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  rw [wholeTuple, Category.assoc]
  erw [← nerveElementsPrecomp_snd (wholePartChains n) (wholePartOperation k n)
    (operationTupleFunctor X), IsIso.inv_hom_id_assoc, pullback.lift_snd]

/-- The part and the tuple of a point of the spaces on which representations live. -/
theorem wholePartPoints_condition (BG : Prestack k) :
    pullback.fst _ _ ≫ nerveMap (SubOperation.toOperation (wholeVertex n)) =
      (wholePartPoints.point X BG n ≫ (representationPoints X BG).hom) ≫
        (operationTuples X).hom ≫ fst _ _ :=
  pullback.condition.trans ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)

/-- The tuple of a point of the spaces on which representations live. -/
theorem wholePartTuple_eq (BG : Prestack k) : wholePartTuple X BG n =
    wholeTuple (pullback.fst _ _) (wholePartPoints.point X BG n ≫ (representationPoints X BG).hom)
      (wholePartPoints_condition BG) := by
  rw [wholePartTuple, wholeTuple]
  congr 1

/-- The label `i` of tuples over the parts of the one-colour tuple. -/
def wholeLabel (i : Fin (n + 1)) : K ⟶ (labelsOver X).left :=
  pullback.lift t (wholeTuple p t h ≫ pullback.snd _ _ ≫ nerveMap (wholeLabelFunctor X n i))
    (by
      refine (wholeTuple_snd p t h).symm.trans ?_
      rw [Category.assoc, Category.assoc]
      rfl)

/-- The label is one of the tuple. -/
theorem wholeLabel_hom (i : Fin (n + 1)) : wholeLabel p t h i ≫ (labelsOver X).hom = t :=
  pullback.lift_fst _ _ _

/-- The label only depends on the part and the tuple. -/
theorem wholeLabel_congr {p' : K ⟶ nerve (SubOperation FactorisationOperad.toFinPtd.{u + 1}
    (wholeVertex.{u} n))} {t' : K ⟶ (operationTuples X).left} (hp : p = p') (ht : t = t')
    (h' : p' ≫ nerveMap (SubOperation.toOperation (wholeVertex n)) =
      t' ≫ (operationTuples X).hom ≫ fst _ _) (i : Fin (n + 1)) :
    wholeLabel p t h i = wholeLabel p' t' h' i := by
  subst hp ht
  rfl

/-- Labels restrict along maps. -/
theorem comp_wholeLabel {K' : SSet.{u + 1}} (g : K' ⟶ K) (i : Fin (n + 1)) :
    g ≫ wholeLabel p t h i = wholeLabel (g ≫ p) (g ≫ t) (by
      rw [Category.assoc, h, Category.assoc]) i := by
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  have key : g ≫ wholeTuple p t h = wholeTuple (g ≫ p) (g ≫ t) (by
      rw [Category.assoc, h, Category.assoc]) := by
    rw [wholeTuple, wholeTuple, ← Category.assoc]
    congr 1
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, comp_lift, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, wholeLabel, wholeLabel, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, wholeLabel, wholeLabel, pullback.lift_snd, pullback.lift_snd, ← key,
      Category.assoc]

/-- The marked point is the point of the tuple at the label. -/
theorem markedPoint_eq (BG : Prestack k) (i : Fin (n + 1)) : pointMark X BG n i =
    wholeLabel (pullback.fst _ _) (wholePartPoints.point X BG n ≫ (representationPoints X BG).hom)
      (wholePartPoints_condition BG) i ≫ (labelIncidence X).left := by
  refine pullback.hom_ext (f := reducedChains (k := k))
    (g := nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X))) ?_ ?_
  · have h₁ : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
      pullback.lift_fst _ _ _
    have h₂ {T : SSet.{u + 1}} {q q' : T ⟶ (operationIncidence X).left}
        (e : q ≫ (operationIncidence X).hom = q' ≫ (operationIncidence X).hom) :
        q ≫ pullback.fst _ _ = q' ≫ pullback.fst _ _ := by
      rw [← h₁]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (operationTuples X).hom) e).trans (Category.assoc _ _ _))
    refine h₂ ((pointMark_hom X BG n i).trans ?_)
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (labelIncidence X)))).trans
      (wholeLabel_hom _ _ _ i)).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (wholePartTuple X BG n ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (wholeLabel _ _ _ i ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
    rw [wholePartTuple_eq]
    generalize wholeTuple (X := X) (n := n) _ _ _ = g
    rw [Category.assoc, Category.assoc]
    rfl

end SatakeTheory
