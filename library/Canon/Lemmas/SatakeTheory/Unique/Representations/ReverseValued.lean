import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Reverse
import Canon.Lemmas.SatakeTheory.Unique.Representations.ValuedTuples

/-!
# The points at the labels do not see the orders of operations

A tuple of points over an operation and its labels depend on the output and on the maps of labels
alone.  So the spaces of tuples with a point of a prestack at each label have an involution over the
one that turns the orders of all operations round; it fixes the simplices over fixed chains of
operations.

## Main definitions and results

* `SatakeTheory.reverseValued X W`: the involution of the spaces.
* `SatakeTheory.reverseValued_app_eq`: it fixes the simplices over fixed chains.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A label, over the operation with its orders turned round. -/
def reverseTupleLabels : PresheafElements (tupleLabels X) ⥤ PresheafElements (tupleLabels X) where
  obj c := ⟨(reverseElements X).obj c.base, c.elt⟩
  map f := ⟨(reverseElements X).map f.1, f.2⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext ((reverseElements X).map_comp f.1 g.1)

/-- Turning round twice changes no label. -/
theorem reverseTupleLabels_comp_self : reverseTupleLabels X ⋙ reverseTupleLabels X = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The labels over the tuples, with the orders turned round. -/
def reverseLabelsOver : (labelsOver X).left ⟶ (labelsOver X).left :=
  pullback.map _ _ _ _ (reverseTuples X) (nerveMap (reverseTupleLabels X))
    (nerveMap (reverseElements X)) (reverseTuples_tupleNerve X).symm rfl

/-- The labels lie over the tuples. -/
theorem reverseLabelsOver_hom :
    reverseLabelsOver X ≫ (labelsOver X).hom = (labelsOver X).hom ≫ reverseTuples X :=
  pullback.lift_fst _ _ _

/-- The chain of labels. -/
theorem reverseLabelsOver_snd : reverseLabelsOver X ≫ pullback.snd (tupleNerve X)
      (nerveMap (PresheafElements.proj (tupleLabels X))) =
    pullback.snd _ _ ≫ nerveMap (reverseTupleLabels X) :=
  pullback.lift_snd _ _ _

/-- Turning round the labels twice changes nothing. -/
theorem reverseLabelsOver_comp_self : reverseLabelsOver X ≫ reverseLabelsOver X = 𝟙 _ :=
  pullbackMap_comp_self (b := nerveMap (reverseTupleLabels X)) (c := nerveMap (reverseElements X))
    (reverseTuples_tupleNerve X).symm rfl (reverseTuples_comp_self X)
    (congrArg nerveMap (reverseTupleLabels_comp_self X))

/-- A label over a fixed operation is fixed. -/
theorem reverseTupleLabels_obj_eq (c : PresheafElements (tupleLabels X))
    (h : reverseOperation.obj c.base.1.1 = c.base.1.1) : (reverseTupleLabels X).obj c = c := by
  obtain ⟨⟨⟨⟨src, tgt, hom, root⟩, A⟩, x⟩, c⟩ := c
  have h' : reverseOrders.map hom = hom := eq_of_heq (Operation.mk.inj h).2.2.1
  exact congrArg (fun f =>
    (⟨⟨(⟨src, tgt, f, root⟩, A), x⟩, c⟩ : PresheafElements (tupleLabels X))) h'

variable {X} {n : ℕ}

/-- **Labels over fixed chains of operations are fixed.** -/
theorem reverseLabelsOver_app_eq {c : (labelsOver X).left _⦋n⦌}
    (h : (nerveMap reverseOperation).app _
        (((labelsOver X).hom ≫ (operationTuples X).hom ≫ fst _ _).app _ c) =
      ((labelsOver X).hom ≫ (operationTuples X).hom ≫ fst _ _).app _ c) :
    (reverseLabelsOver X).app _ c = c := by
  have ht := reverseTuples_app_eq (t := (labelsOver X).hom.app _ c) h
  refine variablePower.pullbackPoint_ext _ _ ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseLabelsOver_hom X) _) c).trans ht
  · have hc := variablePower.app_snd_pullback (tupleNerve X)
      (nerveMap (PresheafElements.proj (tupleLabels X))) c
    have hπ : (nerveMap (reverseElements X)).app _ ((nerveMap (PresheafElements.proj
          (tupleLabels X))).app _ ((pullback.snd (tupleNerve X) _).app _ c)) =
        (nerveMap (PresheafElements.proj (tupleLabels X))).app _
          ((pullback.snd (tupleNerve X) _).app _ c) :=
      (congrArg _ hc).trans (((ConcreteCategory.congr_hom (NatTrans.congr_app
        (reverseTuples_tupleNerve X) _) _).symm.trans
          (congrArg ((tupleNerve X).app _) ht)).trans hc.symm)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseLabelsOver_snd X) _) c).trans ?_
    refine PresheafElements.chain_ext (tupleLabels X) _ _ hπ (reverseTupleLabels_obj_eq X _ ?_)
    exact congrArg (fun s : ComposableArrows (operationTupleFunctor X).Elements n =>
      (s.obj (Fin.last n)).1.1) hπ

variable (X) (W : Prestack k)

/-- **The spaces of tuples with a point at each label do not see the orders of operations.** -/
def reverseValued : (valuedTuples X W).left ⟶ (valuedTuples X W).left :=
  variablePower.twist (reverseLabelsOver_hom X) (reverseTuples_comp_self X)
    (reverseTuples_hom_assoc X _)

/-- The involution turns the orders of the operation round. -/
theorem reverseValued_toOperation : reverseValued X W ≫ valuedTuples.toOperation X W =
    valuedTuples.toOperation X W ≫ nerveMap reverseOperation :=
  congrArg ((valuedTuples X W).hom ≫ · ≫ fst _ _) (reverseTuples_hom X)

/-- The involution keeps the algebra. -/
theorem reverseValued_toAlgebras :
    reverseValued X W ≫ valuedTuples.toAlgebras X W = valuedTuples.toAlgebras X W :=
  congrArg ((valuedTuples X W).hom ≫ · ≫ snd _ _) (reverseTuples_hom X)

/-- It is an involution. -/
theorem reverseValued_comp_self : reverseValued X W ≫ reverseValued X W = 𝟙 _ :=
  variablePower.twist_comp_self _ _ _ (reverseLabelsOver_comp_self X)

variable {X W}

/-- **Points over fixed chains of operations are fixed.** -/
theorem reverseValued_app_eq {x : (valuedTuples X W).left _⦋n⦌}
    (h : (nerveMap reverseOperation).app _ ((valuedTuples.toOperation X W).app _ x) =
      (valuedTuples.toOperation X W).app _ x) : (reverseValued X W).app _ x = x := by
  refine variablePower.twist_app_eq _ _ _ x (reverseTuples_app_eq h) fun {m} θ z hz => ?_
  induction m using Opposite.rec with | _ m =>
  induction m using SimplexCategory.rec with | _ m =>
  refine reverseLabelsOver_app_eq ?_
  have hz' : (((labelsOver X).hom ≫ (operationTuples X).hom ≫ fst _ _).app (op ⦋m⦌) z) =
      (nerve FactorisationOperation).map θ ((valuedTuples.toOperation X W).app _ x) :=
    (congrArg (((operationTuples X).hom ≫ fst _ _).app (op ⦋m⦌)) hz).trans
      (NatTrans.naturality_apply ((operationTuples X).hom ≫ fst _ _) θ _)
  rw [hz']
  exact (NatTrans.naturality_apply (nerveMap reverseOperation) θ _).trans
    (congrArg ((nerve FactorisationOperation).map θ) h)

end SatakeTheory

end
