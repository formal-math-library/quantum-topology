import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.Delooping
import Canon.Lemmas.StatementNotions.WittDelooping.WittWeakProduct

/-!
# The Witt space and its tensor product

The tensor product over `sVect` makes the classes of maps to the Witt space groups.  They are the
classes of loops of a connected superspace, the classifying space of the Witt category with its
tensor product.  This is the superspace of degree five of the spectrum `sW`, whose superspace of
degree four is the Witt space.  Its reduced classes with a trivial anomaly are supercohomology
modulo the point.

## Main results

* `StatementNotions.exists_productDelooping_modPoint`: the classification.
-/

open CategoryTheory HigherCat TensorCat StatementNotions Opposite FurtherProofs
open FurtherProofs.MultifusionClassification

noncomputable section

namespace HigherFusion.PreWittObject

/-- A natural transformation by dense embeddings. -/
def liftTrans {A : Type*} [Category* A] {F G : A ⥤ PreWittObject.{0, 0} ℂ}
    (t : F ⋙ forget ⟶ G ⋙ forget) (ht : ∀ a, WittObject.IsDense (t.app a)) : F ⟶ G where
  app a := ⟨t.app a, ht a⟩
  naturality _ _ f := Subtype.ext (t.naturality f)

/-- The inclusion of a product in its completion, on linear Gray categories. -/
def toProductIndexed : WittObject.toIndexed.prod WittObject.toIndexed ⋙ IndexedCat.over ⟶
    WittObject.productIndexed ℂ :=
  (WittObject.toIndexed.prod WittObject.toIndexed ⋙ IndexedCat.over).whiskerLeft
    IndexedCat.arrowSummandsInclusion

/-- The inclusion of a product in its completion. -/
def toProductTrans : ofWitt.prod ofWitt ⋙ product ⟶ WittObject.product ⋙ ofWitt :=
  liftTrans toProductIndexed fun _ => IndexedCat.isDenseEmbedding_inclusion _

end HigherFusion.PreWittObject

namespace StatementNotions

open HigherFusion PreWittObject

/-- **Supercohomology modulo the point consists of the reduced classes of `sW` with a trivial
anomaly**, naturally in the finite supergroup.  The reduced classes are the pairs of Definition V.1,
p. 24 of johnson-freyd-classification-topological-orders, and `sW` is the spectrum of Remark V.2.

The superspace of degree five is `W`.  By `γ` it is the classifying space of the Witt category with
its tensor product over `sVect`, before the completion by summands of 1-morphisms.  Its loops are
the Witt space `witt ℂ`, and the elements of `h` are the classes of maps to them.  Their sum is the
tensor product: `StatementNotions.ProductDelooping.exists_add_eq`.  The bijection `b` carries the
class `r a` of an element `a` to the trivial anomaly with the trivialisation `a`. -/
theorem exists_productDelooping_modPoint :
    ∃ (h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1})
      (W : ProductDelooping (@WittObject.product_map_parity ℂ _ _ _) h)
      (γ : barSpace PreWittObject.weakProduct.monoid ⟶ W.space)
      (r : ∀ S, h.obj (op (classifyingSuperspace S)) →+ SupercohomologyModPoint S)
      (b : ∀ S, SupercohomologyModPoint S ≃ W.AnomalyFreeClass S),
      IsEquivariantWeakEquivalence γ ∧ (witt ℂ).AreEquivalent (loopSuperspace W.zero) ∧
      (∀ S, Function.Surjective (r S)) ∧ (∀ S a, (b S (r S a)).1 = W.toReduced a) ∧
      ∀ {S T : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom S T) ω,
        (b S (SupercohomologyModPoint.pullback φ ω)).1 =
          Delooping.ReducedClass.pullback _ φ (b T ω).1 := by
  obtain ⟨h, W, γ, hγ⟩ := PreWittObject.weakProduct.exists_productDelooping (ι := ofWitt)
    (hF := WittObject.product_map_parity) (fun _ => rfl)
      (isWeakEquivalence_nerveMap_of_zigzag ofWitt complete (.of_inv toCompletion)
        (.of_inv toComplete)) toProductTrans
  have hW : (witt ℂ).AreEquivalent (loopSuperspace W.zero) :=
    ((Relation.EqvGen.rel _ _ ⟨_, isEquivariantWeakEquivalence_chosenToWitt⟩).symm).trans _ _ _
      ((Relation.EqvGen.rel _ _ ⟨_, isEquivariantWeakEquivalence_chosenToObjects⟩).trans _ _ _
        (.rel _ _ ⟨_, W.isEquivariantWeakEquivalence_toLoops⟩))
  obtain ⟨r, b, H⟩ := W.exists_equiv_anomalyFreeClass W.classesIso hW
  exact ⟨h, W, γ, r, b, hγ, hW, H⟩

end StatementNotions
