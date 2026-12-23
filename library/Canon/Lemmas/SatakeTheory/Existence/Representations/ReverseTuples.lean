import Canon.Lemmas.SatakeTheory.Existence.FamilyReversal
import Canon.Lemmas.SatakeTheory.Existence.Representations.TupleExchange
import Canon.Lemmas.SatakeTheory.Existence.Representations.TupleHomotopy

/-!
# The monoidal functor to a family that does not see the orders of operations

Let a family over the operators have an involution that turns the orders of operations round, and
let it act on the objects over chains of steps by the chains alone.  Then the monoidal functor from
representations to the objects over one label of the family is commutative.

## Main result

* `SatakeTheory.StepTuple.isExchanged_toFamily`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace SatakeTheory.StepTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {V : W.Subcomplex}
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
  {Q A : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} {g : nerve (ComoduleTuple k H) ⟶ Q}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) q g) {a : A ⟶ nerve FactorisationOperad.{u + 1}}
  (E : chainObjects ω V q ⟶ A) (hE : E ≫ a = chainObjects.toChain q ≫ (chainsInto ω V).ι)
  [Quasicategory A] (hEc : ∀ x : (chainObjects ω V q) _⦋1⦌,
    IsCoCartesianEdge q ((chainObjects.toObject q).app _ x) → IsCoCartesianEdge a (E.app _ x))
  (ha : HasTuples (indexFunctor a)) {r : A ⟶ A} (hr : r ≫ a = a ≫ nerveMap reverseOrders)
  (hinv : r ≫ r = 𝟙 A) (hfix : ∀ {d : SimplexCategoryᵒᵖ} (x : A.obj d),
    (nerveMap reverseOrders).app d (a.app d x) = a.app d x → r.app d x = x)
  (hrE : ∀ x x' : (chainObjects ω V q) _⦋1⦌, ((chainObjects.toChain q).app _ x').1 =
      (nerveMap reverseOrders).app _ ((chainObjects.toChain q).app _ x).1 →
    (chainObjects.toObject q).app _ x' = (chainObjects.toObject q).app _ x →
      r.app _ (E.app _ x) = E.app _ x')

include hr hinv hfix hrE in
/-- **The monoidal functor from representations is commutative.** -/
theorem isExchanged_toFamily : (toFamily hV hg E hE hEc ha.hasStepTuples).IsExchanged := by
  refine isExchanged_oneLabelFunctor ha _ (isHomLift_toHo hV hg E hE)
    (isStronglyCocartesian_toHo hV hg E hE hEc) (familyReversal hr hinv hfix) fun {X Y} f =>
    familyReversal_map hr hinv hfix ((nerve.edgeMk f).map (toChainObjects hV g hg.1 ≫ E))
      ((nerve.edgeMk (reverse f)).map (toChainObjects hV g hg.1 ≫ E)) (hrE _ _ ?_ ?_)
  · have h := fun e => ConcreteCategory.congr_hom (NatTrans.congr_app
      (toChainObjects_toChain (V := V) hV g hg.1) (op ⦋1⦌)) e
    refine (congrArg Subtype.val (h (nerve.edgeMk (reverse f)).edge)).trans (Eq.trans ?_
      (congrArg (fun s => (nerveMap reverseOrders).app (op ⦋1⦌) s.1)
        (h (nerve.edgeMk f).edge)).symm)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · have h := fun e => ConcreteCategory.congr_hom (NatTrans.congr_app
      (toChainObjects_toObject (V := V) hV g hg.1) (op ⦋1⦌)) e
    refine (h (nerve.edgeMk (reverse f)).edge).trans (Eq.trans ?_ (h (nerve.edgeMk f).edge).symm)
    refine congrArg (g.app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end SatakeTheory.StepTuple
