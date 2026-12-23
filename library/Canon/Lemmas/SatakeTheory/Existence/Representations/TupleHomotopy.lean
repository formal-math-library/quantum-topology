import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.InvertsQuasiIso
import Canon.Lemmas.SatakeTheory.Existence.Representations.TupleAlgebra

/-!
# Tuples of representations in the homotopy category of a family

A map over the operators from chains of steps with objects over them to a family, that keeps
universal edges, gives a monoidal functor from representations to the objects over one label.

## Main definition

* `SatakeTheory.StepTuple.toFamily`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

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

/-- The functor to the homotopy category of the family. -/
def toHo : StepTuple k H ⥤ ((truncation 2).obj A).HomotopyCategory :=
  nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (toChainObjects hV g hg.1 ≫ E))

include hE in
/-- The operation below the image of a map. -/
theorem app_toChainObjects {X Y : StepTuple k H} (f : X ⟶ Y) :
    a.app _ (((nerve.edgeMk f).map (toChainObjects hV g hg.1 ≫ E)).edge) =
      ComposableArrows.mk₁ f.operation := by
  have h : (toChainObjects hV g hg.1 ≫ E) ≫ a = stepChains hV ≫ (chainsInto ω V).ι := by
    rw [Category.assoc, hE, ← Category.assoc, toChainObjects_toChain]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) (nerve.edgeMk f).edge).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include hE in
theorem isHomLift_toHo {X Y : StepTuple k H} (f : X ⟶ Y) :
    (indexFunctor a).IsHomLift f.operation ((toHo hV hg E).map f) :=
  isHomLift_homMk a _ _ (app_toChainObjects hV hg E hE f)

variable [Quasicategory A] (hEc : ∀ x : (chainObjects ω V q) _⦋1⦌,
  IsCoCartesianEdge q ((chainObjects.toObject q).app _ x) → IsCoCartesianEdge a (E.app _ x))

include hE hEc in
theorem isStronglyCocartesian_toHo {X Y : StepTuple k H} (f : X ⟶ Y)
    (hf : (ComoduleTuple.toFinPtd k H).IsStronglyCocartesian
      ((ComoduleTuple.toFinPtd k H).map f.map) f.map) :
    (indexFunctor a).IsStronglyCocartesian f.operation ((toHo hV hg E).map f) := by
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (hEc _ ?_) _
    (app_toChainObjects hV hg E hE f)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toChainObjects_toObject (V := V) hV g hg.1) (op ⦋1⦌)) (nerve.edgeMk f).edge
  refine (congrArg (IsCoCartesianEdge q) h).mpr (hg.2 _ ?_)
  have e : ((nerve.edgeMk f).edge ⋙ toTuple : ComposableArrows (ComoduleTuple k H) 1) =
      ComposableArrows.mk₁ f.map :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (IsCoCartesianEdge _) e).mpr (ComoduleTuple.isCoCartesianEdge_proj_mk₁
    ((ComoduleTuple.toFinPtd k H).map f.map) f.map (h := hf))

/-- **The monoidal functor** to the objects over one label of the family. -/
def toFamily (ha : HasStepTuples (indexFunctor a)) :
    OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor a) :=
  oneLabelFunctor ha (toHo hV hg E) (isHomLift_toHo hV hg E hE)
    (isStronglyCocartesian_toHo hV hg E hE hEc)

end SatakeTheory.StepTuple
