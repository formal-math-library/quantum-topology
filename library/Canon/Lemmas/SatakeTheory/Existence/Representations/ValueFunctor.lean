import Canon.Lemmas.SatakeTheory.Existence.Representations.EvaluatedEdges
import Canon.Lemmas.SatakeTheory.Existence.Representations.ReverseOneClass
import Canon.Lemmas.SatakeTheory.Existence.Representations.ReverseTuples

/-!
# Representations as sheaves over one label, by their values

Let the points over one label of spaces over the operations have a value in `W`.  Then a symmetric
monoidal functor from complexes of representations to the sheaves on `W` gives a monoidal functor
from representations to the sheaves over one label on these spaces.  It is commutative if the spaces
have an involution that turns the orders of operations round and keeps the values.

## Main definitions and results

* `SatakeTheory.valueFunctor`: the monoidal functor.
* `SatakeTheory.isExchanged_valueFunctor`: its commutativity.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral

noncomputable section

namespace SatakeTheory

section Leaf

universe w

variable {Q : SSet.{w}} {q : Q ⟶ NFin.{w}} (hq : IsCoCartesianFibration q)

/-- The restriction of objects over the positions in between to those under the output. -/
def leafRestriction : middleObjects q ⟶ Q :=
  ι₁ ≫ (exists_leafTransport hq).choose

theorem leafRestriction_comp : leafRestriction hq ≫ q = pullback.fst _ _ ≫ leafNerve := by
  rw [leafRestriction, Category.assoc, (exists_leafTransport hq).choose_spec.1, ι₁_comp_assoc,
    ι₁_keepNerve]

theorem isCoCartesianEdge_leafRestriction (e : (middleObjects q) _⦋1⦌)
    (he : IsCoCartesianEdge q ((pullback.snd middleNerve.{w} q).app _ e)) :
    IsCoCartesianEdge q ((leafRestriction hq).app _ e) :=
  (exists_leafTransport hq).choose_spec.2.2.2 e he

end Leaf

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Bialgebra k H]
  {T : SSet.{u + 1}} {ω : T ⟶ nerve FactorisationOperation.{u + 1}} {a : T ⟶ animatedAlgebras k}
  {V : T.Subcomplex} {W : Prestack k} {v : (V : SSet.{u + 1}) ⟶ W.points}
  (hv : v ≫ W.proj = V.ι ≫ a)
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hpart : HasPartitionExtensions (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (Prestack.qcohProj W))

/-- The sheaves over chains of operators with values in `W` that a tuple of sheaves on `W` gives. -/
@[reducible] def valueSheaves : chainObjects (pullback.fst a (toAnimated k) ≫ ω) (dgPart a V)
      (Prestack.qcohProj W) ⟶ sheafFamily ω a :=
  evaluatedFamily (dgValue v hv) (leafRestriction hq) hp (dgValue_algebra v hv)
    (leafRestriction_comp hq) (isCoCartesianEdge_leafRestriction hq)

variable (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto (pullback.fst a (toAnimated k) ≫ ω) (dgPart a V)).obj (op ⦋n⦌))
  {g : nerve (ComoduleTuple k H) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W) g)
  (hW : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
  (hO : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)))
  [Quasicategory (sheafFamily ω a)] (ht : HasTuples (indexFunctor (sheafFamily.proj ω a)))

/-- **The monoidal functor from representations** to the sheaves over one label. -/
def valueFunctor : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor (sheafFamily.proj ω a)) :=
  StepTuple.toFamily hV hg (valueSheaves hv hp hq) rfl
    (isCoCartesianEdge_evaluatedFamily _ _ hp _ _ _ hW hO hpart) ht.hasStepTuples

/-- **The functor is commutative** if the spaces do not see the orders of operations. -/
theorem isExchanged_valueFunctor {r : T ⟶ T} (hω : r ≫ ω = ω ≫ nerveMap reverseOperation)
    (ha : r ≫ a = a) (hr : r ≫ r = 𝟙 T)
    (hfix : ∀ {m : SimplexCategoryᵒᵖ} (w : T.obj m),
      (nerveMap reverseOperation).app m (ω.app m w) = ω.app m w → r.app m w = w)
    (hVr : Subcomplex.range (V.ι ≫ r) ≤ V) (hrv : Subcomplex.lift _ hVr ≫ v = v) :
    (valueFunctor hv hp hpart hq hV hg hW hO ht).IsExchanged :=
  StepTuple.isExchanged_toFamily hV hg (valueSheaves hv hp hq) rfl
    (isCoCartesianEdge_evaluatedFamily _ _ hp _ _ _ hW hO hpart) ht (reverseSheaves_proj hω ha)
    (reverseSheaves_comp_self hω ha hr) (reverseSheaves_app_eq hω ha hfix)
    (reverseFamily_evaluatedFamily _ (range_dgPointsOverMap_le ha hVr) (lift_dgValue hv ha hVr hrv)
      _ hp _ _ _ _)

end SatakeTheory
