import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairOperations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedChains

/-!
# Chains by which two colours act in turn

Two Hecke colours with several labels act on the module, one after the other.  A chain over this
operation has three bundles.  The first two are the bundles of a chain by which the first colour
acts, the last two those of one by which the second colour acts, and the outer ones those of one by
which the join of the colours acts.

## Main definitions

* `SatakeTheory.MainEquivalence.pairFibre`: the chains.
* `SatakeTheory.MainEquivalence.firstOfPair`: the first two bundles.
* `SatakeTheory.MainEquivalence.laterOfPair`: the last two bundles.
* `SatakeTheory.MainEquivalence.joinOfPair`: the first and the last bundle.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {n r t s : ℕ}

/-- Chains by which the first colour acts do not see the second one. -/
theorem isPointEquivalence_forgetKept (l : Fin (n + 1) → Fin s) :
    IsPointEquivalence (rootedCurveTransport L (forgetKept.{u} r l)) :=
  .of_comp_hom (isPointEquivalence_chainRoots L (isStep_actBeside r l))
    (isPointEquivalence_chainRoots L (isStep_keepFirst r l))
    (invTransformation (pairLiftMap (θ' := chainEndsPoints L (isStep_keepFirst r l))
      (rootedCurveTransport L (forgetKept r l))
      (chainEndsTransport L (isStep_actBeside r l) (isStep_keepFirst r l)
        (start_eq_lift (forgetKept r l) fun _ => rfl)
        (finish_eq_lift (forgetKept r l) fun _ => rfl) fun _ => rfl)
      (tupleTransport L (forgetKept r l)) fun _ =>
        (Category.comp_id _).trans (Eq.trans (CategoryOfElements.ext _ _ _ rfl)
          (Category.id_comp _).symm)))

/-- They are the chains by which one colour acts. -/
theorem isPointEquivalence_keepFirst (l : Fin (n + 1) → Fin s) :
    IsPointEquivalence (rootedCurveTransport L (toJoinAction (keepFirst.{u + 1} n r) l)) :=
  .of_comp_hom (isPointEquivalence_chainRoots L (isStep_colourAction l))
    (isPointEquivalence_chainRoots L (isStep_keepFirst r l))
    (invTransformation (pairLiftMap (θ' := chainEndsPoints L (isStep_keepFirst r l))
      (rootedCurveTransport L (toJoinAction (keepFirst n r) l))
      (chainEndsTransport L (isStep_colourAction l) (isStep_keepFirst r l)
        (start_eq_lift (toJoinAction (keepFirst n r) l) fun _ => rfl)
        (finish_eq_lift (toJoinAction (keepFirst n r) l) fun _ => rfl) fun _ => rfl)
      (tupleTransport L (toJoinAction (keepFirst n r) l)) fun _ =>
        (Category.comp_id _).trans (Eq.trans (CategoryOfElements.ext _ _ _ rfl)
          (Category.id_comp _).symm)))

variable (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
  (e : Fin (t + 1) → Fin s)

/-- The chains by which two colours act in turn. -/
abbrev pairFibre : ClassicalPrestack k := rootedCurveFibre L (jointAction (pairJoin.{u} q hq) e)

/-- The first two bundles, with the first colour alone. -/
theorem exists_firstAlone : ∃ R : (pairFibre L q hq e).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (jointAction (keepFirst.{u + 1} n r)
      (e ∘ q ∘ leftLabel n r))).toBasedCategory,
      Nonempty (R.comp (rootedCurveTransport L (forgetKept r _)) ⟶
        rootedCurveTransport L (keptOfPair q hq e)) :=
  (isPointEquivalence_forgetKept L _).exists_lift _

/-- The first two bundles, with the first colour alone. -/
def firstAlone : (pairFibre L q hq e).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (jointAction (keepFirst.{u + 1} n r)
      (e ∘ q ∘ leftLabel n r))).toBasedCategory :=
  (exists_firstAlone L q hq e).choose

/-- They are the given ones. -/
def firstAloneHom : (firstAlone L q hq e).comp (rootedCurveTransport L (forgetKept r _)) ⟶
    rootedCurveTransport L (keptOfPair q hq e) :=
  (exists_firstAlone L q hq e).choose_spec.some

/-- **The chain of the first two bundles**: the first colour acts. -/
def firstOfPair : (pairFibre L q hq e).toBasedCategory ⥤ᵇ
    (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).toBasedCategory :=
  (firstAlone L q hq e).comp (rootedCurveTransport L (toJoinAction _ _))

/-- **The chain of the last two bundles**: the second colour acts. -/
abbrev laterOfPair : (pairFibre L q hq e).toBasedCategory ⥤ᵇ
    (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).toBasedCategory :=
  rootedCurveTransport L (secondOfPair q hq e)

/-- **The chain of the first and the last bundle**: the join acts. -/
abbrev joinOfPair : (pairFibre L q hq e).toBasedCategory ⥤ᵇ
    (labelsActionFibre L e).toBasedCategory :=
  rootedCurveTransport L (toJoinAction (pairJoin q hq) e)

end SatakeTheory.MainEquivalence

end
