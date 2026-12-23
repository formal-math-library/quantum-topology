import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.TupleTransport
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples

/-!
# Tuples with one label

The tuples with one label are the points of the curve.

## Main results

* `SatakeTheory.MainEquivalence.isIso_entryPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory.Tori LanglandsTheory.CrystalPoint

namespace SatakeTheory.MainEquivalence

/-- **Tuples with one label** are the points of the curve. -/
theorem isIso_entryPoint {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) :
    IsIso (entryPoint X PUnit.unit.{u + 1}) := by
  have := isIso_stackTuples X PUnit.{u + 1}
  have h₁ := (deRhamMap_ofFunctorMap_comp (constantTupleHom X PUnit.{u + 1})
    (tuplePointHom X _)).trans (deRhamMap_ofFunctorMap_id _)
  have h₂ := (deRhamMap_ofFunctorMap_comp (tuplePointHom X PUnit.{u + 1})
    (constantTupleHom X _)).trans ((congrArg (fun t => ClassicalPrestack.deRhamMap
      (ClassicalPrestack.ofFunctorMap t)) (tuplePointHom_comp_constantTupleHom X _)).trans
        (deRhamMap_ofFunctorMap_id _))
  have : IsIso (ClassicalPrestack.deRhamMap (tupleEntry X PUnit.unit.{u + 1})) := ⟨_, h₂, h₁⟩
  exact IsIso.of_isIso_fac_left (hh := this) (stackTuples_entryPoint X PUnit.unit.{u + 1})

end SatakeTheory.MainEquivalence
