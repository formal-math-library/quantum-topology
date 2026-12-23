import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.ClassFibration
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.ClassKan
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.Copies
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.DegreeFive
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.TotalFillers
import Canon.Lemmas.StatementNotions.Supercohomology.WittGroup

/-!
# A superspace of degree five for the Witt space

The components of the Witt space over `sVect` are copies of `Σ⁴SH`.  A superspace of degree five for
it is the product of one for supercohomology and an Eilenberg–MacLane space of degree one for a
group structure on the set of components.

## Main results

* `StatementNotions.nonempty_delooping_supercohomology`: supercohomology.
* `StatementNotions.exists_delooping`: the Witt space.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherFusion HigherCat

namespace StatementNotions

/-- **Supercohomology has a superspace of degree five**, a space whose loops are `Σ⁴SH`. -/
theorem nonempty_delooping_supercohomology :
    Nonempty (Delooping (supercohomologyFour ⋙ AddCommGrpCat.uliftFunctor.{1, 0})) := by
  have := kanComplex_classSpace
  have := SSet.kanComplex_of_trivialFibrations_toUnit trivialFibrations_toUnit_totalSpace
  have := SSet.kanComplex_of_trivialFibrations_toUnit trivialFibrations_toUnit_paritySpace
  have := fibration_toClassSpace
  exact nonempty_delooping_supercohomologyFour isPullback_supercohomologySpace
    (isWeakEquivalence_of_rlp_monomorphisms trivialFibrations_toUnit_totalSpace)
    (isWeakEquivalence_of_rlp_monomorphisms trivialFibrations_toUnit_paritySpace)

/-- **The Witt space over `sVect` has a superspace of degree five.**  The classes of maps to a Kan
complex `K` equivalent to the Witt space are the elements of a functor `h` to abelian groups, and
`h` has a delooping.  The sum of `h` is not the tensor product over `sVect`: the components are
added in some group structure on their set, and the supercohomology classes apart from them.  The
bijection of `StatementNotions.Delooping.exists_equiv_anomalyFreeClass` holds for every such `h` and
every delooping of it. -/
theorem exists_delooping {K : Superspace.{1}} [SSet.KanComplex K.X]
    (hK : (witt ℂ).AreEquivalent K) : ∃ h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1},
      Nonempty (h ⋙ forget _ ≅ Superspace.lift.op ⋙ FurtherProofs.mapClasses K) ∧
        Nonempty (Delooping h) := by
  obtain ⟨_, hi⟩ := exists_copyClasses_iso hK
  exact ⟨_, hi, nonempty_delooping_supercohomology.map (.copyClasses _)⟩

end StatementNotions
