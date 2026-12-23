/-
The hat group of a based manifold vanishes with one plus group over the integers.
-/
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.SubordinateReduction
import Canon.Lemmas.RefinedNotions.ClosedTwist.VanishingGroups
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.LimitMaps
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusSquare

/-!
# Where the hat group vanishes

If the plus group over the integers is zero at one diagram, for one system of orientations, then the
hat group of the based manifold over the field with two elements is zero.

## Main result

* `RefinedNotions.ClosedTwist.subsingleton_floerLimit_of_plus`: the statement.
-/

open HeegaardFloer FloerAnalysis StatementNotions FurtherProofs.ContactClass
open FloerTheory.ContactClass FloerTheory.GenericPaths

namespace RefinedNotions.ClosedTwist

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **The hat group of a based manifold** is zero if one plus group over the integers is zero. -/
theorem subsingleton_floerLimit_of_plus (n : FloerVertex X .hat s) (hd : 0 < n.diagram.genus)
    {o : n.diagram.Orientations} (h : Subsingleton
      (n.diagram.integralHomology o n.path .plus (n.diagram.spinGenerators s))) :
    Subsingleton (FloerLimit X .hat s) := by
  have hd' : 0 < n.diagram.genus + 1 - 1 := by omega
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have hc := countsReduce_vertex n o
  have hneg (x y : n.diagram.spinGenerators s) (k : ℤ) (hk : k < 0) :
      signedCoefficients o n.path (n.diagram.spinGenerators s) x y k = 0 := if_pos hk
  have hsq := levelDifferential_plus_comp_self_of_antichain (isRegular_of_mem hd' n.mem_generic)
    (hasDomainAntichain_of_isAdmissibleFor hd' n.isAdmissible) o
  have h₂ := subsingleton_hat_of_plus
    (fun x y k hk => (hc x y k).symm.trans ((congrArg _ (hneg x y k hk)).trans Int.cast_zero))
    (levelDifferential_comp_self_of_reduces hc hneg hsq)
    (subsingleton_plus_of_reduces hc hneg hsq h)
  exact @Function.Surjective.subsingleton n.floerGroup _ _ h₂ (bijective_floerLimit_of n).2

end RefinedNotions.ClosedTwist
