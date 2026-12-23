/-
Families of open embeddings factor through open embeddings.
-/
import Canon.Lemmas.Topology.Conical.FamilyFactor
import Canon.Lemmas.Topology.Conical.Splitting.Squares

/-!
# Families of open embeddings factor through open embeddings

The hypothesis `Topology.SnglrFam.HasFactors` of the lifts along splittings holds.

## Main results

* `Topology.SnglrFam.hasFactors`
-/

namespace Topology.SnglrFam

/-- Families of open embeddings factor through open embeddings. -/
theorem hasFactors : HasFactors := fun _ _ _ u _ f _ h =>
  (u.2.pullback (A := fun _ => vertexParam) contDiff_const).of_comp f.2 h

end Topology.SnglrFam
