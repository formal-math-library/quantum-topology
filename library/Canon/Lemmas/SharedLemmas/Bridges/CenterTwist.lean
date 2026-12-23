import Canon.Lemmas.TensorCat.MignardSchauenburg.CenterTraces
import Canon.QuantumInvariant.Dichromatic.DoubleTwist

/-!
# The twist of the centre of graded vector spaces

`TensorCat.VecG.centerTwist k ω` is the twist of the Drinfeld centre of the vector spaces graded by
a group, with an associator given by the cocycle `ω`. The official `Dichromatic.doubleTwist` is the
case of the trivial cocycle.
-/

universe v

namespace SharedLemmas

/-- For the trivial cocycle the twist of the centre of graded vector spaces is the twist of the
quantum double. -/
theorem centerTwist_one (k : Type) [Field k] (G : Type v) [Group G] :
    TensorCat.VecG.centerTwist k (1 : groupCohomology.mulCocycles₃ G kˣ) =
      Dichromatic.doubleTwist k G :=
  rfl

end SharedLemmas
