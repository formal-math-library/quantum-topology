import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Closed
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.LinearForms

/-!
# The weights of the labels of a state

The value at which the linear forms of a state are read: the weight of the vertex that a label
names in the enumerations of the two graphs.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

variable {V V' : Type*}

/-- The weight of the vertex that a label names. -/
def stateWeight (G : WGraph V) (G' : WGraph V') (lv : ℕ → List V) (lv' : ℕ → List V') :
    WeightLabel → ℝ
  | (false, a) => G.wt (vertexAt G lv a)
  | (true, a) => G'.wt (vertexAt G' lv' a)

end SmallIndexSubfactors.Enumeration
