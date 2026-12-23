/-
Further coordinates as a linear map.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Extend

/-!
# Further coordinates as a linear map

## Main definitions

* `StatementNotions.KhovanovFlow.joinL`: the point with given old and new coordinates, as a continuous
  linear map.
-/

namespace StatementNotions.KhovanovFlow

variable {N : ℕ} {d e : Fin N → ℕ}

/-- The point of the larger space with given old and new coordinates, as a continuous linear map. -/
noncomputable def joinL : FlowSpace d × ((Σ i : Fin N, Fin (e i)) → ℝ) →L[ℝ]
    FlowSpace fun i => d i + e i where
  toFun p := join p.1 p.2
  map_add' p q := join_add p.1 q.1 p.2 q.2
  map_smul' c p := join_smul c p.1 p.2
  cont := continuous_join continuous_fst continuous_snd

end StatementNotions.KhovanovFlow
