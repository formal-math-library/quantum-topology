import Canon.Computability.Probabilistic.Basic
import Canon.Computability.Probabilistic.Basic.Sanity

open scoped ENNReal

namespace NT.Witnesses.Computability.Probabilistic.Basic

open Computability.ProbabilisticExecution

/-- The coin-flip loop halts with probability 1 and has expected running time `2`
(Shoup, Example 9.9). -/
theorem coinLoop_halts_expectedTime_two :
    Sanity.coinLoop.haltingProb = 1 ∧ Sanity.coinLoop.expectedRunningTime = 2 :=
  ⟨Sanity.haltingProb_coinLoop, Sanity.expectedRunningTime_coinLoop⟩

end NT.Witnesses.Computability.Probabilistic.Basic

