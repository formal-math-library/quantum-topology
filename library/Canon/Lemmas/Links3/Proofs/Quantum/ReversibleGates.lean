import Canon.Lemmas.Complexity.CircuitAcceptance.Copies
import Canon.Lemmas.JonesApproximation.Circuit.ScaledFormat
import Canon.Published3.Quantum.FredkinGate
import Canon.Published3.Quantum.SwapCircuit

/-!
# Fredkin gates and exchanges of wires

The proofs record a NOT gate or a Fredkin gate by its index and its wires, and exchange two rows of
wires by controlled negations. These gates and this program are the official ones.

## Main results

* `Published3.Links.ReversibleGates.cmap_eq`: recorded NOT and Fredkin gates.
* `Published3.Links.ReversibleGates.map_swapOps`: the exchange of two rows of wires.
-/

open Complexity.CircuitAcceptance JonesApproximation

namespace Published3.Links.ReversibleGates

/-- **Recorded gates.** A recorded NOT gate acts on bit strings as the official Toffoli gate without
controls, and a recorded Fredkin gate, whose control is none of the exchanged wires, as the official
Fredkin gate. -/
theorem cmap_eq {N : ℕ} {X : Type} [DecidableEq X] {iX iF : Fin N} {s : Fin N × X × X × X}
    (hs : IsPermEntry iX iF s) :
    cmap iX s = if s.1 = iX then ⇑(Quantum.generalizedToffoli ∅ s.2.1)
      else Quantum.fredkin s.2.1 s.2.2.1 s.2.2.2 := by
  obtain ⟨i, a, b, c⟩ := s
  funext z
  by_cases hi : i = iX
  · simp [cmap, hi, Quantum.generalizedToffoli]
  · obtain ⟨-, hab, hac, -⟩ := hs.resolve_left hi
    simp [cmap, hi, Quantum.fredkin, hab, hac]

/-- The generalized Toffoli gate of a controlled negation, a list of wires with the target at the
end. -/
def gate (op : List ℕ) : Finset ℕ × ℕ :=
  (op.dropLast.toFinset, op.getLastD 0)

/-- **Exchange of wires.** The program that exchanges the wires `i` and `stag + i` for `i < m` is
the official one. -/
theorem map_swapOps (m stag : ℕ) : (swapOps m stag).map gate =
    Quantum.swapCircuit ((List.range m).map fun i => (stag + i, i)) := by
  simp [swapOps, Quantum.swapCircuit, List.map_flatMap, List.flatMap_map, gate]

end Published3.Links.ReversibleGates
