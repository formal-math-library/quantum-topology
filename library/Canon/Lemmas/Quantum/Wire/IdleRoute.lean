import Canon.Lemmas.Quantum.Wire.Idle
import Canon.Lemmas.Quantum.Wire.Route

/-!
# Routed circuits over gates with an idle qubit

A wire circuit over gates `C` becomes a circuit over the gates `H i = idleGate (C i)`, all of
determinant `1`, when every step gets one more wire `z` in front, for the idle qubit, and is
carried out on a bench by exchanges of neighbouring qubits. When `z` holds `false` in the input,
the outcomes of the circuit over `H` have the probabilities of the wire circuit over `C`
(`measureProb_route_idle`).
-/

namespace Quantum

open Complexity.CircuitAcceptance

namespace Wire

variable {ι : Type} (H C : ι → Gate) {n z B : ℕ}

/-- Let the gates `H i` be the gates `C i` with an idle first qubit, let the step `(iS, p)` over
`H` exchange the qubits `p` and `p + 1`, and let `c` be a wire circuit over `C` whose wires come
before the wire `z`, itself before the bench. On an input in which `z` holds `false`, the
circuit over `H` that carries out on the bench the steps of `c`, each with the idle qubit on
`z`, gives every set of outcomes with the probability that the wire circuit `c` over `C`
gives it. -/
theorem measureProb_route_idle (iS : ι)
    (hS : ∀ p, p + 1 + 1 < n → stepMatrix H n (iS, p) = moveMatrix (adjSwap n p))
    (hz : z < n) (hzB : z < B) (c : List (ι × List ℕ))
    (hc : ∀ s ∈ c, H s.1 = idleGate (C s.1) ∧ IsValid (C s.1).1 n s.2 ∧ (∀ a ∈ s.2, a < z) ∧
      B + (C s.1).1 + 2 ≤ n)
    (x : Fin n → Bool) (hx : x ⟨z, hz⟩ = false) (A : Set (Fin n → Bool)) :
    measureProb (circuitMatrix H n (route iS B (c.map fun s => (s.1, z :: s.2)))) x A =
      measureProb (wireCircuitMatrix C n c) x A := by
  have hzs : ∀ s ∈ c, z ∉ s.2 := fun s hs hmem => lt_irrefl z ((hc s hs).2.2.1 z hmem)
  have hroute := circuitMatrix_route_of_forall H iS (B := B) (e := 1) hS
    (c.map fun s => (s.1, z :: s.2)) (by
      intro s' hs'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
      obtain ⟨hH, hv, hlt, hB⟩ := hc s hs
      have harity : (H s.1).1 = (C s.1).1 + 1 := by rw [hH]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, hv.1, harity]
      · exact List.nodup_cons.2 ⟨hzs s hs, hv.2.1⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hzB
        · exact (hlt a ha).trans hzB
      · rw [harity]
        omega)
  have hφ : ∀ y : Fin n → Bool, y ⟨z, hz⟩ ≠ false → (Pi.single x 1 : (Fin n → Bool) → ℂ) y = 0 := by
    intro y hy
    have hne : y ≠ x := fun h => hy (h ▸ hx)
    rw [Pi.single_apply, if_neg hne]
  have hidle := wireCircuitMatrix_idle_mulVec H C hz c
    (fun s hs => ⟨(hc s hs).1, (hc s hs).2.1, hzs s hs⟩) hφ
  have hcol : ∀ y, wireCircuitMatrix H n (c.map fun s => (s.1, z :: s.2)) y x =
      wireCircuitMatrix C n c y x := by
    intro y
    rw [← mulVec_single_one (wireCircuitMatrix H n (c.map fun s => (s.1, z :: s.2))) x y, hidle,
      mulVec_single_one]
  rw [hroute]
  unfold measureProb
  simp only [hcol]

end Wire

end Quantum
