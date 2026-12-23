/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Quantum.HallConductance.TorusModel

/-!
# Twisted boundary conditions and the lifts to the plane

## Main results

* `Quantum.HallTorus.spreadTwistedHamiltonian_eq_sum`: the Hamiltonian with twisted boundary
  conditions may be read with any short lifts of the sets of sites to the plane.
-/

open Finset

namespace Quantum.HallTorus

variable {L m : ℕ} [NeZero L]

/-- **The Hamiltonian `Quantum.HallTorus.spreadTwistedHamiltonian` does not depend on the lifts of
the sets of sites to the plane**: for terms that conserve the charge every family of short lifts
gives it. -/
theorem spreadTwistedHamiltonian_eq_sum {h : Finset (Fin 2 → ZMod L) → Observable L m}
    (hh : ∀ X, h X ≠ 0 → IsChargeConservingTerm X (h X))
    {lift : Finset (Fin 2 → ZMod L) → (Fin 2 → ZMod L) → Fin 2 → ℤ}
    (hlift : ∀ X, h X ≠ 0 → IsShortLift X (lift X)) (θ : Fin 2 → ℝ) :
    spreadTwistedHamiltonian h θ =
      ∑ X, sitePhase (fun x => (∑ k, θ k * (lift X x k : ℝ)) / L) X * h X *
        star (sitePhase (fun x => (∑ k, θ k * (lift X x k : ℝ)) / L) X) := by
  refine sum_congr rfl fun X _ => ?_
  by_cases hX : h X = 0
  · simp [hX]
  · have hd : (∃ f, IsShortLift X f) ∧ IsChargeConservingTerm X (h X) :=
      ⟨⟨_, hlift X hX⟩, hh X hX⟩
    rw [dif_pos hd]
    exact twistTerm_eq hd (hlift X hX) θ

end Quantum.HallTorus
