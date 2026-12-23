/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechHomotopyInvariance
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves

/-!
# The exchange of the factors of a cyclic product

The exchange of the two copies turns the cyclic product of `X` and `Y` seen from the second frame
into that of `Y` and `X` seen from the first.

## Main results

* `OblomkovRozansky.nonempty_cyclicObj_exchange`: the two Čech homologies agree.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- The exchanged cyclic product is the cyclic product in the other order. -/
def exchangeCyclicIso : ConstantIso (swapObj (cyclicObj X Y)) (cyclicObj Y X) :=
  (swapCyclicIso X Y).trans ((EquivariantFactorization.paritySwapIso _ _).trans
    (ConstantIso.ofPotentialEq _ potential_framedSwap).symm)

/-- **The factors of a cyclic product are exchanged with the frames.** -/
theorem nonempty_cyclicObj_exchange (q t : ℤ) (ε : ZMod 2) : Nonempty
    (((cyclicObj X Y).cechModule (frameCover 1)).Homology Finset.univ (cochainDegree n 2 q t ε)
      ≃ₗ[ℂ] ((cyclicObj Y X).cechModule (frameCover 0)).Homology Finset.univ
        (cochainDegree n 2 q t ε)) := by
  obtain ⟨e₁⟩ := nonempty_swapObj (cyclicObj X Y) q t ε
  obtain ⟨e₂⟩ := (exchangeCyclicIso X Y).nonempty_cechHomology (fun _ => rfl) (frameCover 0)
    (cochainDegree n 2 q t ε)
  exact ⟨e₁.trans e₂⟩

end OblomkovRozansky
