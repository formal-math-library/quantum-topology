/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.LocalWeights
import Canon.QuantumRep.Colour

/-!
# The even colours at a level

The colours `Canon.RobertsDouble.Colour r` of the local sums of the `SO(3)` state sum are the even
colours `QuantumRep.evenColours r` at each level `r ≥ 2`. At the levels `0` and `1`, where there
are no colours, the first type still holds the number `0`.

## Main statements

* `Published3.Links.EvenColours.range_colour`
* `Published3.Links.EvenColours.range_colour_ne`
-/

namespace Published3.Links.EvenColours

open Canon.RobertsDouble

/-- From level `2` on, the colours of the local sums are the even colours. -/
theorem range_colour {r : ℕ} (hr : 2 ≤ r) :
    Set.range (fun c : Colour r => c.1) = QuantumRep.evenColours r := by
  ext i
  simp only [Subtype.range_coe_subtype, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Iic,
    QuantumRep.evenColours, QuantumRep.colours, Finset.coe_filter, Finset.mem_range]
  refine and_congr_left fun _ => ?_
  omega

/-- Below level `2` they differ by the number `0`. -/
theorem range_colour_ne {r : ℕ} (hr : r < 2) :
    Set.range (fun c : Colour r => c.1) ≠ QuantumRep.evenColours r := by
  intro h
  have h0 : (0 : ℕ) ∈ Set.range fun c : Colour r => c.1 :=
    ⟨⟨0, by simp⟩, rfl⟩
  rw [h] at h0
  simp [QuantumRep.evenColours, QuantumRep.colours] at h0
  omega

end Published3.Links.EvenColours
